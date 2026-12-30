import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P083
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P086
/- SPDX-License-Identifier: Apache-2.0
Modified for this proof from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
CGandGameEngineLearner/goldbach-proofs@e1d01966a06688ad52742408695dc1c57c922722
and cadamcat/tate-shafarevich-finiteness-lean4@7f684fc5d47bc2c0db67b59a84d9485c237994bf.
https://www.apache.org/licenses/LICENSE-2.0 -/
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA
open Pin21
namespace OAI.NumberTheory.EllipticRank.Low
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
open Cable
structure Wall (r:Reel) (B:HX r.G r.K) (J:NSA.Obj.{0}) where
 get:∀ a:r.sig.Wire,J->B.Zone (core a)
 legal_get:Legal get
 image {a b} (f:r.sig.Arr a b) (j):(get a j).image (up f)<=get b j
 prod (a b j):get (Knobs.prod a b) j=(get a j).prod (get b j)
 pi {I:NSA.Obj.{0}} [r.L.Small I] {A:I -> r.sig.Wire} (j) (hA:Legal A) :
  get (Knobs.pi A) j=Zone.pi (λi=>get (A i) j)
structure Hall (r:Reel) where
 B:HX r.G r.K
 J:NSA.Obj.{0}
 [small:r.G.Small J]
 n:Wall r B J
 d:Wall r B J
 le (a j):d.get a j<=n.get a j
instance rinst4d922acc:rankInstanceType (@Hall.small) := @Hall.small
local instance rinst7b94daf7:rankInstanceType (@topSmall) := @topSmall
namespace Hall
variable {r:Reel} (h:Hall r) {a b c:r.sig.Wire}
abbrev room (a:r.sig.Wire) (j:h.J):h.B.Obj :=
 ⟨core a,h.n.get a j,h.d.get a j,h.le a j⟩
lemma legal_room:Legal h.room:=by unfold room;exact λI=>plot_fun λJ r_1 x a=>plot_fun λJ_1 r_2 x_1 a=>Plot.app (Plot.app (Plot.app (Plot.app (Obj.legal_mk J_1) (Plot.app (legal_core J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r_2 J_1) (plot_id J_1))))) (Plot.app (Plot.app (h.n.legal_get J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r_2 J_1) (plot_id J_1)))) ‹Plot x_1›)) (Plot.app (Plot.app (h.d.legal_get J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r_2 J_1) (plot_id J_1)))) ‹Plot x_1›)) (plot_proof λi=>h.le (x (ieval r_2 i)) (x_1 i))
open Obj
lemma desc (f:r.sig.Arr a b) (j:h.J) :
  Descends (h.room a j) (h.room b j) (up f) :=
 ⟨h.n.image f j,h.d.image f j⟩
def step (f:r.sig.Arr a b) (j:h.J):(HX.Hom (h.room a j) (h.room b j)) :=
 (h.desc f j).hom
lemma legal_step:Legal (@step r h):=by unfold step;exact λI=>plot_fun λJ r_1 x a=>plot_fun λJ_1 r_2 x_1 a=>plot_fun λJ_2 r_3 x_2 a=>plot_fun λJ_3 r_4 x_3 a=>Plot.app (Plot.app (Plot.app (Plot.app (Descends.legal_hom J_3) (Plot.app (Plot.app (legal_room h J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r_2 J_3) (Plot.app (legal_ieval_const r_3 J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3)))))) ‹Plot x_3›)) (Plot.app (Plot.app (legal_room h J_3) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_3 J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3))))) ‹Plot x_3›)) (Plot.app (Plot.app (Plot.app (legal_up J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r_2 J_3) (Plot.app (legal_ieval_const r_3 J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_3 J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3))))) (plot_proof λi=>desc h (x_2 (ieval r_4 i)) (x_3 i))
@[simp] theorem step_view (f:r.sig.Arr a b) (j:h.J) {s:Obs r.G}
  (x:h.B.Pin s (h.room a j).wire) (hx:(((h.room a j).num).contains x)) :
  h.step f j ((h.room a j).view x hx) =
   (h.room b j).view (h.B.act (up f) x) ((h.desc f j).num hx) :=
 (h.desc f j).hom_view ..
@[simp] theorem step_id (j):h.step (Knobs.id a) j=Hom.id _:=rfl
@[simp] theorem step_zero (j):h.step (0:r.sig.Arr a b) j=0:=rfl
@[simp] theorem step_comp (g:r.sig.Arr b c) (f:r.sig.Arr a b) (j) :
  h.step (g.comp f) j=(h.step g j).comp (h.step f j):=by
 apply Hom.ext;intro x
 induction x using El.ind
 simp [up_comp,HX.act_comp]
@[simp] theorem step_add (f g:r.sig.Arr a b) (j) :
  h.step (f+g) j=h.step f j+h.step g j:=by
 apply Hom.ext;intro x
 induction x using El.ind
 simp
 rw [up_add,HX.act_add_map]
 simp
abbrev box (a:r.sig.Wire):h.B.Obj:=Obj.pi (h.room a)
lemma legal_box:Legal h.box:=by unfold box;exact λI=>plot_fun λJ r_1 x a=>Plot.app (Plot.app (Plot.app (Obj.legal_pi J) (legal_auto h.J J)) (plot_proof λi=>h.small)) (Plot.app (legal_room h J) ‹Plot x›)
def shift (f:r.sig.Arr a b):(HX.Hom (h.box a) (h.box b)):=Hom.block (h.step f)
lemma legal_shift:Legal (@shift r h):=by unfold shift;exact λI=>plot_fun λJ r_1 x a=>plot_fun λJ_1 r_2 x_1 a=>plot_fun λJ_2 r_3 x_2 a=>Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_block J_2) (legal_auto h.J J_2)) (plot_proof λi=>h.small)) (Plot.app (legal_room h J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r_2 J_2) (Plot.app (legal_ieval_const r_3 J_2) (plot_id J_2)))))) (Plot.app (legal_room h J_2) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_3 J_2) (plot_id J_2))))) (Plot.app (Plot.app (Plot.app (legal_step h J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r_2 J_2) (Plot.app (legal_ieval_const r_3 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_3 J_2) (plot_id J_2)))) ‹Plot x_2›)
@[simp] theorem eval_shift (f:r.sig.Arr a b) {s:Obs r.G} (x:(h.box a).El s)
 (j:h.J) :
 (h.shift f x).eval j=h.step f j (x.eval j):=Hom.eval_block (by exact λI=>Plot.app (legal_room h I) (legal_auto a I)) (by exact λI=>Plot.app (legal_room h I) (legal_auto b I)) (by exact λI=>Plot.app (Plot.app (Plot.app (legal_step h I) (legal_auto a I)) (legal_auto b I)) (legal_auto f I))
@[simp] theorem shift_id:h.shift (Knobs.id a)=Hom.id _:=by
 apply Hom.ext;intro x;apply El.pi_ext;intro j
 simp
@[simp] theorem shift_zero:h.shift (0:r.sig.Arr a b)=0:=by
 apply Hom.ext;intro x;apply El.pi_ext;intro j
 simp
@[simp] theorem shift_comp (g:r.sig.Arr b c) (f:r.sig.Arr a b) :
  h.shift (g.comp f)=(h.shift g).comp (h.shift f):=by
 apply Hom.ext;intro x;apply El.pi_ext;intro j
 simp
@[simp] theorem shift_add (f g:r.sig.Arr a b) :
  h.shift (f+g)=h.shift f+h.shift g:=by
 apply Hom.ext;intro x;apply El.pi_ext;intro j
 simp
 rw [step_add]
 simp
def boost (f:r.sig.Arr a b):r.K.Arr (h.box a).wire (h.box b).wire :=
 Knobs.block (λ _:h.J=>up f)
lemma packs (f:r.sig.Arr a b):Descends (h.box a) (h.box b) (h.boost f) :=
 Descends.block (h.desc f) (λJ=>h.legal_room.map (legal_auto a J)) (λJ=>h.legal_room.map (legal_auto b J)) (legal_fun λJ _ _=>legal_auto (up f) J)
lemma packs_hom (f:r.sig.Arr a b) :
  (h.packs f).hom=h.shift f :=
 Descends.hom_block (h.desc f) (λJ=>h.legal_room.map (legal_auto a J)) (λJ=>h.legal_room.map (legal_auto b J)) (legal_fun λJ _ _=>legal_auto (up f) J)
end Hall
end Low
end EllipticRank
end NumberTheory
end OAI
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.Growth
namespace OAI.NumberTheory.RankCircuits.XTR
open NSA Growth HX HX.Obj
variable {G H D:Scale} {κ:HX.Sig G} {C:HX G κ} {κ₂:HX.Sig H} {E:HX H κ₂}
variable {V:E.Obj} {O:C.Obj} (v:Vertical D V O)
def Gossip (O:C.Obj):Prop :=
 ∀ {n},n <= iterCap -> ∀ {I:NSA.Obj.{0}} [Testable I]
  (a b:(fixed ℕ)->I->I),Legal a->Legal b →
 ∀ {X:I->O.Flag},Legal X->(∀ i,(X i).Within 0 1) →
 ∀ {ε:G.R},0<ε →
 ∃ Y:(fixed ℕ)->I->O.Flag,Legal Y/\(∀ t i,(Y t i).Within 0 1) ∧
  Y 0=X /\ ∀ t<n, ∀ i,(Y (t+1) i).d ((Y t (a t i)).mid (Y t (b t i)))<=ε
private lemma mesh {ε r:G.R} (p:0<ε) (nn:0<=r) :
  ∃ m:(fixed ℤ),FitsZ G m/\(1:(fixed ℝ)) <= m ∧
   G.res (m:(fixed ℝ))⁻¹*r<=ε:=by
 let x:=1+r/ε
 let m:=hceil x.val
 have a:1<=x.val:=by
  have:1<=x:=by unfold x;exact le_add_of_nonneg_right (by positivity)
  (assumption)
 have u:=le_hceil x.val
 have t:(1:(fixed ℝ)) <= m:=a.trans u
 have mm:G.Mod m:=by
  have:(m:(fixed ℝ))<=x.val+1:=by unfold m;(refine (ask (ad start (Scale.R.val x)) _).use ?_;rintro ⟨_,cap0⟩);exact (Int.ceil_lt_add_one _).le
  exact Scale.Mod.of_between (x.mod.add G.mod_one) (zero_le_one.trans t) this
 have mm':(0:fixed ℤ) <= m:=by
  have h:((0:fixed ℤ):fixed ℝ) <= m:=by rw [hintCast_zero];exact zero_le_one.trans t
  exact hintCast_le.mp h
 refine ⟨m,⟨mm',mm⟩,t,?_⟩
 have l:x<=G.res m:=by
  simpa only [Scale.res_val] using (Scale.res_le_iff x.mod mm).mpr (AlmostLE.of_le u)
 have b:0<G.res m:=zero_lt_one.trans_le
  (by simpa only [Scale.res_one] using (Scale.res_le_iff G.mod_one mm).mpr (AlmostLE.of_le t))
 rw [Scale.res_inv mm (not_not.mpr (Grow.of_nonneg_le zero_le_one t)),inv_mul_le_iff₀ b]
 exact (div_le_iff₀ p).mp ((show r/ε<=x by unfold x;linarith).trans l)
private lemma scale_mid (X Y:O.Flag) {c:(fixed ℝ)} (p:0<c) (mc:G.Mod c) :
   (X.mid Y).scale c mc=(X.scale c mc).mid (Y.scale c mc):=by
 rw [Flag.mid,Flag.mid, <- Flag.scale_add]
 apply HX.Obj.Flag.ext;intro
 rw [Flag.cut_scale p,Flag.cut_scale (by norm_num),Flag.cut_scale (by norm_num),
   Flag.cut_scale p];ring_nf
include v in
lemma Vertical.gossip (coarse:ledgerD<=G) (idc:V.IDC iterCap) :
   Gossip O:=by
 intro n nc I _ a b la lb X lx bx ε p
 have cast:0<=(n:(fixed ℝ))/\(n:(fixed ℝ)) <= iterCap:=⟨trop_hnatCast _,hnatCast_le.mpr nc⟩
 have mn:G.Mod n:=Scale.Mod.of_between (iter_mod.mono coarse) cast.1 cast.2
 let s:=O.dim.sqrt
 have nn:0 <= s:=O.dim.sqrt_props.1
 let r:=(1+4*G.res n)*s
 have:0<=G.res n:=by
   simpa using (Scale.res_le_iff G.mod_zero mn).mpr (AlmostLE.of_le cast.1)
 have rr:0<=r:=by unfold r;positivity
 obtain ⟨m,mx,mp,paid⟩:=mesh p (add_nonneg rr nn)
 let c:=(m:(fixed ℝ))⁻¹
 have cm:G.Mod c:=Scale.mod_inv_of_nontiny (not_not.mpr (Grow.of_nonneg_le zero_le_one mp))
 have pm:(0:(fixed ℝ)) < m:=zero_lt_one.trans_le mp
 have cp:0<c:=inv_pos.mpr pm
 have q:0<=G.res c:=by
   simpa using (Scale.res_le_iff G.mod_zero cm).mpr (AlmostLE.of_le cp.le)
 let W i:=(X i).scale m mx.mod
 have lw:Legal W:=by exact λI_1=>plot_fun λJ r x a=>(Plot.app (Plot.app (Plot.app (Plot.app (Flag.legal_scale J) (legal_auto O J) :) (Plot.app (lx J) a :) :) (legal_auto (↑m) J) :) (plot_proof λi=>mx.mod) :)
 have wb i:(W i).zfloor.ZOn 0 (0+m):=by
   rw [zero_add]
   apply Flag.zOn_zfloor
   simpa [max_eq_left pm.le] using (bx i).scale m mx.mod
 have:=Coins.testable nc
 obtain ⟨Y,ly,by',y0,step⟩:=Vertical.ensemble (v:=v) (o:=0) idc nc mn mx (by rw [hintCast_zero];exact G.mod_zero) la lb (legal_fun λQ _ hi=>(Flag.legal_zfloor.map (legal_auto O Q)).app (lw.map hi)) wb
 obtain ⟨σ,lσ,h⟩:=consensus mn nn Y ly y0 step
 let Z t i:=Y t i (σ t i)
 let U t i:=if t=0 then W i else Z t i
 have dzu t i:(Z t i).d (U t i) <= s:=by
   unfold U;split
   · next e =>
      subst t;unfold Z;rw [y0]
      exact le_of_sq_le_sq ((W i).zfloor_bound.trans
       (by unfold s;rw [O.dim.sqrt_props.2];exact le_max_left ..)) nn
   · simpa
 have lz:Legal Z:=by exact λI_1=>plot_fun λJ r x a=>plot_fun λJ_1 r x_1 a=>Plot.app (Plot.app (Plot.app (ly J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›) (Plot.app (Plot.app (lσ J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›)
 have lu:Legal U:=by exact λI_1=>plot_fun λJ r x a=>plot_fun λJ_1 r x_1 a=>plot_ite (Plot.app (Plot.app (Plot.app (legal_internal_eq J_1) (legal_auto (fixed ℕ) J_1)) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) (legal_auto 0 J_1)) (Plot.app (lw J_1) ‹Plot x_1›) (Plot.app (Plot.app (lz J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›)
 refine ⟨λt i=>(U t i).scale c cm,legal_fun λ _ _ ht=>plot_fun λQ u _ hi =>
   ((((Flag.legal_scale Q).app (legal_auto O Q)).app
     ((lu.map (ht.reindex u)).app hi)).app (legal_auto c Q)).app (plot_proof λ _=>cm),
   λt i => ?_, ?_,λt k i => ?_⟩
 · have bu:(U t i).Within 0 m:=by
     unfold U;split
     · simpa [max_eq_left pm.le] using (bx i).scale m mx.mod
     · simpa using (by' t i (σ t i)).within
   simpa [max_eq_left cp.le,show c*m=1 from inv_mul_cancel₀ pm.ne']
     using bu.scale c cm
 · funext i;dsimp only
   rw [show U 0 i=W i by simp [U]]
   apply HX.Obj.Flag.ext;intro
   unfold W;rw [Flag.cut_scale cp,Flag.cut_scale pm]
   congr 1;unfold c;field_simp
 · have u1:U (t+1) i=Z (t+1) i:=ite_eq_right (by (refine (ask (ad start t) _).use ?_;rintro ⟨_,t⟩);omega)
   dsimp only
   rw [← scale_mid _ _ cp,u1,Flag.d_scale,max_eq_left q]
   refine le_trans (mul_le_mul_of_nonneg_left ?_ q) paid
   exact (Flag.d_triangle _ ((Z t (a t i)).mid (Z t (b t i))) _).trans
     (add_le_add (h t k i) ((mid_dist ..).trans
      (by linarith only [dzu t (a t i),dzu t (b t i)])))
lemma Equipped.gossip {P:Recipient E} (h:Equipped O P)
  {W:C.Obj} (w:Stack O W):Gossip W:=by
 obtain ⟨_,v,g,_⟩:=h.focus w
 exact v.gossip h.coarse g
end OAI.NumberTheory.RankCircuits.XTR
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.RankCircuits.XTR.Vertical
open NSA Growth HX HX.Obj
variable {G H D:Scale} {κ:HX.Sig G} {C:HX G κ} {κ₂:HX.Sig H} {E:HX H κ₂}
variable {V:E.Obj} {O:C.Obj} (v:Vertical D V O)
open ScaleSeq
abbrev shelf:=Scale.of (Cloud 685000000) (Cloud_below (by decide))
lemma shelf_cmp :
  shelf.Mod (Cloud 685000000)/\((Grow (Cloud 685000000) shelf.v 1)) :=
 (Scale.v_of _ _).symm
lemma shelfBase:ledgerD <= shelf :=
 (QS_cmp _).1.expand ((Grow.of_not_flip (Q_Cloud_gap _ _)).expand shelf_cmp.1)
def Script (K:NSA.Obj.{0}) (n:(fixed ℕ)):NSA.Obj:=(readType ((_:(_:PUnit.{1})×ℕ)×Type) (λρ=>Fin ρ.1.2->ρ.2) (push _ (λρ=>Type) _ (push _ (λρ=>ℕ) _ Prog.empty (n)) (K)))
namespace Script
variable {K:NSA.Obj.{0}} {n:(fixed ℕ)} (k:K)
instance [h:HFinite K]:HFinite (Script K n):=by (suffices q7:∀ {K:Type} [h:Finite K] {n:ℕ},Finite (Fin n->K) by exact (zc (λw0=>(zx (K) (zs (Type)) (λw1 w2=>(zp (h) (zy (rep_finite w2)) (λw3 w4=>(zx (n) (zs (ℕ)) (λw5 w6=>(zb (zf (zy (rep_finite (zt (zm (zm zk w6) (w2.reidx w3))))) (λw7=>(@q7 (w1 (w3.run w7)) (w4 w7) (w5 w7))))))))))))));intro K h n;infer_instance
def constant:Script K n:=(Prog.read ((ρ:(_:(_:PUnit.{1})×ℕ)×Type)×ρ.2) (λρ=>Fin ρ.1.1.2->ρ.1.2) (λρ x=>ρ.2) (push _ (λρ=>ρ.2) _ (push _ (λρ=>Type) _ (push _ (λρ=>ℕ) _ Prog.empty (n)) (K)) (k)) _ (zc (λw0=>(zx (K) (zs (Type)) (λw1 w2=>(zd (k) w2 (λw3 w4 w5=>(zx (n) (zs (ℕ)) (λw6 w7=>(zb (zg (zm (zm (zm zk w7) (w2.reidx w3)) w5) (zt (zm (zm zk w7) (w2.reidx w3))))))))))))))
def keep (t:(fixed ℕ)) (w:Script K n):Script K n :=
 (Prog.read ((ρ:(ρ:(_:(_:(_:PUnit.{1})×ℕ)×Type)×ℕ)×(Fin ρ.1.1.2->ρ.1.2))×ρ.1.1.2) (λρ=>Fin ρ.1.1.1.1.2->ρ.1.1.1.2) (λρ i=>if ↑i<ρ.1.1.2 then ρ.1.2 i else ρ.2) (push _ (λρ=>ρ.1.1.2) _ (push _ (λρ=>Fin ρ.1.1.2->ρ.1.2) _ (push _ (λρ=>ℕ) _ (push _ (λρ=>Type) _ (push _ (λρ=>ℕ) _ Prog.empty (n)) (K)) (t)) (w)) (k)) _ (zc (λw0=>(zx (t) (zs (ℕ)) (λw1 w2=>(zx (n) (zs (ℕ)) (λw3 w4=>(zx (K) (zs (Type)) (λw5 w6=>(zd (w) (zt (zm (zm zk w4) w6)) (λw7 w8 w9=>(zd (k) (w6.reidx w7) (λw10 w11 w12=>(zb (zg (zm (zm (zm (zm (zm zk ((w4.reidx w7).reidx w10)) ((w6.reidx w7).reidx w10)) ((w2.reidx w7).reidx w10)) (w9.reidx w10)) w12) (zt (zm (zm zk ((w4.reidx w7).reidx w10)) ((w6.reidx w7).reidx w10))))))))))))))))))
def read (t:(fixed ℕ)) (w:Script K n):K :=
 (Prog.read ((ρ:(ρ:(_:(_:(_:PUnit.{1})×Type)×ℕ)×ℕ)×(Fin ρ.2->ρ.1.1.2))×ρ.1.1.1.2) (λρ=>ρ.1.1.1.1.2) (λρ=>if h:ρ.1.1.1.2<ρ.1.1.2 then ρ.1.2 ⟨ρ.1.1.1.2,h⟩ else ρ.2) (push _ (λρ=>ρ.1.1.1.2) _ (push _ (λρ=>Fin ρ.2->ρ.1.1.2) _ (push _ (λρ=>ℕ) _ (push _ (λρ=>ℕ) _ (push _ (λρ=>Type) _ Prog.empty (K)) (t)) (n)) (w)) (k)) _ (zc (λw0=>(zx (t) (zs (ℕ)) (λw1 w2=>(zx (n) (zs (ℕ)) (λw3 w4=>(zx (K) (zs (Type)) (λw5 w6=>(zd (w) (zt (zm (zm zk w4) w6)) (λw7 w8 w9=>(zd (k) (w6.reidx w7) (λw10 w11 w12=>(zb (zg (zm (zm (zm (zm (zm zk ((w6.reidx w7).reidx w10)) ((w2.reidx w7).reidx w10)) ((w4.reidx w7).reidx w10)) (w9.reidx w10)) w12) ((w6.reidx w7).reidx w10))))))))))))))))
lemma keepLaw:Legal (@keep K n k):=by
 refine legal_fun λ _ _ a=>plot_fun λI r _ b => ?_
 exact plot_read _ _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _
  (plot_push _ _ (plot_push _ _ (legal_auto Prog.empty I) (legal_auto n I)) (legal_auto K I))
  (a.reindex r)) b) (legal_auto k I))
lemma readLaw:Legal (@read K n k):=by
 refine legal_fun λ _ _ a=>plot_fun λI r _ b => ?_
 exact plot_read _ _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _
  (plot_push _ _ (plot_push _ _ (legal_auto Prog.empty I) (legal_auto K I)) (a.reindex r))
  (legal_auto n I)) b) (legal_auto k I))
lemma extend (w:Script K n) {t} (h:t<n) (j:K) :
  ∃ u,keep k t (keep k (t+1) u)=keep k t w/\read k t (keep k (t+1) u)=j:=by
 revert h
 refine (ask (ad (ad (ad (ad (ad (ad start K) n) t) k) w) j) _).use ?_
 rintro ⟨⟨⟨⟨⟨⟨_,K⟩,n⟩,t⟩,k⟩,w⟩,j⟩ h
 change t<n at h
 change ∃ u:Fin n->K,(λi:Fin n=>if i.val<t then
  (if i.val<t+1 then u i else k) else k)=(λi=>if i.val<t then w i else k) ∧
  (if l:t<n then (λi:Fin n=>if i.val<t+1 then u i else k) ⟨t,l⟩ else k)=j
 refine ⟨λi=>if i.val=t then j else w i, ?_,by simp [h]⟩
 funext i
 by_cases a:i.val<t
 · simp [a,a.ne,show i.val<t+1 by omega]
 · simp [a]
lemma script_bound [h:HFinite K] {u v:(fixed ℝ)}
  (c:(hcard K:(fixed ℝ))<=hexp u) (b:n*u<=v) :
  0<=(hcard (Script K n):(fixed ℝ))/\(hcard (Script K n):(fixed ℝ))<=hexp v:=by
 have hh:=h.out
 revert hh c b
 refine (ask (ad (ad (ad (ad start K) n) u) v) _).use ?_
 rintro ⟨⟨⟨⟨_,K⟩,n⟩,u⟩,v⟩ c b h
 change Finite K at h
 change (Nat.card K:ℝ)<=Real.exp u at c
 change (n:ℝ)*u<=v at b
 change 0<=(Nat.card (Fin n->K):ℝ)/\(Nat.card (Fin n->K):ℝ)<=Real.exp v
 refine ⟨by positivity,?_⟩
 refine le_trans ?_ (Real.exp_le_exp.mpr b)
 rw [Real.exp_nat_mul]
 rw [Nat.card_fun]
 rw [Nat.card_fin,Nat.cast_pow]
 exact pow_le_pow_left₀ (by positivity) c n
lemma fit [shelf.Small K]:Testable (Script K iterCap):=by
 have:=shelf.small_hFinite K
 rw [testable_iff_card]
 have c:(hcard K:fixed ℝ)<=Cloud 680000000 :=
  ((Cloud_gap (by decide:680000000<685000000)).lt_of_mod
    ((shelf.small_mod K).expand shelf_cmp.2) (Cloud_pos _).le).le
 have b:(iterCap:fixed ℝ)*Slack 680000000<=Slack 600000000 :=
  ((Slack_gap (by decide:600000000<680000000)).lt_of_mod
    ((Grow.selfBound _).mulOne (Grow.selfBound _)) (Slack_positive _).le).le
 have r:0<=(hcard (Script K iterCap):(fixed ℝ)) ∧
    (hcard (Script K iterCap):(fixed ℝ))<=Cloud 600000000:=script_bound c b
 exact (Grow.of_nonneg_le r.1 r.2).trans
  (Grow.of_not_flip (Cloud_below (by decide:0<600000000)))
end Script
end OAI.NumberTheory.RankCircuits.XTR.Vertical
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open OAI.NumberTheory.RankCircuits.NSA
namespace OAI.NumberTheory.RankCircuits.XTR.Current
open NSA Growth Tally
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} {V:C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM
lemma route (go:Gossip V) {n:(fixed ℕ)} (hn:n <= iterCap)
  {I:NSA.Obj.{0}} [Testable I] (m a b:(fixed ℕ)->I->I) (X:I->V.Flag)
  (wx:∀ i,(X (m 0 i)).Within 0 1) (mm:∀ t i,m t (m t i)=m t i)
  {ε:G.R} (p:0<ε)
  (lm:Legal m:=by exact byPlot _) (la:Legal a:=by exact byPlot _) (lb:Legal b:=by exact byPlot _)
  (lx:Legal X:=by exact byPlot _) :
  ∃ Y:(fixed ℕ)->I->V.Flag,Legal Y/\(∀ t i,(Y t i).Within 0 1) ∧
   (∀ i,Y 0 i=X (m 0 i))/\(∀ t i,Y t (m t i)=Y t i) ∧
   ∀ t<n, ∀ i,(Y (t+1) i).d
    ((Y t (a t (m (t+1) i))).mid (Y t (b t (m (t+1) i))))<=ε:=by
 obtain ⟨Y,ly,wy,y0,h⟩:=go hn (λt i=>m t (a t i)) (λt i=>m t (b t i))
  (legal_fun λ _ _ ht=>plot_fun λQ u _ hi =>
   (lm.map (ht.reindex u)).app ((la.map (ht.reindex u)).app hi))
  (legal_fun λ _ _ ht=>plot_fun λQ u _ hi =>
   (lm.map (ht.reindex u)).app ((lb.map (ht.reindex u)).app hi))
  (X:=λi=>X (m 0 i)) (legal_fun λQ _ hi=>lx.map ((lm.map (legal_auto 0 Q)).app hi)) wx p
 exact ⟨λt i=>Y t (m t i),legal_fun λ _ _ ht=>plot_fun λQ u _ hi =>
  (ly.map (ht.reindex u)).app ((lm.map (ht.reindex u)).app hi),λ _ _=>wy _ _,λi=>by simp [y0,mm],
  λt i=>by simp [mm],λt l i=>h t l _⟩
abbrev Draw (n:(fixed ℕ)) (J:NSA.Obj.{0}):=(Arr (HFin n) J)
variable {n:(fixed ℕ)} {J:NSA.Obj.{0}}
def peek [j:Nonempty J] (t:(fixed ℕ)) (x:Draw n J):J :=
 (by
  refine (im (ad (ad (ad (ad (ad start J) n) x) t) (Classical.ofNonempty:J)) _).pick ?_
  exact λρ=>if h:ρ.1.2<ρ.1.1.1.2 then ρ.1.1.2 ⟨ρ.1.2,h⟩ else ρ.2)
def wipe [j:Nonempty J] (t:(fixed ℕ)) (x:Draw n J):Draw n J :=
 (by
  refine (im (ad (ad (ad (ad (ad start J) n) x) t) (Classical.ofNonempty:J)) _).pick ?_
  exact λρ i=>if i.val<ρ.1.2 then ρ.1.1.2 i else ρ.2)
variable [Nonempty J]
lemma legal_peek {n:fixed ℕ}:Legal (λt (x:Draw n J)=>peek t x):=by
 refine legal_fun λ _ _ ht=>plot_fun λQ u _ hx => ?_
 let A:=(_:(_:Unit)×Type)×ℕ
 let B:=(ρ:A)×(Fin ρ.2->ρ.1.2)
 let C:=(_:B)×ℕ
 let D:=(ρ:C)×ρ.1.1.1.2
 exact Transfer.Prog.plot_read D (λρ=>ρ.1.1.1.1.2)
  (λρ=>if h:ρ.1.2<ρ.1.1.1.2 then ρ.1.1.2 ⟨ρ.1.2,h⟩ else ρ.2)
  (Transfer.Prog.plot_push C (λρ=>ρ.1.1.1.2)
   (Transfer.Prog.plot_push B (λ _=>ℕ)
    (Transfer.Prog.plot_push A (λρ=>Fin ρ.2->ρ.1.2) (legal_auto _ Q) hx)
     (ht.reindex u)) (legal_auto (Classical.ofNonempty:J) Q))
lemma legal_wipe {n:fixed ℕ}:Legal (λt (x:Draw n J)=>wipe t x):=by
 refine legal_fun λ _ _ ht=>plot_fun λQ u _ hx => ?_
 let A:=(_:(_:Unit)×Type)×ℕ
 let B:=(ρ:A)×(Fin ρ.2->ρ.1.2)
 let C:=(_:B)×ℕ
 let D:=(ρ:C)×ρ.1.1.1.2
 exact Transfer.Prog.plot_read D (λρ=>Fin ρ.1.1.1.2->ρ.1.1.1.1.2)
  (λρ=>λi=>if i.val<ρ.1.2 then ρ.1.1.2 i else ρ.2)
  (Transfer.Prog.plot_push C (λρ=>ρ.1.1.1.2)
   (Transfer.Prog.plot_push B (λ _=>ℕ)
    (Transfer.Prog.plot_push A (λρ=>Fin ρ.2->ρ.1.2) (legal_auto _ Q) hx)
     (ht.reindex u)) (legal_auto (Classical.ofNonempty:J) Q))
@[simp] theorem wipe_idem (t) (x:Draw n J):wipe t (wipe t x)=wipe t x:=by
 (refine (ask (ad (ad (ad (ad (ad start J) n) x) t) (Classical.ofNonempty:J)) _).use ?_;rintro ⟨⟨⟨⟨⟨_,J⟩,n⟩,x⟩,t⟩,defJ⟩);funext;simp;omega
@[simp] theorem wipe_step (t) (x:Draw n J):wipe t (wipe (t+1) x)=wipe t x:=by
 (refine (ask (ad (ad (ad (ad (ad start J) n) x) t) (Classical.ofNonempty:J)) _).use ?_;rintro ⟨⟨⟨⟨⟨_,J⟩,n⟩,x⟩,t⟩,defJ⟩);funext;simp;grind
@[simp] theorem peek_step (t) (x:Draw n J):peek t (wipe (t+1) x)=peek t x:=by
 (refine (ask (ad (ad (ad (ad (ad start J) n) x) t) (Classical.ofNonempty:J)) _).use ?_;rintro ⟨⟨⟨⟨⟨_,J⟩,n⟩,x⟩,t⟩,defJ⟩);dsimp +instances only [ask,im,Sigma.casesOn];split <;> simp
lemma refresh [Testable J] [Testable (Draw n J)] {t} (l:t<n)
  (f:Draw n J->J->G.R) (h:∀ x j,f (wipe t x) j=f x j)
  (lf:Legal f:=by exact byPlot _) :
  ravg (λx=>f x (peek t x))=ravg (λx=>ravg (f x)):=by
 obtain ⟨i,e⟩:∃ i:HFin n,hval i=t:=by (revert l;refine (ask (ad (ad start t) n) _).use ?_;rintro ⟨⟨_,t⟩,n⟩ l);exact ⟨⟨t,l⟩,rfl⟩
 subst t
 rw [ravg_put i _ (legal_fun λQ _ hx=>(lf.map hx).app
  (((legal_peek Q).app (legal_auto (hval i) Q)).app hx))]
 congr 1;funext x;congr 1;funext j
 rw [← h]
 have a:peek (hval i) (put x i j)=j:=by (refine (ask (ad (ad (ad (ad (ad (ad start J) n) x) i) j) (Classical.ofNonempty:J)) _).use ?_;rintro ⟨⟨⟨⟨⟨⟨_,J⟩,n⟩,x⟩,i⟩,j⟩,defJ⟩);simp
 have b:wipe (hval i) (put x i j)=wipe (hval i) x:=by
  (refine (ask (ad (ad (ad (ad (ad (ad start J) n) x) i) j) (Classical.ofNonempty:J)) _).use ?_;rintro ⟨⟨⟨⟨⟨⟨_,J⟩,n⟩,x⟩,i⟩,j⟩,defJ⟩);funext u;by_cases e:u=i <;> simp [e]
 rw [a,b,h]
end Current
namespace Current
open NSA Growth Tally
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} {V:C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM
abbrev Toss (n:(fixed ℕ)):=Draw n Bit
abbrev Route (n:(fixed ℕ)) (J:NSA.Obj.{0}):=(ProdObj (Draw n J) (Toss n))
variable {n:(fixed ℕ)} {I J:NSA.Obj.{0}} [Nonempty J]
variable (g:Net I J)
open scoped Classical
open NSA.ShelfModel
def walkCore {P R:Type} {k:ℕ} (g:R->Equiv.Perm P) (x:Fin k->R)
  (y:Fin k->Bool) (t:ℕ):Equiv.Perm P :=
 Nat.rec 1 (λi p=>if h:i<k then p*if y ⟨i,h⟩=false then 1 else g (x ⟨i,h⟩) else p) t
lemma walkCoreSucc {P R:Type} {k:ℕ} (g:R->Equiv.Perm P) (x:Fin k->R)
  (y:Fin k->Bool) (t:ℕ) (l:t<k) :
  walkCore g x y (t+1)=walkCore g x y t *
   (if y ⟨t,l⟩=false then 1 else g (x ⟨t,l⟩)):=by
 unfold walkCore;simp [Nat.rec,dif_pos l]
lemma walkCoreWipe {P R:Type} {k:ℕ} (g:R->Equiv.Perm P) (x:Fin k->R)
    (y:Fin k->Bool) (t u:ℕ) (b:Bool) (h:t<=u) :
    walkCore g x (λi=>if i.val<u then y i else b) t=walkCore g x y t:=by
  induction t with
  | zero=>rfl
  | succ t ih =>
    have v:walkCore g x (λi=>if i.val<u then y i else b) t=walkCore g x y t :=
      ih (by omega)
    unfold walkCore at *
    simp only [Nat.rec,v]
    split <;> simp [show t<u from h]
lemma walkArrV {Γ:Type _} {D:Context Γ} {A B:NSA.Obj.{0}} {a b:Γ->Type}
  (h:Val D A a) (k:Val D B b):Val D (Arr A B) (λt=>a t->b t) :=
 ⟨λs=>rep_arr (h.get s) (k.get s)⟩
lemma walkFinV {Γ:Type _} {D:Context Γ} {x:fixed ℕ} {f:Γ->ℕ}
  (h:Val D x (a:=λ _=>ℕ) f):Val D (HFin x) (λt=>Fin (f t)) :=
 ⟨λs=>rep_hfin (h.get s)⟩
lemma walkPermV {Γ:Type _} {D:Context Γ} {A:NSA.Obj.{0}} {a:Γ->Type}
  (h:Val D A a):Val D (HPerm A) (λt=>Equiv.Perm (a t)) :=
 ⟨λs=>rep_equiv (h.get s) (h.get s)⟩
abbrev walkFrame (g:Net I J) (x:Draw n J) (y:Toss n) :=
 let A:=extend start I constV
 let B:=extend A n constV
 let C:=extend B y (walkArrV (walkFinV here) constV)
 let D:=extend C J constV
 let E:=extend D g (walkArrV here (walkPermV (prev (prev (prev here)))))
 extend E x (walkArrV (walkFinV (prev (prev (prev here)))) (prev here))
def walk (t:(fixed ℕ)) (x:Draw n J) (y:Toss n):HPerm I :=
 (Image.mk (C:=extend (walkFrame g x y) t constV) (I:=HPerm I) _
  (walkPermV (prev (prev (prev (prev (prev (prev here)))))))).pick
  (λρ=>walkCore ρ.1.1.2 ρ.1.2 ρ.1.1.1.1.2 ρ.2)
omit [Nonempty J] in
lemma walkLegal {n:fixed ℕ}:Legal (λt (x:Draw n J) y=>walk g t x y):=by
 refine legal_fun λ _ _ ht=>plot_fun λ _ u _ hx=>plot_fun λQ w _ hy => ?_
 let A:=(_:(_:Unit)×Type)×ℕ
 let B:=(ρ:A)×(Fin ρ.2->Bool)
 let C:=(_:B)×(Type)
 let D:=(ρ:C)×(ρ.2->Equiv.Perm ρ.1.1.1.2)
 let E:=(ρ:D)×(Fin ρ.1.1.1.2->ρ.1.2)
 let F:=(_:E)×(ℕ)
 exact Transfer.Prog.plot_read F (λρ=>Equiv.Perm ρ.1.1.1.1.1.1.2)
  (λρ=>walkCore ρ.1.1.2 ρ.1.2 ρ.1.1.1.1.2 ρ.2)
  (Transfer.Prog.plot_push E (λ _=>ℕ)
   (Transfer.Prog.plot_push D (λρ=>Fin ρ.1.1.1.2->ρ.1.2)
   (Transfer.Prog.plot_push C (λρ=>ρ.2->Equiv.Perm ρ.1.1.1.2)
   (Transfer.Prog.plot_push B (λ _=>Type)
   (Transfer.Prog.plot_push A (λρ=>Fin ρ.2->Bool)
   (legal_auto _ Q) hy) (legal_auto J Q)) (legal_auto g Q)) (hx.reindex w)) ((ht.reindex u).reindex w))
lemma permAt:Legal (λ(g:HPerm I) (i:I)=>g i) :=
 legal_fun λ _ _ hg=>plot_fun λQ w _ hi =>
  Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _
   (Transfer.Prog.plot_push _ _ (legal_auto _ Q) (hg.reindex w)) hi)
lemma permMul:Legal (λ(g h:HPerm I)=>g*h) :=
 legal_fun λ _ _ hg=>plot_fun λQ w _ hh =>
  Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _
   (Transfer.Prog.plot_push _ _ (legal_auto _ Q) hh) (hg.reindex w))
omit [Nonempty J] in
@[simp] theorem walk_zero (x:Draw n J) (y):walk g 0 x y=1:=by (refine (ask (walkFrame g x y) _).use ?_;rintro ⟨⟨⟨⟨⟨⟨_,I⟩,n⟩,y⟩,J⟩,g⟩,x⟩);rfl
lemma walk_succ {t} (l:t<n) (x:Draw n J) (y:Toss n) :
  walk g (t+1) x y=walk g t x y*(if peek t y=std false then 1 else g (peek t x)):=by
 split <;> rename_i e
 all_goals
  revert l e
  refine (ask (ad (ad (ad (walkFrame g x y) t) (Classical.ofNonempty:J))
   (Classical.ofNonempty:Bit)) _).use ?_
  rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨_,I⟩,n⟩,y⟩,J⟩,g⟩,x⟩,t⟩,defJ⟩,defBit⟩ l e
  dsimp +instances only [ask,im,Sigma.casesOn] at *
  simp only [dif_pos l] at *
  rw [walkCoreSucc _ _ _ _ l]
  simp only [e,if_true,if_false]
  rfl
omit [Nonempty J] in
lemma walk_wipe (t) (x:Draw n J) (y:Toss n) :
  walk g t x (wipe t y)=walk g t x y:=by
 (refine (ask (ad (ad (walkFrame g x y) t) (Classical.ofNonempty:Bit)) _).use ?_;rintro ⟨⟨⟨⟨⟨⟨⟨⟨_,I⟩,n⟩,y⟩,J⟩,g⟩,x⟩,t⟩,defBit⟩)
 exact walkCoreWipe g x y t t defBit le_rfl
lemma walk_mean [Testable (Toss n)] {t} (l:t<n) (x:Draw n J) (i:I)
  (f:I->G.R) (lf:Legal f:=by exact byPlot _) :
  ravg (λy=>f (walk g (t+1) x y i)) =
  (ravg (λy=>f (walk g t x y i)) +
   ravg (λy=>f (walk g t x y (g (peek t x) i))))/2:=by
 have lw:=((walkLegal g).app (legal_auto t)).app (legal_auto x)
 have lp:Legal (λb:Bit=>if b=std false then (1:HPerm I) else g (peek t x)) :=
  legal_fun λQ _ hb=>plot_ite
   (((legal_internal_eq Q).app (legal_auto Bit Q)).app hb |>.app (legal_auto (std false) Q))
   (legal_auto 1 Q) (legal_auto _ Q)
 have ls:Legal (λy b=>f ((walk g t x y *
   (if b=std false then 1 else g (peek t x))) i)) :=
  legal_fun λ _ _ hy=>plot_fun λQ u _ hb=>lf.map
   (((permAt Q).app (((permMul Q).app (lw.map (hy.reindex u))).app (lp.map hb))).app
    (legal_auto i Q))
 have lk j:Legal (λy=>f (walk g t x y j)):=legal_fun λQ _ hy =>
  lf.map (((permAt Q).app (lw.map hy)).app (legal_auto j Q))
 have lav:Legal (λy=>ravg (λb=>f ((walk g t x y *
   (if b=std false then 1 else g (peek t x))) i))) :=
  legal_fun λQ _ hy=>(((((legal_ravg Q).app (legal_auto Bit Q)).app
   (plot_proof λ _=>(inferInstance:Testable Bit))).app (plot_proof _)).app (plot_proof _)).app (ls.map hy)
 simp only [walk_succ g l]
 rw [refresh l (λy b=>f ((walk g t x y *
  (if b=std false then 1 else g (peek t x))) i)) (by simp [walk_wipe]) ls]
 refine Sums.pointwise _ _ false (Sums.self _ _ lav) (Sums.div _ _ (Sums.add _ (Sums.self _ _ (lk _)) (Sums.self _ _ (lk _)))) True.intro ?_;intro y
 have a:(std true:Bit)≠std false:=by refine (ask start _).use ?_;intro;exact (show true≠false by decide)
 rw [ravg_bit _ (ls.app (legal_auto y))]
 simp [a]
def power [Testable (Route n J)]:Net I (Route n J) :=
 (show Legal (λz:Route n J=>walk g n (ifst z) (isnd z)) from legal_fun λQ _ hz =>
  ((((walkLegal g Q).app (legal_auto n Q)).app (legal_ifst.map hz)).app (legal_isnd.map hz))).internal.choose
omit [Nonempty J] in
lemma power_eq [Testable (Route n J)] (z:Route n J) :
  power g z=walk g n (ifst z) (isnd z) :=
 congrFun (show Legal (λz:Route n J=>walk g n (ifst z) (isnd z)) from legal_fun λQ _ hz =>
  ((((walkLegal g Q).app (legal_auto n Q)).app (legal_ifst.map hz)).app (legal_isnd.map hz))
  ).internal.choose_spec.symm z
end Current
end XTR
end RankCircuits
end NumberTheory
end OAI
end
noncomputable section
namespace OAI.NumberTheory.RFS.FinSum
open Stage.Obj
variable {D:Script} [TapeTheory] {S:FinSum D}
variable {s:S.menu} {X:(S.slot s).obj.Cut}
lemma mask_suffix (S:FinSum D) (s:S.menu) (t):S.Mask s (S.suffix s t):=by
  rcases S.suffix_cases s t with e | ⟨v,h,e⟩ <;> rw [e]
  · exact .top
  · exact .ker _ h
namespace Mask
lemma range {T:D.Bop} (h:T.Rat):S.Mask s ((S.slot s).act T).range :=
 top.map h
lemma branch (h:S.Mask s X) (σ):S.Mask s ((S.slot s).branch σ X) :=
 h.map (D.rat_proj _)
lemma good (h:S.Mask s X):(S.slot s).Good X:=by
  induction h with
  | bot=>exact (S.slot s).good_bot
  | top=>exact (S.slot s).good_top
  | view hx=>exact hx.good_view _
  | ker t ht =>
    rw [← S.suffix_some s ht]
    exact S.good_suffix _ _
  | inf _ _ h k=>exact h.inf k
  | sup _ _ h k=>exact h.sup k
  | map _ r h=>exact h.map (S.full _) r
  | comap _ r h=>exact h.comap (S.full _) r
lemma stable (h:S.Mask s X):(S.slot s).Stable X:=by
  induction h with
  | bot=>exact (S.slot s).stable_bot
  | top=>exact (S.slot s).stable_top
  | view hx =>
    exact λq d=>(S.tie.stable_view_iff s hx.good (D.rat_pow q d)).mpr
      (S.tape.stable_scalar (D.rat_pow ..) (D.scalar_pow ..) hx.adm)
  | ker t ht =>
    rw [← S.suffix_some s ht]
    exact λq d=>S.act_suffix s _ (D.rat_lift (D.rat_pow q d))
  | inf _ _ h k=>exact h.inf k
  | sup _ _ h k=>exact h.sup k
  | map _ r h=>exact h.map r
  | comap _ r h=>exact h.comap r
lemma split (h:S.Mask s X):(S.slot s).Split X:=by
  induction h with
  | bot=>exact (S.slot s).split_bot
  | top=>exact (S.slot s).split_top
  | view hx=>exact S.tie.split _ hx.good
  | ker t ht =>
    rw [← S.suffix_some s ht]
    exact S.split_suffix _ _
  | inf _ _ h k=>exact h.inf k
  | sup _ _ h k=>exact h.sup k
  | map _ r h=>exact h.map r
  | comap _ r h=>exact h.comap r
end Mask
end OAI.NumberTheory.RFS.FinSum
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA
open Pin21
namespace OAI.NumberTheory.RankCircuits.XTR.Current
open NSA Growth Tally
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} {V:C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM
variable {n:(fixed ℕ)} {I J:NSA.Obj.{0}} [Nonempty I] [Nonempty J]
variable [Testable I] [Testable J] [Testable (Draw n J)] [Testable (Toss n)]
structure Trail (g:Net I J) (X:I->V.Flag) (ε:G.R)
  (Y:(fixed ℕ)->Draw n J->I->V.Flag):Prop where
 dim:V.dim=1
 lx:Legal X
 ly:Legal Y
 unit:∀ t x i,(Y t x i).Within 0 1
 wipe (t x):Y t (wipe t x)=Y t x
 start (x):Y 0 x=X
 step (t) (l:t<n) (x i):(Y (t+1) x i).d
   ((Y t x i).mid (Y t x (g (peek t x) i)))<=ε
namespace Trail
variable {g:Net I J} {X:I->V.Flag} {ε:G.R} {Y:(fixed ℕ)->Draw n J->I->V.Flag}
 (H:Trail g X ε Y)
omit [Nonempty I] [Testable J] [Testable (Toss n)] in
lemma install (dim:V.dim=1) (go:Gossip V) (hn:n <= iterCap) (g:Net I J)
  (lx:Legal X) (wx:∀ i,(X i).Within 0 1) (p:0<ε) :
  ∃ Y:(fixed ℕ)->Draw n J->I->V.Flag,Trail g X ε Y:=by
 obtain ⟨Z,lz,wz,z0,m,s⟩:=route go hn
  (λt (z:(ProdObj (Draw n J) I))=>ipair (Current.wipe t (ifst z)) (isnd z))
  (λ _ z=>z) (λt z=>ipair (ifst z) (g (peek t (ifst z)) (isnd z)))
  (λz=>X (isnd z)) (λz=>wx _) (by simp) p
  (legal_fun λ _ _ ht=>plot_fun λQ u _ hz =>
   ((legal_ipair Q).app (((legal_wipe Q).app (ht.reindex u)).app (legal_ifst.map hz))).app
    (legal_isnd.map hz))
  (legal_fun λ _ _ _=>plot_fun λ _ _ _ hz=>hz)
  (legal_fun λ _ _ ht=>plot_fun λQ u _ hz =>
   have hx:=legal_ifst.map hz
   have hj:=((legal_peek Q).app (ht.reindex u)).app hx
   ((legal_ipair Q).app hx).app (((permAt Q).app
    ((legal_ieval_const g Q).app hj)).app (legal_isnd.map hz)))
  (legal_fun λ _ _ hz=>lx.map (legal_isnd.map hz))
 have e t x i:Z t (ipair (Current.wipe t x) i)=Z t (ipair x i):=by
  simpa using m t (ipair x i)
 refine ⟨λt x i=>Z t (ipair x i),dim,lx,legal_fun λ _ _ ht=>plot_fun λ _ u _ hx =>
  plot_fun λQ w _ hi=>(lz.map ((ht.reindex u).reindex w)).app
   (((legal_ipair Q).app (hx.reindex w)).app hi),λ _ _ _=>wz _ _,
  λt x=>funext (e t x),λx=>by funext;simp [z0],λt l x i => ?_⟩
 have e' j:Z t (ipair (Current.wipe (t+1) x) j)=Z t (ipair x j):=by
  rw [← e,wipe_step,e]
 simpa [e'] using s t l (ipair x i)
include H
omit [Testable (Toss n)] in
lemma fall (t) (l:t<n) :
  ravg (λx=>variance (Y (t+1) x)) ≤
   ravg (λx=>variance (Y t x) - edge g (Y t x)/2)+4*ε:=by
 have ly:Legal Y:=H.ly
 have lv u:Legal (λx=>variance (Y u x)) :=
  legal_fun λQ _ hx=>(((((legal_variance Q).app (legal_auto V Q)).app (legal_auto I Q)).app
   (plot_proof λ _ => ‹Testable I›)).app (plot_proof _)).app
   ((ly.map (legal_auto u Q)).app hx)
 have lc:Legal (λx j=>cost (Y t x) (g j)) :=
  legal_fun λ _ _ hx=>plot_fun λQ u _ hj =>
   ((((((legal_cost Q).app (legal_auto V Q)).app (legal_auto I Q)).app
    (plot_proof λ _ => ‹Testable I›)).app (plot_proof _)).app
    ((ly.map (legal_auto t Q)).app (hx.reindex u))).app ((legal_ieval_const g Q).app hj)
 have le:Legal (λx=>edge g (Y t x)) :=
  legal_fun λQ _ hx=>(((((legal_ravg Q).app (legal_auto J Q)).app
   (plot_proof λ _ => ‹Testable J›)).app (plot_proof _)).app (plot_proof _)).app (lc.map hx)
 have lcp:Legal (λx=>cost (Y t x) (g (peek t x))) :=
  legal_fun λQ _ hx=>(lc.map hx).app (((legal_peek Q).app (legal_auto t Q)).app hx)
 have ls:Legal (λx=>variance (Y t x) - edge g (Y t x)/2):=by
  simp only [div_eq_mul_inv]
  exact legal_fun λQ _ hx=>(Scale.legal_sub.map ((lv t).map hx)).app
   ((Scale.legal_mul.map (le.map hx)).app (legal_auto (2:G.R)⁻¹ Q))
 have c:ravg (λx=>edge g (Y t x)) =
   ravg (λx=>cost (Y t x) (g (peek t x))) :=
  (refresh l (λx j=>cost (Y t x) (g j)) (by simp [H.wipe]) lc).symm
 suffices ravg (λx=>variance (Y (t+1) x)) ≤
   ravg (λx=>variance (Y t x)) - ravg (λx=>edge g (Y t x))/2+4*ε from
  this.trans (by refine Sums.pointwise _ _ false (Sums.add _ (Sums.sub _ (Sums.self _ _ (lv t)) (Sums.div _ _ (Sums.self _ _ le))) (Display.probability _ _ _ rfl)) (Sums.add _ (Sums.self _ _ ls) (Display.probability _ _ _ rfl)) True.intro ?_;intro;exact le_rfl)
 rw [c]
 refine Sums.pointwise _ _ false (Sums.self _ _ (lv (t+1))) (Sums.add _ (Sums.sub _ (Sums.self _ _ (lv t)) (Sums.div _ _ (Sums.self _ _ lcp))) (Display.probability _ _ _ rfl)) True.intro ?_;intro x
 exact variance_step H.dim ((ly.app (legal_auto t)).app (legal_auto x))
  ((ly.app (legal_auto (t+1))).app (legal_auto x)) (H.unit t x) (H.unit _ x) (H.step t l x)
omit [Nonempty I] [Testable J] [Testable (Draw n J)] in
lemma unfold_trail (m:G.Mod n) (w:V.Flag) (wx:w.Within 0 1)
   (x:Draw n J) (i:I) :
   e w (Y n x i)<=ravg (λy=>e w (X (walk g n x y i)))+G.res n*(2*ε):=by
 have ly:Legal Y:=H.ly
 have lx:Legal X:=H.lx
 have le:Legal (λi=>e w (X i)):=legal_fun λQ _ hi =>
   (((legal_e Q).app (legal_auto V Q)).app (legal_auto w Q)).app (lx.map hi)
 have lv:Legal (λt j y=>e w (X (walk g t x y j))) :=
   legal_fun λ _ _ ht=>plot_fun λ _ u _ hj=>plot_fun λQ r _ hy =>
    le.map (((permAt Q).app ((((walkLegal g Q).app ((ht.reindex u).reindex r)).app
     (legal_auto x Q)).app hy)).app (hj.reindex r))
 have lav:=avgDag lv
 have h:=propagate m
   (f:=λt j=>e w (Y t x j) - ravg (λy=>e w (X (walk g t x y j))))
   (a:=0) (r:=2*ε) (by simp [H.start]) ?_ n le_rfl i
   (legal_fun λ _ _ ht=>plot_fun λQ u _ hj=>(Scale.legal_sub.map
    ((((legal_e Q).app (legal_auto V Q)).app (legal_auto w Q)).app
     (((ly.map (ht.reindex u)).app (legal_auto x Q)).app hj))).app
     ((lav.map (ht.reindex u)).app hj))
 · linarith only [h]
 · intro t l j p hp
   rw [walk_mean g l x j (λi=>e w (X i)) le]
   have b:=step_one H.dim (H.unit _ _ _) wx (H.step t l x j)
   simp only [← e_comm w] at b
   linarith only [b,hp j,hp (g (peek t x) j),e_nonneg (Y t x j) (Y t x (g (peek t x) j))]
omit H in
private lemma lagOuter {P:NSA.Obj.{0}} [Nonempty P] [Testable P] [HFinite P]
  {f g:P->G.R} {a b:G.R} (l:Legal f) (r:Legal g)
  (h:∀ x,a<=4*f x+6*(g x+b)) :
  a<=4*ravg f+6*(ravg g+b):=by
 refine Sums.pointwise _ _ false (Display.probability _ _ _ rfl)
  (Sums.add _ (Sums.mul_left _ _ (Sums.self _ _ l))
   (Sums.mul_left _ _ (Sums.add _ (Sums.self _ _ r) (Display.probability _ _ _ rfl))))
  True.intro h
omit H in
private lemma lagInner {P:NSA.Obj.{0}} [Nonempty P] [Testable P] [HFinite P]
  {f g:P->G.R} {a:G.R} (l:Legal f) (r:Legal g)
  (h:∀ x,f x<=g x+a):ravg f<=ravg g+a:=by
 refine Sums.pointwise _ _ false (Sums.self _ _ l)
  (Sums.add _ (Sums.self _ _ r) (Display.probability _ _ _ rfl)) True.intro h
lemma lag (m:G.Mod n) :
  variance X<=4*ravg (λx=>variance (Y n x)) +
   6*(edge (power (n:=n) g) X+G.res n*(2*ε)):=by
 have ly:Legal Y:=H.ly
 have lx:Legal X:=H.lx
 have lv:Legal (λx=>variance (Y n x)) :=
  legal_fun λQ _ hx=>(((((legal_variance Q).app (legal_auto V Q)).app (legal_auto I Q)).app
   (plot_proof λ _ => ‹Testable I›)).app (plot_proof _)).app
   ((ly.map (legal_auto n Q)).app hx)
 have ls:Legal (λx:Draw n J=>λy:Toss n=>cost X (walk g n x y)) :=
  legal_fun λ _ _ hx=>plot_fun λQ u _ hy =>
   ((((((legal_cost Q).app (legal_auto V Q)).app (legal_auto I Q)).app
    (plot_proof λ _ => ‹Testable I›)).app (plot_proof _)).app (lx Q)).app
    ((((walkLegal g Q).app (legal_auto n Q)).app (hx.reindex u)).app hy)
 have lr:Legal (λx:Draw n J=>ravg λy=>cost X (walk g n x y)) :=
  legal_fun λQ _ hx=>(((((legal_ravg Q).app (legal_auto (Toss n) Q)).app
   (plot_proof λ _ => ‹Testable (Toss n)›)).app (plot_proof _)).app (plot_proof _)).app
   (ls.map hx)
 unfold edge
 simp only [power_eq]
 rw [←ravg_pair' (λx:Draw n J=>λy:Toss n =>
   ravg λi=>(X i).d (X (walk g n x y i))^2) ls]
 apply lagOuter lv lr
 intro x
 refine (variance_via lx ((ly.app (legal_auto n)).app (legal_auto x))).trans ?_
 apply add_le_add le_rfl
 apply mul_le_mul_of_nonneg_left _ (by norm_num)
 try unfold cost
 try unfold e
 have lw:=((walkLegal g).app (legal_auto n)).app (legal_auto x)
 have le:Legal (λy i=>e (X i) (X (walk g n x y i))) :=
  legal_fun λ _ _ hy=>plot_fun λQ u _ hi =>
   (((legal_e Q).app (legal_auto V Q)).app (lx.map hi)).app
    (lx.map ((permAt.map (lw.map (hy.reindex u))).app hi))
 have lc:Legal (λi=>e (Y n x i) (X i)) :=
  legal_fun λQ _ hi=>(((legal_e Q).app (legal_auto V Q)).app
   (((ly.map (legal_auto n Q)).app (legal_auto x Q)).app hi)).app (lx.map hi)
 have lb:Legal (λi=>ravg (λy=>e (X i) (X (walk g n x y i)))) :=
  legal_fun λQ _ hi=>(((((legal_ravg Q).app (legal_auto (Toss n) Q)).app
   (plot_proof λ _ => ‹Testable (Toss n)›)).app (plot_proof _)).app (plot_proof _)).app
   (plot_fun λR w _ hy=>(le.map hy).app (hi.reindex w))
 rw [ravg_swap (λy i=>(X i).d (X (walk g n x y i))^2) le]
 apply lagInner lc lb
 intro i
 rw [e_comm]
 exact H.unfold_trail m _ (by rw [← H.start x];exact H.unit _ _ _) _ _
end Trail
end Current
end XTR
end RankCircuits
end NumberTheory
end OAI
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open OAI.NumberTheory.RankCircuits.Growth
namespace OAI.NumberTheory.RankCircuits.XTR.Current
open NSA Growth Tally
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} {V:C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM
lemma base_cast:(base:(fixed ℝ))=Slack 700000000:=rfl
lemma root_cmp :
  ((Grow ((base:(fixed ℝ))) root.v 1))/\((Grow root.v ((base:(fixed ℝ))) 1)) :=
 SlackS_cmp _
def cols:(fixed ℕ):=base^100
lemma cols_cast:(cols:(fixed ℝ))=(base:(fixed ℝ))^100:=by
 unfold cols;rw [hnatCast_pow]
abbrev Col:=HFin cols
lemma baseBig:Much 2 1 (base:Hy ℝ):=(Q_Slack_gap _).toWeaker
lemma colsBig:Much 2 1 (cols:Hy ℝ):=by
 have b:=(baseBig.lt_of_mod (Grow.refl 1) (trop_hnatCast _)).le
 exact baseBig.trans_grow (Grow.of_nonneg_le (trop_hnatCast _) (by
  rw [cols_cast];exact le_self_pow₀ b (by decide)))
lemma colsL:(2:Hy ℝ)^50<=cols :=
 (colsBig.lt_of_mod ((Grow.twoBound _).powOne _) (trop_hnatCast _)).le
lemma colsOne:(1:Hy ℝ)<=cols :=
 (colsBig.lt_of_mod (Grow.refl 1) (trop_hnatCast _)).le
lemma colsMod:root.Mod cols:=by rw [cols_cast];exact root_cmp.2.powOne _
instance:Nonempty Col:=by
 have a:(0:Hy ℝ)<cols:=zero_lt_one.trans_le colsOne
 unfold Col;(revert a;refine (ask (ad start cols) _).use ?_;rintro ⟨_,cap0⟩ a);exact ⟨⟨0,by exact_mod_cast a⟩⟩
instance:root.Small Col:=Scale.small_hFin colsMod
lemma Col_card:(hcard Col:(fixed ℝ))=cols:=by
 unfold Col;rw [hcard_hFin]
def height:(fixed ℕ):=cols^5
lemma height_cast:(height:(fixed ℝ))=(cols:(fixed ℝ))^5:=by
 unfold height;rw [hnatCast_pow]
abbrev Depth:=HFin height
lemma heightMod:root.Mod height:=by rw [height_cast];exact (show Grow root.v (cols:Hy ℝ) 1 from colsMod).powOne _
lemma colHeight:(cols:Hy ℝ)<=height:=by
 rw [height_cast]
 exact le_self_pow₀ colsOne (by decide)
lemma heightOne:(1:Hy ℝ)<=height:=colsOne.trans colHeight
instance:Nonempty Depth:=by
 have a:(0:Hy ℝ)<height:=zero_lt_one.trans_le heightOne
 unfold Depth;(revert a;refine (ask (ad start height) _).use ?_;rintro ⟨_,cap0⟩ a);exact ⟨⟨0,by exact_mod_cast a⟩⟩
instance:root.Small Depth:=Scale.small_hFin heightMod
lemma Depth_card:(hcard Depth:(fixed ℝ))=height:=by
 unfold Depth;rw [hcard_hFin]
def chunks:(fixed ℕ):=2^60*cols^10
lemma chunks_cast:(chunks:(fixed ℝ))=2^60*(cols:(fixed ℝ))^10:=by
 unfold chunks;rw [hnatCast_mul,hnatCast_pow,hnatCast_pow,hnatCast_ofNat]
abbrev Piece:=HFin chunks
lemma chunksOne:(1:Hy ℝ)<=chunks:=by
 rw [chunks_cast]
 exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ colsOne)
lemma chunksMod:root.Mod chunks:=by
 rw [chunks_cast]
 exact ((Grow.twoBound _).powOne _).mulOne ((show Grow root.v (cols:Hy ℝ) 1 from colsMod).powOne _)
instance:Nonempty Piece:=by
 have a:(0:Hy ℝ)<chunks:=zero_lt_one.trans_le chunksOne
 unfold Piece;(revert a;refine (ask (ad start chunks) _).use ?_;rintro ⟨_,cap0⟩ a);exact ⟨⟨0,by exact_mod_cast a⟩⟩
instance:root.Small Piece:=Scale.small_hFin chunksMod
lemma Piece_card:(hcard Piece:(fixed ℝ))=chunks:=by
 unfold Piece;rw [hcard_hFin]
def steps:(fixed ℕ):=cols^11
lemma steps_cast:(steps:(fixed ℝ))=(cols:(fixed ℝ))^11:=by
 unfold steps;rw [hnatCast_pow]
abbrev Iter:=HFin steps
lemma stepsOne:(1:Hy ℝ) <= steps:=by rw [steps_cast];exact one_le_pow₀ colsOne
lemma stepsMod:root.Mod steps:=by
 rw [steps_cast]
 exact (show Grow root.v (cols:Hy ℝ) 1 from colsMod).powOne _
lemma stepsCap:steps <= iterCap:=by
 apply (hnatCast_le (α:=ℝ)).mp
 exact ((Slack_gap (by decide:680000000<700000000)).lt_of_mod
   (stepsMod.expand root_cmp.1) (Slack_positive _).le).le
instance:Nonempty Iter:=by
 have a:(0:Hy ℝ)<steps:=zero_lt_one.trans_le stepsOne
 unfold Iter;(revert a;refine (ask (ad start steps) _).use ?_;rintro ⟨_,cap0⟩ a);exact ⟨⟨0,by exact_mod_cast a⟩⟩
instance:root.Small Iter:=Scale.small_hFin stepsMod
abbrev Row:=(ProdObj Piece Depth)
abbrev Vertex:=Tape Col Row
abbrev SumSeed (I J:NSA.Obj.{0}):=(ProdObj Bit (((ProdObj I J))))
abbrev Gen:=SumSeed (HPerm Col) (SumSeed Col ((ProdObj Piece (Packet Depth))))
instance:Nonempty (HPerm Col):=⟨1⟩
lemma vertex_size:hcard Vertex=2^(cols*(chunks*height)):=by
 unfold Vertex Tape Packet Col Row Piece Depth Bit
 (refine (ask (ad (ad (ad start chunks) height) cols) _).use ?_;rintro ⟨⟨⟨_,cap0⟩,cap1⟩,cap2⟩)
 simp [ <- pow_mul]
lemma gen_size:hcard Gen<=2^(3*height):=by
 have b:chunks<=2^height:=by
  apply (hnatCast_le (α:=ℝ)).mp
  have h:Much 2 1 (height:Hy ℝ) :=
   colsBig.trans_grow (Grow.of_nonneg_le (trop_hnatCast _) colHeight)
  apply le_of_lt
  apply (two_fast height h).lt_of_mod _ (trop_hnatCast _)
  rw [chunks_cast]
  exact ((Grow.twoBound _).powOne _).mulOne
   (((Grow.of_nonneg_le (trop_hnatCast _) colHeight).trans (Grow.selfBound _)).powOne _)
 have p:1+cols^2+1+cols+height+height<=3*height:=by
  apply (hnatCast_le (α:=ℝ)).mp
  simp only [hnatCast_add,hnatCast_mul,hnatCast_pow,hnatCast_ofNat,hnatCast_one]
  rw [height_cast]
  have x:(2:Hy ℝ)<=cols:=(colsBig.lt_of_mod (Grow.twoBound _) (trop_hnatCast _)).le
  have y:=pow_le_pow_right₀ colsOne (by decide:3<=5)
  nlinarith only [x,y,mul_le_mul_of_nonneg_right x (sq_nonneg (cols:Hy ℝ)),
   mul_nonneg (sub_nonneg.mpr x) (add_nonneg (trop_hnatCast cols) zero_le_one)]
 unfold Gen SumSeed Col Piece Packet Depth Bit
 generalize cols=k at *
 (revert b p;refine (ask (ad (ad (ad start chunks) height) k) _).use ?_;rintro ⟨⟨⟨_,cap0⟩,cap1⟩,k⟩ b p)
 norm_num at *
 apply le_trans _ (Nat.pow_le_pow_right (by decide) p)
 simp [pow_add,mul_assoc]
 gcongr
 · simpa using pen (Fin k)
 · exact Nat.lt_two_pow_self.le
lemma route_size:hcard (Route steps Gen)<=2^((3*height+1)*steps):=by
 have b:=gen_size
 have f:HFinite Gen:=inferInstance
 unfold Route Toss Draw Bit
 generalize Gen=A at *
 (revert b f;refine (ask (ad (ad (ad start height) steps) A) _).use ?_;rintro ⟨⟨⟨_,cap2⟩,cap5⟩,A⟩ b f)
 dsimp +instances only [ask,im,Sigma.casesOn] at *
 rw [Nat.card_prod,Nat.card_fun,Nat.card_fun]
 norm_num at *
 rw [pow_mul _ (_+1),pow_succ,←mul_pow]
 gcongr
lemma room (c:Clock G) (large:(Grow ((c.q:(fixed ℝ))) ledgerD.v 1)) :
   Room c Vertex (Route steps Gen):=by
 refine ⟨_,_,?_,?_,?_,vertex_size,route_size⟩
 · apply (hnatCast_le (α:=ℝ)).mp
   simp only [hnatCast_add,hnatCast_mul,hnatCast_pow,hnatCast_ofNat,hnatCast_one]
   exact colsL.trans (le_mul_of_one_le_right (trop_hnatCast _)
    (one_le_mul_of_one_le_of_one_le chunksOne heightOne))
 · apply (hnatCast_le (α:=ℝ)).mp
   rw [hnatCast_mul,hnatCast_mul]
   have h:Much root.v 1 ledgerD.v:=by
    have d:=(Slack_gap (by decide:0<700000000)).shrink root_cmp.1
    rw [Slack_zero] at d
    exact λz=>d ((QS_cmp 510000000).2.change z)
   have g:Much root.v 1 (c.q:Hy ℝ):=λe=>h (large.expand e)
   exact (g.lt_of_mod (colsMod.mul (chunksMod.mul heightMod)) (trop_hnatCast _)).le
 · rw [← hnatCast_le (α:=ℝ)];simp only [hnatCast_add,hnatCast_mul,hnatCast_pow,hnatCast_ofNat,hnatCast_one]
   rw [← mul_assoc (cols:(fixed ℝ)),show (cols:(fixed ℝ))*chunks=2^60*steps from by
    rw [chunks_cast,steps_cast];ring,mul_right_comm ((2:(fixed ℝ))^60), <- mul_assoc]
   apply mul_le_mul_of_nonneg_right _ (by (exact trop_hnatCast steps));linarith only [heightOne]
end Current
end XTR
end RankCircuits
end NumberTheory
end OAI
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.Growth
namespace OAI.NumberTheory.RankCircuits.XTR.Current
open NSA Growth Tally
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} {V:C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM
variable {n:(fixed ℕ)} {I J:NSA.Obj.{0}} [Nonempty I] [Nonempty J]
variable [Testable I] [Testable J] [Testable (Draw n J)] [Testable (Toss n)]
lemma edge_nonneg (g:Net I J) {Y:I->V.Flag} (ly:Legal Y) :
  0<=edge g Y:=by
 have l:Legal (λj=>cost Y (g j)) :=
  legal_fun λQ _ hj=>((((((legal_cost Q).app (legal_auto V Q)).app (legal_auto I Q)).app
   (plot_proof λ _ => ‹Testable I›)).app (plot_proof _)).app (ly Q)).app
   ((legal_ieval_const g Q).app hj)
 unfold edge
 refine Sums.pointwise _ _ false (Display.probability _ _ _ rfl)
  (Sums.self _ _ l) True.intro ?_
 intro j
 exact cost_nonneg ly _
lemma power_law (c:Clock G) (fail:¬ Port c V)
   (dim:V.dim=1) (go:Gossip V)
   (r:Room c I (Route n J)) (p:(1:(fixed ℝ))<=n)
   (m:G.Mod n) (hn:n <= iterCap)
   (g:Net I J) :
   ∃ X:I->V.Flag,Legal X/\(∀ i,(X i).Within 0 1) ∧
     (¬ (AlmostLE c.d (variance X) 0)) ∧
     G.res n*edge g X<=100*variance X:=by
 let q:=power (n:=n) g
 obtain ⟨X,lx,wx,v⟩:=r.witness fail q
 have nn:=edge_nonneg q lx
 let N:=G.res n
 let W:=variance X
 have w:¬AlmostLE c.d W 0:=λt =>
   v (t.trans (AlmostLE.of_le (mul_nonneg (by norm_num) nn)))
 have wp:0<W:=lt_of_not_ge (λh=>w (AlmostLE.of_le h))
 have np:0<N:=zero_lt_one.trans_le (by
   simpa using (Scale.res_le_iff G.mod_one m).mpr (.of_le p))
 let ε:=W/(10000*N)
 have eq:10000*N*ε=W:=by unfold ε;field_simp
 have ep:0<ε:=by unfold ε;positivity
 obtain ⟨Y,h⟩:=Trail.install dim go hn g lx wx ep
 have ly:Legal Y:=h.ly
 by_contra! bad
 have price t x:variance (Y t x)<=N*edge g (Y t x)/100+W/1000:=by
   by_cases a:(AlmostLE c.d (variance (Y t x)) 0)
   · have b:=mul_nonneg np.le (edge_nonneg g (Y:=Y t x) ((ly.app (legal_auto t)).app (legal_auto x)))
     have hm:Grow c.d 1000 1 :=
       (Grow.of_nonneg_le (by norm_num) (show (1000:G.R)<=2^10 by norm_num)).trans
         ((Grow.twoBound _).powOne _)
     have ha:=a.mul_left_nonneg (by norm_num:(0:G.R)<=1000) hm
     rw [mul_zero] at ha
     have k:1000*variance (Y t x)<=W:=le_of_not_gt
       (λe=>w ((AlmostLE.of_le e.le).trans ha))
     linarith only [b,k]
   specialize bad (Y t x) ((ly.app (legal_auto t)).app (legal_auto x)) (h.unit t x) a
   unfold N;linarith only [bad,wp]
 let T t:=ravg λx=>variance (Y t x)
 have lt:Legal T:=by exact λI_1=>plot_fun λJ_1 r x a=>Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_ravg J_1) (legal_auto (Draw n J) J_1)) (plot_proof λi => ‹Testable (Draw n J)›)) (plot_proof λi=>instHFiniteArr)) (plot_proof λi=>instNonemptyElArr)) (plot_fun λJ_2 r x_1 a=>Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_variance J_2) (legal_auto V J_2)) (legal_auto I J_2)) (plot_proof λi => ‹Testable I›)) (plot_proof λi => ‹Nonempty (NSA.Obj.El I)›)) (Plot.app (Plot.app (ly J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (plot_id J_2)))) ‹Plot x_1›))
 let c' t:=(min t n:(fixed ℕ))
 have b t:0<=(c' t:(fixed ℝ))/\(c' t:(fixed ℝ))<=n :=
   ⟨trop_hnatCast _,hnatCast_le.mpr (min_le_right ..)⟩
 have mc t:G.Mod (c' t):=by (exact Grow.boundedBy m (trop_hnatCast (c' t)) ((b t).2))
 have lc:Legal (λt=>G.res (c' t)):=Scale.legal_res_of_mod
   (legal_fun λQ _ ht=>Lift.plot_map (λt:ℕ=>(t:ℝ))
      (Lift.plot_map₂ (λa b:ℕ=>min a b) ht (legal_auto n Q))) mc
 let u t:=N+20*G.res (c' t)
 have lu:Legal u:=by exact λI=>plot_fun λJ r x a=>Plot.app (Plot.app (Scale.legal_add J) (legal_auto N J)) (Plot.app (Plot.app (Scale.legal_mul J) (legal_auto 20 J)) (Plot.app (lc J) ‹Plot x›))
 have e:=propagate m (f:=λt (_:I)=>u t*T t) (a:=N*W) (r:=W)
   ?_ ?_ n le_rfl (Classical.ofNonempty)
   (legal_fun λ _ _ ht=>plot_fun λQ u _ _ =>
     (Scale.legal_mul.map (lu.map (ht.reindex u))).app (lt.map (ht.reindex u)))
 · have a:u n=21*N:=by unfold u c' N;rw [min_self];ring
   rw [a,mul_comm 21,mul_assoc] at e
   have z:21*T n<=W+W:=by
     rw [← mul_le_mul_iff_of_pos_left np,mul_add]
     exact e
   have j:=h.lag m
   unfold q N W T at *
   have vv:50*edge (power (n:=n) g) X<variance X :=
     lt_of_not_ge (λe=>v (AlmostLE.of_le e))
   linarith only [eq,z,j,vv,wp]
 · intro
   have:c' 0=0:=by unfold c';(refine (ask (ad start n) _).use ?_;rintro ⟨_,n⟩);simp
   simp [u,T,W,h.start,this]
 · intro t l i z hz
   refine le_trans ?_ (add_le_add_left (hz i) _)
   have ub:N<=u (t+1)/\u (t+1)<=21*N:=by
     have l:0<=G.res (c' (t+1)):=by
       simpa using (Scale.res_le_iff G.mod_zero (mc _)).mpr (AlmostLE.of_le (b (t+1)).1)
     have b':=(Scale.res_le_iff (mc _) m).mpr (AlmostLE.of_le (b (t+1)).2)
     unfold u N
     constructor <;> linarith only [l,b']
   have eq':u t=u (t+1) - 20:=by
     have cc:c' (t+1)=c' t+1:=by unfold c';(revert l;refine (ask (ad (ad start t) n) _).use ?_;rintro ⟨⟨_,t⟩,n⟩ l);exact (show ∀ t n:ℕ,t<n->min (t+1) n=min t n+1 by omega) t n l
     unfold u
     rw [cc,hnatCast_add,hnatCast_one,Scale.res_add (mc t) G.mod_one,Scale.res_one]
     ring
   unfold T
   refine (mul_le_mul_of_nonneg_left (h.fall t l) (np.le.trans ub.1)).trans ?_
   rw [eq']
   have lv u:Legal (λx=>variance (Y u x)) :=
     legal_fun λQ _ hx=>(((((legal_variance Q).app (legal_auto V Q)).app (legal_auto I Q)).app
       (plot_proof λ _ => ‹Testable I›)).app (plot_proof _)).app
       ((ly.map (legal_auto u Q)).app hx)
   have lc:Legal (λx j=>cost (Y t x) (g j)) :=
     legal_fun λ _ _ hx=>plot_fun λQ u _ hj =>
       ((((((legal_cost Q).app (legal_auto V Q)).app (legal_auto I Q)).app
         (plot_proof λ _ => ‹Testable I›)).app (plot_proof _)).app
         ((ly.map (legal_auto t Q)).app (hx.reindex u))).app ((legal_ieval_const g Q).app hj)
   have le:Legal (λx=>edge g (Y t x)) :=
     legal_fun λQ _ hx=>(((((legal_ravg Q).app (legal_auto J Q)).app
       (plot_proof λ _ => ‹Testable J›)).app (plot_proof _)).app (plot_proof _)).app (lc.map hx)
   have ls:Legal (λx=>variance (Y t x) - edge g (Y t x)/2):=by
     simp only [div_eq_mul_inv]
     exact legal_fun λQ _ hx=>(Scale.legal_sub.map ((lv t).map hx)).app
       ((Scale.legal_mul.map (le.map hx)).app (legal_auto (2:G.R)⁻¹ Q))
   refine Sums.pointwise _ _ false (Sums.mul_left _ _ (Sums.add _ (Sums.self _ _ ls) (Display.probability _ _ _ rfl))) (Sums.add _ (Sums.mul_left _ _ (Sums.self _ _ (lv t))) (Display.probability _ _ _ rfl)) True.intro ?_;intro x
   have g0:=edge_nonneg g (Y:=Y t x) ((ly.app (legal_auto t)).app (legal_auto x))
   linarith only [mul_le_mul_of_nonneg_right ub.1 g0,
     mul_le_mul_of_nonneg_right ub.2 ep.le,price t x,eq,wp,mul_nonneg np.le g0]
end Current
end XTR
end RankCircuits
end NumberTheory
end OAI
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open OAI.NumberTheory.RankCircuits.NSA
namespace OAI.NumberTheory.RankCircuits.XTR.Current
open NSA Growth Tally
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} {V:C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM
namespace Core
variable {U R:Type}
def flip (a:R->U->Bool):Equiv.Perm (R->U->Bool) :=
 Function.Involutive.toPerm (λx r i=>xor (x r i) (a r i)) (by intro x;funext;simp)
@[simp] theorem flip_app (a x:R->U->Bool) (r:R) (i:U) :
 flip a x r i=xor (x r i) (a r i):=rfl
end Core
open scoped Classical
variable {U R:NSA.Obj.{0}}
def flip (a:Tape U R):HPerm (Tape U R):=(by refine (im (ad (ad (ad start U) R) a) _).pick ?_;exact (λρ=>Core.flip ρ.2))
def single (i:U) (b:Packet R):HPerm (Tape U R) :=
 (by refine (im (ad (ad (ad (ad start U) R) i) b) _).pick ?_;exact (λρ=>Core.flip λr j=>if j=ρ.1.2 then ρ.2 r else false))
@[simp] theorem single_single (i:U) (b:Packet R) (x:Tape U R) :
 single i b (single i b x)=x:=by (refine (ask (ad (ad (ad (ad (ad start R) U) i) b) x) _).use ?_;rintro ⟨⟨⟨⟨⟨_,R⟩,U⟩,i⟩,b⟩,x⟩);funext;simp
def column (i:U) (x:Tape U R):Packet R:=(by refine (im (ad (ad (ad (ad start R) U) x) i) _).pick ?_;exact (λρ r=>ρ.1.2 r ρ.2))
def ren (p:HPerm U):HPerm (Tape U R):=align (sew p)
lemma legal_ren {U R:NSA.Obj.{0}}:Legal (λq:HPerm U=>ren (R:=R) q) :=
 legal_fun λQ _ hq=>Transfer.Prog.plot_read _ _ _
  (Transfer.Prog.plot_push _ _ (legal_auto _ Q) (Transfer.Prog.plot_read _ _ _
   (Transfer.Prog.plot_push _ _ (legal_auto _ Q) hq)))
lemma ren_mul (p q:HPerm U) :
  ren (p*q)=ren (R:=R) p*ren q:=by
 apply HEquiv.ext;intro x
 unfold ren;(refine (ask (ad (ad (ad (ad (ad start R) U) q) p) x) _).use ?_;rintro ⟨⟨⟨⟨⟨_,R⟩,U⟩,q⟩,p⟩,x⟩);rfl
lemma single_rename (p:HPerm U) (i:U) (b:Packet R) :
  single (p i) b=ren p*single i b*(ren p)⁻¹:=by
 rw [← mul_inv_eq_iff_eq_mul]
 apply HEquiv.ext;intro x
 unfold ren;(refine (ask (ad (ad (ad (ad (ad (ad start R) U) p) i) b) x) _).use ?_;rintro ⟨⟨⟨⟨⟨⟨_,R⟩,U⟩,p⟩,i⟩,b⟩,x⟩);funext;simp [Equiv.arrowCongr_apply,Equiv.symm_apply_eq]
def mask (S:HFinset U) (a:Tape U R):Tape U R :=
 (by refine (im (ad (ad (ad (ad start R) U) S) a) _).pick ?_;exact (λρ r i=>if i∈ρ.1.2 then ρ.2 r i else false))
def flipIn (S:HFinset U) (a:Tape U R):HPerm (Tape U R) :=
 (by refine (im (ad (ad (ad (ad start U) R) S) a) _).pick ?_;exact (λρ=>Core.flip λr i=>if i∈ρ.1.2 then ρ.2 r i else false))
lemma flipIn_apply (S:HFinset U) (a x:Tape U R) :
 flipIn S a x=flip (mask S a) x:=by (refine (ask (ad (ad (ad (ad (ad start R) U) S) a) x) _).use ?_;rintro ⟨⟨⟨⟨⟨_,R⟩,U⟩,S⟩,a⟩,x⟩);rfl
def flipPart (s:IPred U) (a:Tape U R):HPerm (Tape U R) :=
 (by refine (im (ad (ad (ad (ad start U) R) s) a) _).pick ?_;exact (λρ=>Core.flip λr i=>if ρ.1.2 i then ρ.2 r i else false))
lemma singleLeg:Legal (λ(i:U) (b:Packet R)=>single i b):=by
 refine legal_fun λ _ _ hi=>plot_fun λQ u _ hb => ?_
 let A:=(_:(_:Unit)×Type)×Type
 let B:=(ρ:A)×(ρ.1.2)
 let C:=(ρ:B)×(ρ.1.2->Bool)
 exact Transfer.Prog.plot_read C (λρ=>Equiv.Perm (ρ.1.1.2->ρ.1.1.1.2->Bool))
  (λρ=>Core.flip λr j=>if j=ρ.1.2 then ρ.2 r else false)
  (Transfer.Prog.plot_push B (λρ=>ρ.1.2->Bool)
   (Transfer.Prog.plot_push A (λρ=>ρ.1.2)
   (legal_auto _ Q) (hi.reindex u)) hb)
lemma columnLeg (a:Tape U R):Legal (λi=>column i a):=by
 refine legal_fun λQ _ hi => ?_
 let A:=(ρ:(_:(_:Unit)×Type)×Type)×(ρ.1.2->ρ.2->Bool)
 let B:=(ρ:A)×(ρ.1.2)
 exact Transfer.Prog.plot_read B (λρ=>ρ.1.1.1.2->Bool)
  (λρ r=>ρ.1.2 r ρ.2)
  (Transfer.Prog.plot_push A (λρ=>ρ.1.2)
   (legal_auto _ Q) hi)
lemma flipPartLeg (a:Tape U R):Legal (λs=>flipPart s a):=by
 refine legal_fun λQ _ hs => ?_
 let A:=(_:(_:Unit)×Type)×Type
 let B:=(ρ:A)×(ρ.1.2->Prop)
 let C:=(ρ:B)×(ρ.1.2->ρ.1.1.2->Bool)
 exact Transfer.Prog.plot_read C (λρ=>Equiv.Perm (ρ.1.1.2->ρ.1.1.1.2->Bool))
  (λρ=>Core.flip λr i=>if ρ.1.2 i then ρ.2 r i else false)
  (Transfer.Prog.plot_push B (λρ=>ρ.1.2->ρ.1.1.2->Bool)
   (Transfer.Prog.plot_push A (λρ=>ρ.1.2->Prop)
   (legal_auto _ Q) hs) (legal_auto a Q))
lemma flipInLeg (S:HFinset U):Legal (λa:Tape U R=>flipIn S a):=by
 refine legal_fun λQ _ ha => ?_
 let A:=(ρ:(_:(_:Unit)×Type)×Type)×Finset ρ.1.2
 let B:=(ρ:A)×(ρ.1.2->ρ.1.1.2->Bool)
 exact Transfer.Prog.plot_read B (λρ=>Equiv.Perm (ρ.1.1.2->ρ.1.1.1.2->Bool))
  (λρ=>Core.flip λr i=>if i∈ρ.1.2 then ρ.2 r i else false)
  (Transfer.Prog.plot_push A (λρ=>ρ.1.2->ρ.1.1.2->Bool)
   (legal_auto _ Q) ha)
lemma columnSingle (a:Tape U R):Legal (λi=>single i (column i a)) :=
 legal_fun λ _ _ hi=>(singleLeg.map hi).app ((columnLeg a).map hi)
lemma permCostLeg {A B:NSA.Obj.{0}} [Nonempty A] [Testable A]
  {Y:A->V.Flag} (h:Legal Y) {f:B->HPerm A} (k:Legal f) :
  Legal (λb=>cost Y (f b)) :=
 legal_fun λQ _ hb=>((((((legal_cost Q).app (legal_auto V Q)).app (legal_auto A Q)).app
  (plot_proof λ _ => ‹Testable A›)).app (plot_proof _)).app (h Q)).app (k.map hb)
lemma curAvgLeg {A B:NSA.Obj.{0}} [Nonempty A] [Testable A] [HFinite A]
  {f:B->A->G.R} (k:Legal f):Legal (λb=>ravg (f b)) :=
 legal_fun λQ _ hb=>(((((legal_ravg Q).app (legal_auto A Q)).app
  (plot_proof λ _ => ‹Testable A›)).app (plot_proof _)).app (plot_proof _)).app (k.map hb)
variable [Testable (Tape U R)] {X:Tape U R->V.Flag} (lx:Legal X)
include lx
lemma cost_single (p:HPerm U) (i:U) (b:Packet R) :
  cost X (single (p i) b)<=6*cost X (ren p)+4*cost X (single i b):=by
 rw [single_rename]
 apply (cost_comp lx _ _).trans
 rw [cost_inv lx]
 linarith only [cost_comp lx (ren p) (single i b)]
open NSA.IPred
lemma cost_flip [G.Small U] (a:Tape U R) :
   cost X (flip a)<=Scale.sum (λi=>cost X (single i (column i a))):=by
 rw [show flip a=flipPart fullP a from by (refine (ask (ad (ad (ad start R) U) a) _).use ?_;rintro ⟨⟨⟨_,R⟩,U⟩,a⟩);simp]
 refine cost_sections lx (λs=>flipPart s a) (λj=>single j (column j a)) ?_ (λ _ _=>single_single ..) ?_ (flipPartLeg a) (columnSingle a)
 · apply HEquiv.ext;intro x;(refine (ask (ad (ad (ad (ad start R) U) a) x) _).use ?_;rintro ⟨⟨⟨⟨_,R⟩,U⟩,a⟩,x⟩);funext;simp
 · intro s j k x
   (revert k;refine (ask (ad (ad (ad (ad (ad (ad start U) s) j) R) a) x) _).use ?_;rintro ⟨⟨⟨⟨⟨⟨_,U⟩,s⟩,j⟩,R⟩,a⟩,x⟩ k)
   change ¬ s j at k
   constructor <;> funext r i <;> by_cases e:i=j <;> simp [e,k]
lemma cost_mask [G.Small U] (S:HFinset U) (a:Tape U R)
   {b:G.R} (h:∀ i,i∈S -> ∀ p,cost X (single i p)<=b) :
   cost X (flipIn S a)<=G.res (HFinset.card S)*b:=by
 rw [show flipIn S a=flip (mask S a) from HEquiv.ext (flipIn_apply S a)]
 apply (cost_flip lx _).trans
 have l:Legal (λi=>i∈S) :=
   IsPredicate.legal ⟨HFinset.pred S,λ _=>HFinset.mem_pred.symm⟩
 have la:=permCostLeg lx (columnSingle (mask S a))
 rw [← Scale.sumOn_const, <- Scale.sum_mask l (λ _=>Iff.rfl) (legalK b)]
 refine Scale.sum_mono la (legal_fun λQ _ hi =>
   plot_ite (l.map hi) (legal_auto b Q) (legal_auto 0 Q)) ?_
 intro i
 split
 · next m=>exact h i m _
 · next m =>
    rw [show single i (column i (mask S a))=1 from ?_,cost_one]
    apply HEquiv.ext;intro x;(revert m;refine (ask (ad (ad (ad (ad (ad (ad start R) U) S) a) i) x) _).use ?_;rintro ⟨⟨⟨⟨⟨⟨_,R⟩,U⟩,S⟩,a⟩,i⟩,x⟩ m);funext;simp [m]
lemma cost_all (S:HFinset U)
  (h:∀ i,i∈S) :
  variance X=ravg (λa=>cost X (flipIn S a)):=by
 have lf:Legal (λa x=>e (X x) (X (flipIn S a x))) :=
  legal_fun λ _ _ ha=>plot_fun λQ u _ hx =>
   (((legal_e Q).app (legal_auto V Q)).app (lx.map hx)).app
    (lx.map ((permAt.map ((flipInLeg S).map (ha.reindex u))).app hx))
 have lr:Legal (λx a=>e (X x) (X (flipIn S a x))) :=
  legal_fun λ _ _ hx=>plot_fun λQ u _ ha=>(lf.map ha).app (hx.reindex u)
 have lb:Legal (λx a=>e (X x) (X a)) :=
  legal_fun λ _ _ hx=>plot_fun λQ u _ ha =>
   (((legal_e Q).app (legal_auto V Q)).app (lx.map (hx.reindex u))).app (lx.map ha)
 unfold cost variance
 rw [ravg_swap (λa x=>e (X x) (X (flipIn S a x))) lf]
 refine Sums.pointwise _ _ false (Sums.self _ _ (curAvgLeg lb)) (Sums.self _ _ (curAvgLeg lr)) True.intro ?_;intro x
 rw [← ravg_equiv (flip x) (λi=>(X x).d (X i)^2) (lb.app (legal_auto x))]
 refine Sums.pointwise _ _ false (Sums.self _ _ (legal_fun λQ _ ha=>(lb.map (legal_auto x Q)).app ((permAt.map (legal_auto (flip x) Q)).app ha))) (Sums.self _ _ (lr.app (legal_auto x))) True.intro ?_;intro a
 rw [show flipIn S a x=flip x a from by (revert h;refine (ask (ad (ad (ad (ad (ad start R) U) S) a) x) _).use ?_;rintro ⟨⟨⟨⟨⟨_,R⟩,U⟩,S⟩,a⟩,x⟩ h);funext;simp [h,Bool.xor_comm]]
 rfl
end Current
namespace Current
open NSA Growth Tally
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} {V:C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM
open scoped Classical
open NSA.ShelfModel
lemma walkProdV {Γ:Type _} {D:Context Γ} {A B:NSA.Obj.{0}} {a b:Γ->Type}
  (h:Val D A a) (k:Val D B b):Val D (ProdObj A B) (λt=>a t×b t) :=
 ⟨λs=>rep_prod (h.get s) (k.get s)⟩
abbrev vFrame (i:Col) :=
 let A:=extend start cols constV
 let B:=extend A chunks constV
 let C:=extend B height constV
 extend C i (walkFinV (prev (prev here)))
def grain (i:Col) (j:Piece) (p:Packet Depth):HPerm Vertex :=
 let A:=extend (vFrame i) j (walkFinV (prev (prev here)))
 let B:=extend A p (walkArrV (walkFinV (prev (prev here))) constV)
 (Image.mk (C:=B) (I:=HPerm Vertex) _
  (walkPermV (walkArrV
   (walkProdV (walkFinV (prev (prev (prev (prev here))))) (walkFinV (prev (prev (prev here)))))
   (walkArrV (walkFinV (prev (prev (prev (prev (prev here)))))) constV)))).pick
  (λρ=>Core.flip λr k=>if k=ρ.1.1.2/\(r.1)=ρ.1.2 then ρ.2 (r.2) else false)
def isolate (i:Col) (s:IPred Piece) (p:Packet Row):HPerm Vertex :=
 let A:=extend (vFrame i) s (walkArrV (walkFinV (prev (prev here))) constV)
 let B:=extend A p (walkArrV (walkProdV (walkFinV (prev (prev (prev here)))) (walkFinV (prev (prev here)))) constV)
 (Image.mk (C:=B) (I:=HPerm Vertex) _
  (walkPermV (walkArrV
   (walkProdV (walkFinV (prev (prev (prev (prev here))))) (walkFinV (prev (prev (prev here)))))
   (walkArrV (walkFinV (prev (prev (prev (prev (prev here)))))) constV)))).pick
  (λρ=>Core.flip λr k=>if k=ρ.1.1.2/\ρ.1.2 (r.1) then ρ.2 r else false)
def strip (j:Piece) (p:Packet Row):Packet Depth:=(by refine (im (ad (ad (ad (ad start height) chunks) p) j) _).pick ?_;exact (λρ d=>ρ.1.2 (ρ.2,d)))
lemma grainLeg (i:Col):Legal (grain i):=by
 refine legal_fun λ _ _ hj=>plot_fun λQ u _ hp => ?_
 let A:=(ρ:(_:(_:(_:Unit)×ℕ)×ℕ)×ℕ)×Fin ρ.1.1.2
 let B:=(ρ:A)×(Fin ρ.1.1.2)
 let C:=(ρ:B)×(Fin ρ.1.1.2->Bool)
 exact Transfer.Prog.plot_read C (λρ=>Equiv.Perm ((Fin ρ.1.1.1.1.2×Fin ρ.1.1.1.2)->Fin ρ.1.1.1.1.1.2->Bool))
  (λρ=>Core.flip λr k=>if k=ρ.1.1.2/\(r.1)=ρ.1.2 then ρ.2 (r.2) else false)
  (Transfer.Prog.plot_push B (λρ=>Fin ρ.1.1.2->Bool)
   (Transfer.Prog.plot_push A (λρ=>Fin ρ.1.1.2)
   (legal_auto _ Q) (hj.reindex u)) hp)
lemma isolateLeg (i:Col) (p:Packet Row):Legal (λs=>isolate i s p):=by
 refine legal_fun λQ _ hs => ?_
 let A:=(ρ:(_:(_:(_:Unit)×ℕ)×ℕ)×ℕ)×Fin ρ.1.1.2
 let B:=(ρ:A)×(Fin ρ.1.1.2->Prop)
 let C:=(ρ:B)×((Fin ρ.1.1.1.2×Fin ρ.1.1.2)->Bool)
 exact Transfer.Prog.plot_read C (λρ=>Equiv.Perm ((Fin ρ.1.1.1.1.2×Fin ρ.1.1.1.2)->Fin ρ.1.1.1.1.1.2->Bool))
  (λρ=>Core.flip λr k=>if k=ρ.1.1.2/\ρ.1.2 (r.1) then ρ.2 r else false)
  (Transfer.Prog.plot_push B (λρ=>(Fin ρ.1.1.1.2×Fin ρ.1.1.2)->Bool)
   (Transfer.Prog.plot_push A (λρ=>Fin ρ.1.1.2->Prop)
   (legal_auto _ Q) hs) (legal_auto p Q))
lemma stripLeg (p:Packet Row):Legal (λj=>strip j p):=by
 refine legal_fun λQ _ hj => ?_
 dsimp only [strip,im,ad,Image.pick,extend]
 exact Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ Q) hj)
variable {X:Vertex->V.Flag} (lx:Legal X)
include lx
omit lx in
def packetToggle (p:Packet Depth):HPerm (Packet Depth) :=
 (Image.mk (C:=extend (extend start height constV) p (walkArrV (walkFinV here) constV))
  (I:=HPerm (Packet Depth)) _ (walkPermV (walkArrV (walkFinV (prev here)) constV))).pick
  (λρ=>Function.Involutive.toPerm (λx k=>xor (ρ.2 k) (x k)) (by intro;funext;simp))
lemma grain_mean (i j p) :
  cost X (grain i j p)<=4*ravg (λq=>cost X (grain i j q)):=by
 have h (q):grain i j (packetToggle p q)=grain i j p*grain i j q:=by
  (refine (ask (ad (ad (ad (ad (ad (ad (ad start height) chunks) cols) i) j) p) q) _).use ?_
   rintro ⟨⟨⟨⟨⟨⟨⟨_,cap0⟩,cap1⟩,cap2⟩,i⟩,j⟩,p⟩,q⟩)
  dsimp +instances only [ask,im,Sigma.casesOn]
  ext x d k
  simp [Function.Involutive.toPerm]
  grind
 exact cost_shift lx (grain i j) (packetToggle p) _ h ((grainLeg i).app (legal_auto j))
open NSA.IPred
omit lx in
lemma flatten {I:NSA.Obj.{0}} [Nonempty I] [G.Small I] [HFinite I]
  (f:I->G.R) (l:Legal f:=by exact byPlot _) :
  G.res (hcard I)*ravg f=Scale.sum f:=by
 have:=Scale.Small.testable G I
 rw [ravg,rexpect_unif l];field_simp [(G.small_card_pos I).ne']
omit lx in
set_option maxHeartbeats 400000 in
lemma grainPiece (i:Col) (p:Packet Row) (s:IPred Piece) (j:Piece) (m:j∉s)
  (x:Vertex) :
  isolate i (plus j s) p x=isolate i s p (grain i j (strip j p) x) ∧
  isolate i (plus j s) p x=grain i j (strip j p) (isolate i s p x):=by
 let A:=extend (vFrame i) p
  (walkArrV (walkProdV (walkFinV (prev (prev here))) (walkFinV (prev here))) constV)
 let B:=extend A s (walkArrV (walkFinV (prev (prev (prev here)))) constV)
 let D:=extend B j (walkFinV (prev (prev (prev (prev here)))))
 let K:=extend D x (walkArrV
  (walkProdV (walkFinV (prev (prev (prev (prev (prev here)))))) (walkFinV (prev (prev (prev (prev here))))))
  (walkArrV (walkFinV (prev (prev (prev (prev (prev (prev here))))))) constV))
 revert m
 refine (ask K _).use ?_
 rintro ⟨⟨⟨⟨⟨⟨⟨⟨_,k⟩,d⟩,h⟩,i⟩,p⟩,s⟩,j⟩,x⟩ m
 change ¬ s j at m
 constructor <;> funext ⟨k,d⟩ u <;> by_cases e:k=j <;> simp [e,m]
lemma grain_total [G.Small Piece] (i:Col) (p:Packet Row) :
   cost X (single i p) ≤
    4*(G.res chunks*ravg (λj=>ravg λq=>cost X (grain i j q))):=by
 have le:Legal (λj q=>cost X (grain i j q)) :=
   legal_fun λ _ _ hj=>plot_fun λQ u _ hq =>
    ((((((legal_cost Q).app (legal_auto V Q)).app (legal_auto Vertex Q)).app
     (plot_proof λ _=>(inferInstance:Testable Vertex))).app (plot_proof _)).app (lx Q)).app
     (((grainLeg i).map (hj.reindex u)).app hq)
 have lj:Legal (λj=>grain i j (strip j p)) :=
   legal_fun λ _ _ hj=>((grainLeg i).map hj).app ((stripLeg p).map hj)
 rw [← Piece_card,flatten _ (curAvgLeg le),show single i p=isolate i fullP p from by
   (refine (ask (ad (ad (ad (ad (ad start cols) chunks) height) i) p) _).use ?_;rintro ⟨⟨⟨⟨⟨_,k⟩,d⟩,h⟩,i⟩,p⟩);congr 1;funext _ j;by_cases h:j=i <;> simp [h]]
 have b:=cost_sections lx (λs=>isolate i s p) (λj=>grain i j (strip j p)) ?_ ?_ ?_ (isolateLeg i p) lj
 · apply b.trans
   rw [←Scale.sum_mul 4 (curAvgLeg le)]
   refine Scale.sum_mono (permCostLeg lx lj)
    (legal_fun λQ _ hj=>(Scale.legal_mul.map (legal_auto 4 Q)).app ((curAvgLeg le).map hj)) ?_
   intro j
   exact grain_mean lx _ _ _
 · apply HEquiv.ext;intro x;(refine (ask (ad (ad (ad (ad (ad (ad start cols) chunks) height) i) p) x) _).use ?_;rintro ⟨⟨⟨⟨⟨⟨_,k⟩,d⟩,h⟩,i⟩,p⟩,x⟩);funext;simp
 · intro j;(refine (ask (ad (ad (ad (ad (ad (ad start cols) chunks) height) i) p) j) _).use ?_;rintro ⟨⟨⟨⟨⟨⟨_,k⟩,d⟩,h⟩,i⟩,p⟩,j⟩);intro;funext;simp
 · exact grainPiece i p
end Current
namespace Current
open NSA Growth Tally
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} {V:C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM
open scoped Classical
variable {I J:NSA.Obj.{0}}
def toss (g:I->HPerm Vertex) (h:J->HPerm Vertex)
  (z:SumSeed I J):HPerm Vertex :=
 if ifst z=std false then g (ifst (isnd z)) else h (isnd (isnd z))
variable {X:Vertex->V.Flag} (lx:Legal X) {g:I->HPerm Vertex} {h:J->HPerm Vertex}
lemma toss_legal (lg:Legal g) (lh:Legal h):Legal (toss g h) :=
 legal_fun λQ _ hz=>plot_ite
  (((legal_internal_eq.map (legal_auto Bit Q)).app (legal_ifst.map hz)).app (legal_auto (std false) Q))
  (lg.map (legal_ifst.map (legal_isnd.map hz))) (lh.map (legal_isnd.map (legal_isnd.map hz)))
include lx
lemma toss_cost [Nonempty I] [Nonempty J] [Testable I] [Testable J]
   (lg:Legal g) (lh:Legal h) :
   ravg (λz=>cost X (toss g h z)) =
   (ravg (λi=>cost X (g i))+ravg (λj=>cost X (h j)))/2:=by
 have a:(std true:Bit)≠std false:=by refine (ask start _).use ?_;intro;exact (show true≠false by decide)
 have lf:=permCostLeg lx (toss_legal lg lh)
 have lk:Legal (λb:Bit=>λz:ProdObj I J=>cost X (toss g h (ipair b z))) :=
   legal_fun λ _ _ hb=>plot_fun λQ w _ hz =>
    lf.map (((legal_ipair Q).app (hb.reindex w)).app hz)
 rw [ravg_pair _ lf,ravg_bit _ (curAvgLeg lk)]
 simp only [toss,ifst_ipair,isnd_ipair,ite_true,ite_eq_right a]
 congr 2
 · rw [ravg_pair _ (legal_fun λ _ _ hz=>(permCostLeg lx lg).map (legal_ifst.map hz))]
   simp
 · rw [ravg_pair _ (legal_fun λ _ _ hz=>(permCostLeg lx lh).map (legal_isnd.map hz))]
   simp
abbrev File:=(Arr Col (HPerm (Packet Col)))
def gen (i:Col) (f:File):Gen->HPerm Vertex :=
 toss ren (toss (λc=>align (f c)) (λz=>grain i (ifst z) (isnd z)))
omit lx in
lemma alignLeg (f:File):Legal (λc=>align (R:=Row) (f c)) :=
 legal_fun λQ _ hc=>Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _
  (legal_auto _ Q) ((legal_ieval_const f Q).app hc))
omit lx in
lemma grainPairLeg (i:Col):Legal (λz:ProdObj Piece (Packet Depth) =>
  grain i (ifst z) (isnd z)) :=
 legal_fun λ _ _ hz=>((grainLeg i).map (legal_ifst.map hz)).app (legal_isnd.map hz)
omit lx in
lemma renLeg:Legal (λq:HPerm Col=>ren (R:=Row) q) :=
 legal_ren
omit lx in
lemma gen_legal (i:Col) (f:File):Legal (gen i f) :=
 toss_legal renLeg (toss_legal (alignLeg f) (grainPairLeg i))
omit lx in
def permShift (q:HPerm Col):HPerm (HPerm Col):=by
 refine (im (ad (ad start cols) q) _).pick ?_
 exact λρ=>⟨λg=>g.trans ρ.2,λg=>g.trans ρ.2.symm,
  by intro;ext;simp,by intro;ext;simp⟩
omit lx in
lemma permShift_apply (q g:HPerm Col):permShift q g=q*g:=by
 refine (ask (ad (ad (ad start cols) q) g) _).use ?_
 rintro ⟨⟨⟨_,_⟩,_⟩,_⟩
 rfl
set_option maxHeartbeats 320000 in
lemma split [Breeze G] (i:Col) (f:File) {p:G.R}
   (m:ravg (λz=>cost X (gen i f z))<=p) :
   (∀ q,cost X (ren q)<=8*p) ∧
   (∀ c,cost X (align (f c))<=G.res cols*(4*p)) ∧
   (∀ j b,cost X (single j b)<=G.res chunks*(200*p)):=by
 let r q:=cost X (ren q)
 let a c:=cost X (align (f c))
 let k j:=ravg λq=>cost X (grain i j q)
 have lr:Legal r:=permCostLeg lx renLeg
 have la:Legal a:=permCostLeg lx (alignLeg f)
 have lk:Legal (λj q=>cost X (grain i j q)) :=
   legal_fun λ _ _ hj=>plot_fun λQ u _ hq =>
     ((((((legal_cost Q).app (legal_auto V Q)).app (legal_auto Vertex Q)).app
      (plot_proof λ _=>(inferInstance:Testable Vertex))).app (plot_proof _)).app (lx Q)).app
      (((grainLeg i).map (hj.reindex u)).app hq)
 have M:(ravg r+(ravg a+ravg k)/2)/2<=p:=by
   unfold gen at m
   rw [toss_cost lx renLeg (toss_legal (alignLeg f) (grainPairLeg i)),
     toss_cost lx (alignLeg f) (grainPairLeg i),
     ravg_pair _ (permCostLeg lx (grainPairLeg i))] at m
   simpa using m
 have r0:0<=ravg r:=by unfold r;refine Sums.pointwise _ _ false (Display.probability _ _ _ rfl) (Sums.self _ _ lr) True.intro ?_;intro;exact cost_nonneg lx _
 have a0:0<=ravg a:=by unfold a;refine Sums.pointwise _ _ false (Display.probability _ _ _ rfl) (Sums.self _ _ la) True.intro ?_;intro;exact cost_nonneg lx _
 have k0:0<=ravg k:=by unfold k;refine Sums.pointwise _ _ false (Display.probability _ _ _ rfl) (Sums.self _ _ (curAvgLeg lk)) True.intro ?_;intro v;refine Sums.pointwise _ _ false (Display.probability _ _ _ rfl) (Sums.self _ _ (lk.app (legal_auto v))) True.intro ?_;intro;exact cost_nonneg lx _
 have p0:0<=p:=by linarith only [M,r0,a0,k0]
 have u:=Breeze.le (G:=G)
 have R q:cost X (ren q)<=8*p:=by
   let l:=permShift q
   have e (g):l g=q*g:=permShift_apply q g
   refine (cost_shift lx ren l (ren q) (by intro;rw [e,ren_mul]) renLeg).trans ?_
   change 4*ravg r<=_
   linarith only [M,a0,k0]
 refine ⟨R,λc => ?_,λj b => ?_⟩
 · have:=lift_small G Col
   apply (Scale.single_le_sum (f:=a) la (λ _=>cost_nonneg lx _) c).trans
   rw [← flatten _ la,Col_card]
   exact mul_le_mul_of_nonneg_left (by linarith only [M,r0,k0]) (zero_le_one.trans ((by simpa using (Scale.res_le_iff G.mod_one (colsMod.mono u)).mpr (.of_le colsOne))))
 · have:=lift_small G Piece
   have u1:1<=G.res chunks:=by
     simpa using (Scale.res_le_iff G.mod_one (chunksMod.mono u)).mpr (.of_le chunksOne)
   have l:=mul_le_mul_of_nonneg_left (show ravg k<=4*p by linarith only [M,r0,a0])
     (zero_le_one.trans u1)
   obtain ⟨q,e⟩:∃ q:HPerm Col,q i=j:=by
     (refine (ask (ad (ad (ad start cols) i) j) _).use ?_;rintro ⟨⟨⟨_,cap0⟩,i⟩,j⟩);exact ⟨Equiv.swap i j,by simp⟩
   rw [← e]
   unfold k at l
   linarith only [cost_single lx q i b,R q,grain_total lx i b,l,
     mul_le_mul_of_nonneg_right u1 p0,p0]
end Current
end XTR
end RankCircuits
end NumberTheory
end OAI
end
noncomputable section
open OAI.NumberTheory.RankCircuits.Growth
namespace OAI.NumberTheory.RankCircuits.XTR.Current
open NSA Growth Tally
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} {V:C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM
structure Charge (f:File) (X:Vertex->V.Flag) (r:G.R):Prop where
 coarse:ledgerD<=G
 dim:V.dim=1
 lx:Legal X
 unit (z):(X z).Within 0 1
 pos:0<r
 pays:¬ ledgerD.Tiny r.val
 var:variance X=G.res cols*r
 rename (q):cost X (ren q)<=r/(G.res cols)^8
 gate (c):cost X (align (f c))<=r/(G.res cols)^8
 refresh (j b):cost X (single j b)<=2^80*r
lemma colsHigh {G:Scale} (u:root<=G):1000<=G.res cols:=by
 have hm:G.Mod 1000:=(Grow.of_nonneg_le (by norm_num)
   (show (1000:fixed ℝ)<=2^10 by norm_num)).trans ((Grow.twoBound _).powOne _)
 have e:(1000:fixed ℝ)<=cols :=
   (show (1000:fixed ℝ)<=2^50 by norm_num).trans colsL
 simpa using (Scale.res_le_iff hm (colsMod.mono u)).mpr (AlmostLE.of_le e)
lemma stepsHigh {G:Scale} (u:root<=G):0<G.res steps :=
 zero_lt_one.trans_le (by
  simpa using (Scale.res_le_iff G.mod_one (stepsMod.mono u)).mpr (AlmostLE.of_le stepsOne))
private lemma bills [Breeze G] (r:G.R) (rp:0<r) :
  let p:=100*(G.res cols*r)/G.res steps
  8*p<=r/(G.res cols)^8 ∧
  G.res cols*(4*p)<=r/(G.res cols)^8 ∧
  G.res chunks*(200*p)<=2^80*r:=by
 dsimp only
 have u:=Breeze.le (G:=G)
 have b:=colsHigh u
 have z:0<G.res cols:=lt_of_lt_of_le (by norm_num) b
 have mc:=colsMod.mono u
 have e:G.res steps=G.res cols^11:=by rw [steps_cast,Scale.res_pow mc]
 have f:G.res chunks=2^60*G.res cols^10:=by
  rw [chunks_cast,Scale.res_mul ((Grow.twoBound _).powOne _)
   ((show Grow G.v (cols:fixed ℝ) 1 from mc).powOne _),
   Scale.res_pow (Grow.twoBound _),Scale.res_pow mc,Scale.res_ofNat]
 rw [e,f]
 have t:800<=(G.res cols)^2:=by nlinarith only [b,sq_nonneg (G.res cols-1000)]
 refine ⟨?_,?_,?_⟩
 · field_simp <;> linarith only [t,b,rp,mul_le_mul_of_nonneg_right t rp.le]
 · field_simp <;> linarith only [t,b,rp,mul_le_mul_of_nonneg_right b rp.le,rp]
 · field_simp <;> linarith only [t,b,rp,rp]
lemma root_le_ledger:root<=ledgerD:=by
 have h:=(Slack_growth 700000000).2.2.1
 rw [Slack_zero] at h
 have z:Grow ledgerD.v (base:fixed ℝ) 1 :=
  (Grow.of_nonneg_le (Slack_positive 700000000).le h).trans (QS_cmp 510000000).2
 exact root_cmp.1.change z
lemma charge (coarse:ledgerD<=G) (go:Gossip V) (np:NoPort V)
  (f:File) :
  ∃ (X:Vertex->V.Flag) (r:G.R),Charge f X r:=by
 obtain ⟨dim,_,c,m,big,fail⟩:=np
 have u:=root_le_ledger.trans coarse
 have:Breeze G:=⟨u⟩
 let i:Col:=Classical.ofNonempty
 obtain ⟨g,e⟩:=(gen_legal i f).internal
 obtain ⟨X,lx,wx,var,edge⟩:=power_law c fail dim go (room c big) stepsOne
  (stepsMod.mono u) stepsCap g
 let r:=variance X/G.res cols
 have cp:0<G.res cols:=lt_of_lt_of_le (by norm_num) (colsHigh u)
 have v:variance X=G.res cols*r:=by unfold r;field_simp
 have rp:0<r:=div_pos
  (lt_of_not_ge (λe=>var (AlmostLE.of_le e))) cp
 have pay:¬ ledgerD.Tiny r.val:=by
  intro k
  have b:=colsMod.mono root_le_ledger
  have m₁:=((Scale.res_approx (b.mono coarse)).shrink coarse).symm.bounded b
  have m₂:=((Scale.res_approx (m.mono coarse)).shrink coarse).symm.bounded m
  have z:=k.mul_mod (show ledgerD.Mod (G.res cols).val from m₁)
  rw [mul_comm,←Scale.R.val_mul,←v] at z
  exact var (show AlmostLE c.d.val (variance X).val 0 from
   (AlmostEq.ofTiny (show Much ledgerD.v (variance X).val 1 from z)).le.shrink m₂)
 have h:ravg (λz=>cost X (gen i f z))<=100*(G.res cols*r)/G.res steps:=by
  rw [e,←v,le_div_iff₀ (stepsHigh u),mul_comm]
  exact edge
 obtain ⟨A,B,D⟩:=split lx i f h
 obtain ⟨a,b,d⟩:=bills r rp
 exact ⟨X,r,coarse,dim,lx,wx,rp,pay,v,
  λ _=>(A _).trans a,λ _=>(B _).trans b,λ _ _=>(D _ _).trans d⟩
end Current
end XTR
end RankCircuits
end NumberTheory
end OAI
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA
open Pin21
open OAI.NumberTheory.RankCircuits.Growth
namespace OAI.NumberTheory.RankCircuits.XTR.Lab
open NSA Growth Tally HX HX.Obj
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} {E:Lab C}
variable {p:G.R} {X X' Y Y' Z W:E.Ray}
namespace Bay
variable {F:Bay E p} {f:Curve G} {d} (h:f.Gentle p d)
include h
lemma Cal.bend (m:F.Cal X):F.Cal (X.bend f) :=
 ⟨m.mild.bend h,λa=>(m.splits a).bend_l h (F.beam a).opp m.mild⟩
lemma Beam.bend (b:F.Beam X X'):F.Beam (X.bend f) (X'.bend f.flip) :=
 ⟨b.fst.bend h,b.snd.bend h.flip,λt=>(b.splits t).bend_r h b.opp t.mild⟩
lemma Span.bend (b:F.Span X):F.Span (X.bend f) :=
 (b.choose_spec.bend h).span
end Bay
end OAI.NumberTheory.RankCircuits.XTR.Lab
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA
open Pin21
namespace OAI.NumberTheory.RankCircuits.XTR.Vertical
open NSA Growth HX HX.Obj
variable {G H D:Scale} {κ:HX.Sig G} {C:HX G κ} {κ₂:HX.Sig H} {E:HX H κ₂}
variable {V:E.Obj} {O:C.Obj} (v:Vertical D V O)
inductive Move (tokens:V.Sector->Prop) (x:V.Sector):ℕ->V.Sector->Prop
  | read:Move tokens x 0 x
  | token {a} (h:tokens a):Move tokens x 0 a
  | inf {d a b} (l:Move tokens x d a) (r:Move tokens x d b) :
      Move tokens x (d+1) (a⊓b)
  | sup {d a b} (l:Move tokens x d a) (r:Move tokens x d b) :
      Move tokens x (d+1) (a⊔b)
variable {tokens:V.Sector->Prop} {x:V.Sector} {d:ℕ} {a:V.Sector}
lemma Move.mono (h:Move tokens x d a) {e} (k:d<=e):Move tokens x e a:=by
  induction e,k using Nat.le_induction with
  | base=>exact h
  | succ _ _ ih=>simpa using ih.inf ih
open BraidAux
lemma move_codes (q:Scale) {J:NSA.Obj.{0}} [q.Small J] [Nonempty J]
    {tile:J->V.Sector} (leg:Legal tile) (d:ℕ) :
    ∃ (K:NSA.Obj.{0}) (_:q.Small K) (_:Nonempty K)
        (f:K->V.Sector->V.Sector),
      (∀ x a,Move (· ∈ Set.range tile) x d a -> ∃ k,f k x=a) ∧
      ∀ {P I:NSA.Obj.{0}} {r:P->K} {g:P->(I->V.Sector)->V.Sector},
        Legal r->Braid g->Braid (λp w=>f (r p) (g p w)):=by
  induction d with
  | zero =>
    refine ⟨(ProdObj Bit J),inferInstance,⟨ipair off Classical.ofNonempty⟩,
      λp x=>if ifst p=off then x else tile (isnd p), ?_,?_⟩
    · intro x a h
      cases h with
      | read=>exact ⟨ipair off (Classical.ofNonempty),by simp⟩
      | token l =>
        obtain ⟨j,rfl⟩:=l
        exact ⟨ipair on j,by simp [show on≠off by unfold on off;refine (ask start _).use ?_;intro;change true≠false;decide]⟩
    · intro P I r g l b
      refine b.ite (.const (legal_fun λ _ _ h=>leg.map (legal_isnd.map (l.map h)))) ?_
      exact legal_fun λT _ h=>((legal_internal_eq.map (legal_auto Bit T)).app
        (legal_ifst.map (l.map h))).app (legal_auto off T)
  | succ d ih =>
    obtain ⟨K,m,n,f,enc,w⟩:=ih
    refine ⟨(ProdObj Bit ((ProdObj K K))),inferInstance,
      ⟨ipair off (ipair Classical.ofNonempty Classical.ofNonempty)⟩,λp x =>
      let a:=f (ifst (isnd p)) x
      let b:=f (isnd (isnd p)) x
      if ifst p=off then a⊓b else a⊔b, ?_,?_⟩
    · intro x a h
      cases h with
      | inf l r =>
        obtain ⟨i,rfl⟩:=enc _ _ l;obtain ⟨j,rfl⟩:=enc _ _ r
        exact ⟨ipair off (ipair i j),by simp⟩
      | sup l r =>
        obtain ⟨i,rfl⟩:=enc _ _ l;obtain ⟨j,rfl⟩:=enc _ _ r
        exact ⟨ipair on (ipair i j),by simp [show on≠off by unfold on off;refine (ask start _).use ?_;intro;change true≠false;decide]⟩
    · intro P I r g l b
      have ld:Legal (λp=>ifst (isnd (r p))) :=
        legal_fun λ _ _ h=>legal_ifst.map (legal_isnd.map (l.map h))
      have rd:Legal (λp=>isnd (isnd (r p))) :=
        legal_fun λ _ _ h=>legal_isnd.map (legal_isnd.map (l.map h))
      refine .ite (.inf (w ld b) (w rd b)) (.sup (w ld b) (w rd b)) ?_
      exact legal_fun λT _ h=>((legal_internal_eq.map (legal_auto Bit T)).app
        (legal_ifst.map (l.map h))).app (legal_auto off T)
end OAI.NumberTheory.RankCircuits.XTR.Vertical
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo
open scoped Classical
open FW Housing
variable {p:Stage}
open Rise
namespace Step
variable (f:Step p)
abbrev Strand:=f.r.Pass×Phase p
def strand (x:Node p):f.Strand:=(f.pass x.tape,x.phase)
def digit (x:Node p):=f.a.read x.tape
set_option maxRecDepth 4096 in
lemma strand_eq {x z:Node p} (hx:x.s=f.s) (hz:z.s=f.t) :
  f.strand x=f.strand z ↔
   f.a.wipe x.tape=f.a.wipe z.tape/\x.phase=z.phase:=by
 rw [strand,strand,Prod.mk.injEq,f.pass_eq (hx ▸ x.on) (hz ▸ z.on)]
set_option maxRecDepth 4096 in
lemma across {x z:Node p} {σ:Design p}
  (hx:f.testX σ x) (hz:f.testZ σ z) (h:f.strand x=f.strand z) :
  f.a.wipe x.tape=f.a.wipe z.tape/\x.phase=z.phase :=
 (f.strand_eq hx.1.1 hz.1.1).mp h
section
variable (b:Batch p)
def fuel (v:Pitch f):Label p := .inr (b,⟨f,v⟩)
set_option maxRecDepth 4096 in
lemma fuel_inj:Function.Injective (f.fuel b):=by
 intro x y h;simpa [fuel] using h
end
end Step
def Batch.Owns (b:Batch p) (x:Slot p):=x=stageSlot b x.node
namespace Batch
variable {b c:Batch p} {x:Slot p}
set_option maxRecDepth 4096 in
lemma Owns.false (h:b.Owns x):x.house=false:=by rw [show x=_ from h];rfl
set_option maxRecDepth 4096 in
lemma Owns.booth (h:b.Owns x) :
  p.stock.place x=x.node.s.booth b.1.1 x.node.grid :=
 congrArg p.stock.place h
set_option maxRecDepth 4096 in
lemma Owns.tag (h:b.Owns x):(p.stock.place x).tag=x.node.s.paint:=by
 rw [h.booth];rfl
set_option maxRecDepth 4096 in
lemma Owns.unique (h:b.Owns x) (g:c.Owns x):b=c :=
 congrArg Prod.fst (Sum.inr.inj (Eq.trans (Eq.symm h) g))
@[simp] theorem owns (b:Batch p) (u:Node p):b.Owns (stageSlot b u):=rfl
end Batch
namespace Step
variable (f:Step p) (σ:Design p) (b:Batch p)
def west (x:Slot p):=b.Owns x/\f.testX σ x.node
def east (x:Slot p):=b.Owns x/\f.testZ σ x.node
structure Passes (x:Slot p) (y:Label p) (z:Slot p):Prop where
 left:f.west σ b x
 right:f.east σ b z
 shared:f.strand x.node=f.strand z.node
 address:∃ v:Pitch f,y=f.fuel b v ∧
  f.digit x.node=v.1.2.val/\f.digit z.node=v.1.1.val
def beam:Piece p.stock where
  xs:={x | f.west σ b x}
  ys:=Set.range (f.fuel b)
  zs:={x | f.east σ b x}
  edge:=f.Passes σ b
set_option maxRecDepth 4096 in
lemma beam_good:(f.beam σ b).Good where
 x h:=h.left
 z h:=h.right
 y h:=by
  obtain ⟨v,e,-⟩:=h.address
  exact ⟨v,e.symm⟩
 tags:=by
  rintro x y z ⟨⟨ox,wx⟩,⟨oz,ez⟩,-,v,rfl,-⟩ i
  rw [ox.tag,oz.tag,wx.1.1,ez.1.1,f.paint,Pi.add_apply,add_sub_cancel_left]
  rfl
set_option maxRecDepth 4096 in
lemma beam_split:Piece.Split (f.beam σ) where
 x h g:=h.1.unique g.1
 z h g:=h.1.unique g.1
 y:=by
  rintro b c y ⟨v,rfl⟩ ⟨w,h⟩
  exact (congrArg Prod.fst (Sum.inr.inj h)).symm
end Step
end EllipticRank.Geo
namespace RFS
open Filter Topology Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {D:Script}
structure Square.Patch (S:Square D) where
 vert (v):Tower (S.vertMotion v)
 put (v) (w):(S.V w).obj →+ vert v
namespace Tape
variable {S:Square D} (t:Tape S)
def patch:S.Patch:=⟨t.vert,t.put⟩
class Trend:Prop where
 sec_growth (B) {X} (hX:t.Small X) :
  Tendsto (λw=>len (t.sec B X w) - w*len X) atTop (𝓝 (t.deg B X))
 close_history {B:t.Hist} (hB:B.On t.Adm) {ε:ℝ} (hε:0<ε) :
  ∃ δ>0, ∀ f:t.Cut->t.Cut,
   B.On (λX=>t.Adm (f X)/\dist (f X) X<δ) →
    (∀ w,dist (t.sol (B.instCut f) w) (t.sol B w)<ε) ∧
    (∀ X, |t.deg (B.instCut f) X - t.deg B X| < ε)
end Tape
end OAI.NumberTheory.RFS
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA
open Pin21
namespace OAI.NumberTheory.EllipticRank.Low
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
local instance rinst8f47cbae:rankInstanceType (@topSmall) := @topSmall
variable {r:Reel} {h:Hall r} {a b c:r.sig.Wire}
open Obj Cable
structure Film (h:Hall r) (a:r.sig.Wire) where
 still:∀ j,(h.room a j).Sub
 legal_still:Legal still
def Hall.filmSpace (h:Hall r):Space.{2} :=
 (internalSpace Dyn.{0}).hom h.B.zoneSpace
namespace Film
instance:Law (Film h a) h.filmSpace:=Law.pull still
instance:AllLegal (Film h a):=⟨λU=>U.legal_still⟩
lemma legal_mk:Legal (@mk r h):=by
 refine legal_fun λ _ bX0 bH0=>plot_fun λ _ bR1 bX1 bH1=>plot_fun λP bR2 e he => ?_;let a:=λj=>bX0 (bR1 (bR2 j));have ha:Plot a:=((bH0.reindex bR1).reindex bR2);let U:=λj=>bX1 (bR2 j);have hU:Plot U:=(bH1.reindex bR2)
 exact hU
lemma legal_still_fn:Legal (@still r h):=by
 refine legal_fun λ _ bX0 bH0=>plot_fun λP bR1 U hU => ?_;let a:=λj=>bX0 (bR1 j);have ha:Plot a:=(bH0.reindex bR1)
 exact hU
def montage (U:Film h a):(h.box a).Sub :=
 Sub.pi U.still
lemma legal_montage:Legal (@montage r h):=by unfold montage;exact λI=>plot_fun λJ r_1 x a=>plot_fun λJ_1 r_2 x_1 a_1=>Plot.app (Plot.app (Plot.app (Plot.app (Sub.legal_pi J_1) (legal_auto h.J J_1)) (plot_proof λi=>h.small)) (Plot.app (Hall.legal_room h J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r_2 J_1) (plot_id J_1))))) (Plot.app (Plot.app (legal_still_fn J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r_2 J_1) (plot_id J_1)))) a_1)
@[simp] theorem mem_montage {s:Obs r.G} [s.q.Small h.J] (U:Film h a)
  (x:(h.box a).El s) :
  ((U.montage).contains x) ↔ ∀ j,((U.still j).contains (x.eval j)):=by
 unfold montage
 exact Sub.mem_pi (by exact λI=>Plot.app (Hall.legal_room h I) (legal_auto a I)) (by exact λI=>Plot.app (Plot.app (legal_still_fn I) (legal_auto a I)) (legal_auto U I))
def frame (U:Film h a) (j:h.J):h.B.Zone (core a) :=
 (U.still j).zone
lemma legal_frame:Legal (@frame r h):=by unfold frame;exact λI=>plot_fun λJ r_1 x a=>plot_fun λJ_1 r_2 x_1 a_1=>plot_fun λJ_2 r_3 x_2 a_2=>Plot.app (Plot.app (Sub.legal_zone J_2) (Plot.app (Plot.app (Hall.legal_room h J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r_2 J_2) (Plot.app (legal_ieval_const r_3 J_2) (plot_id J_2))))) a_2)) (Plot.app (Plot.app (Plot.app (legal_still_fn J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r_2 J_2) (Plot.app (legal_ieval_const r_3 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_3 J_2) (plot_id J_2)))) a_2)
lemma lo (U:Film h a) (j):h.d.get a j<=U.frame j:=(U.still j).lo
lemma hi (U:Film h a) (j):U.frame j<=h.n.get a j:=(U.still j).hi
lemma montage_zone (U:Film h a) :
  U.montage.zone=Zone.pi U.frame :=
 Sub.zone_pi (by exact λI=>Plot.app (Hall.legal_room h I) (legal_auto a I)) (by exact λI=>Plot.app (Plot.app (legal_still_fn I) (legal_auto a I)) (legal_auto U I))
lemma byFrame {U V:Film h a} (e:∀ j,U.frame j=V.frame j):U=V:=by
 suffices e:U.still=V.still by cases U;cases V;cases e;rfl
 funext j
 exact Sub.zone_injective (e j)
instance:Bot (Film h a):=⟨⟨λ _=>⊥,by exact λI=>plot_fun λJ r_1 x a_1=>Plot.app (Sub.legal_bot J) (Plot.app (Plot.app (Hall.legal_room h J) (legal_auto a J)) a_1)⟩⟩
instance:Top (Film h a):=⟨⟨λ _=>⊤,by exact λI=>plot_fun λJ r_1 x a_1=>Plot.app (Sub.legal_top J) (Plot.app (Plot.app (Hall.legal_room h J) (legal_auto a J)) a_1)⟩⟩
instance:Min (Film h a) :=
 ⟨λU V=>⟨λj=>U.still j⊓V.still j,by exact λI=>plot_fun λJ r_1 x a_1=>Plot.app (Plot.app (Plot.app (Sub.legal_inf J) (Plot.app (Plot.app (Hall.legal_room h J) (legal_auto a J)) a_1)) (Plot.app (Plot.app (Plot.app (legal_still_fn J) (legal_auto a J)) (legal_auto U J)) a_1)) (Plot.app (Plot.app (Plot.app (legal_still_fn J) (legal_auto a J)) (legal_auto V J)) a_1)⟩⟩
lemma legal_bot:Legal (λa=>(⊥ : Film h a)):=by
 refine legal_fun λ _ _ a=>((legal_mk.map a).app ?_).app (plot_proof _)
 exact plot_fun λ _ r _ b=>Sub.legal_bot.map ((h.legal_room.map (a.reindex r)).app b)
lemma legal_top:Legal (λa=>(⊤ : Film h a)):=by
 refine legal_fun λ _ _ a=>((legal_mk.map a).app ?_).app (plot_proof _)
 exact plot_fun λ _ r _ b=>Sub.legal_top.map ((h.legal_room.map (a.reindex r)).app b)
lemma legal_inf:Legal (λa (U V:Film h a)=>U⊓V):=by
 refine legal_fun λ _ _ a=>plot_fun λ _ r _ u=>plot_fun λ _ s _ v => ?_
 have x:=(a.reindex r).reindex s
 refine ((legal_mk.map x).app ?_).app (plot_proof _)
 refine plot_fun λ _ t _ j => ?_
 have y:=x.reindex t
 have z:=(h.legal_room.map y).app j
 have f:=((legal_still_fn.map y).app ((u.reindex s).reindex t)).app j
 have g:=((legal_still_fn.map y).app (v.reindex t)).app j
 exact ((Sub.legal_inf.map z).app f).app g
@[simp] theorem still_bot (j):(⊥ : Film h a).still j = ⊥ := rfl
@[simp] theorem still_top (j):(⊤ : Film h a).still j = ⊤ := rfl
@[simp] theorem still_inf (U V:Film h a) (j) :
 (U⊓V).still j=U.still j⊓V.still j:=rfl
@[simp] theorem frame_bot (j):(⊥ : Film h a).frame j=h.d.get a j:=rfl
@[simp] theorem frame_top (j):(⊤ : Film h a).frame j=h.n.get a j:=rfl
@[simp] theorem frame_inf (U V:Film h a) (j) :
 (U⊓V).frame j=U.frame j⊓V.frame j:=rfl
@[simp] theorem montage_bot:(⊥ : Film h a).montage = ⊥ := Sub.pi_bot
@[simp] theorem montage_top:(⊤ : Film h a).montage = ⊤ := Sub.pi_top (by exact λI=>Plot.app (Hall.legal_room h I) (legal_auto a I))
@[simp] theorem montage_inf (U V:Film h a) :
  (U⊓V).montage=U.montage⊓V.montage :=
 Sub.pi_inf (by exact λI=>Plot.app (Hall.legal_room h I) (legal_auto a I)) U.legal_still V.legal_still
def image (U:Film h a) (f:r.sig.Arr a b):Film h b :=
 ⟨λj=>(h.step f j).image (U.still j),by exact λI=>plot_fun λJ r_1 x a_1=>Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_image J) (Plot.app (Plot.app (Hall.legal_room h J) (legal_auto a J)) a_1)) (Plot.app (Plot.app (Hall.legal_room h J) (legal_auto b J)) a_1)) (Plot.app (Plot.app (Plot.app (Plot.app (Hall.legal_step h J) (legal_auto a J)) (legal_auto b J)) (legal_auto f J)) a_1)) (Plot.app (Plot.app (Plot.app (legal_still_fn J) (legal_auto a J)) (legal_auto U J)) a_1)⟩
def pre (V:Film h b) (f:r.sig.Arr a b):Film h a :=
 ⟨λj=>(h.step f j).preimage (V.still j),by exact λI=>plot_fun λJ r_1 x a_1=>Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_preimage J) (Plot.app (Plot.app (Hall.legal_room h J) (legal_auto a J)) a_1)) (Plot.app (Plot.app (Hall.legal_room h J) (legal_auto b J)) a_1)) (Plot.app (Plot.app (Plot.app (Plot.app (Hall.legal_step h J) (legal_auto a J)) (legal_auto b J)) (legal_auto f J)) a_1)) (Plot.app (Plot.app (Plot.app (legal_still_fn J) (legal_auto b J)) (legal_auto V J)) a_1)⟩
def ker (U:Film h a) (f:r.sig.Arr a b):Film h a :=
 U⊓pre ⊥ f
def prod (U:Film h a) (V:Film h b):Film h (Knobs.prod a b) :=
 U.pre (Knobs.fst _ _)⊓V.pre (Knobs.snd _ _)
lemma legal_image:Legal (@image r h):=by
 refine legal_fun λ _ _ a=>plot_fun λ _ r _ b=>plot_fun λ _ s _ u =>
  plot_fun λ _ t _ f => ?_
 have x:=((a.reindex r).reindex s).reindex t
 have y:=(b.reindex s).reindex t
 refine ((legal_mk.map y).app ?_).app (plot_proof _)
 refine plot_fun λ _ q _ j => ?_
 have A:=x.reindex q
 have B:=y.reindex q
 have l:=(h.legal_room.map A).app j
 have k:=(h.legal_room.map B).app j
 have F:=(((h.legal_step.map A).app B).app (f.reindex q)).app j
 have U:=((legal_still_fn.map A).app ((u.reindex t).reindex q)).app j
 exact (((Hom.legal_image.map l).app k).app F).app U
lemma legal_pre:Legal (@pre r h):=by
 refine legal_fun λ _ _ a=>plot_fun λ _ r _ b=>plot_fun λ _ s _ u =>
  plot_fun λ _ t _ f => ?_
 have x:=((a.reindex r).reindex s).reindex t
 have y:=(b.reindex s).reindex t
 refine ((legal_mk.map x).app ?_).app (plot_proof _)
 refine plot_fun λ _ q _ j => ?_
 have A:=x.reindex q
 have B:=y.reindex q
 have l:=(h.legal_room.map A).app j
 have k:=(h.legal_room.map B).app j
 have F:=(((h.legal_step.map A).app B).app (f.reindex q)).app j
 have U:=((legal_still_fn.map B).app ((u.reindex t).reindex q)).app j
 exact (((Hom.legal_preimage.map l).app k).app F).app U
lemma legal_ker:Legal (@ker r h):=by unfold ker;exact λI=>plot_fun λJ r_1 x a=>plot_fun λJ_1 r_2 x_1 a_1=>plot_fun λJ_2 r_3 x_2 a_2=>plot_fun λJ_3 r_4 x_3 a_3=>Plot.app (Plot.app (Plot.app (legal_inf J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r_2 J_3) (Plot.app (legal_ieval_const r_3 J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal a_2 J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3)))) (Plot.app (Plot.app (Plot.app (Plot.app (legal_pre J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r_2 J_3) (Plot.app (legal_ieval_const r_3 J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_3 J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3))))) (Plot.app (legal_bot J_3) (Plot.app (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_3 J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3)))))) a_3)
lemma legal_prod:Legal (@prod r h):=by unfold prod;exact λI=>plot_fun λJ r_1 x a=>plot_fun λJ_1 r_2 x_1 a_1=>plot_fun λJ_2 r_3 x_2 a_2=>plot_fun λJ_3 r_4 x_3 a_3=>Plot.app (Plot.app (Plot.app (legal_inf J_3) (Plot.app (Plot.app (Knobs.Coherent.legal_prod J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r_2 J_3) (Plot.app (legal_ieval_const r_3 J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_3 J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3)))))) (Plot.app (Plot.app (Plot.app (Plot.app (legal_pre J_3) (Plot.app (Plot.app (Knobs.Coherent.legal_prod J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r_2 J_3) (Plot.app (legal_ieval_const r_3 J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_3 J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r_2 J_3) (Plot.app (legal_ieval_const r_3 J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal a_2 J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3)))) (Plot.app (Plot.app (Knobs.Coherent.legal_fst J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r_2 J_3) (Plot.app (legal_ieval_const r_3 J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_3 J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3))))))) (Plot.app (Plot.app (Plot.app (Plot.app (legal_pre J_3) (Plot.app (Plot.app (Knobs.Coherent.legal_prod J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r_2 J_3) (Plot.app (legal_ieval_const r_3 J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_3 J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_3 J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3))))) a_3) (Plot.app (Plot.app (Knobs.Coherent.legal_snd J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r_2 J_3) (Plot.app (legal_ieval_const r_3 J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_3 J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3))))))
section
variable (U:Film h a) (V:Film h b) (f:r.sig.Arr a b) (j:h.J)
@[simp] theorem still_image:(U.image f).still j=(h.step f j).image (U.still j):=rfl
@[simp] theorem still_pre:(V.pre f).still j=(h.step f j).preimage (V.still j):=rfl
@[simp] theorem still_ker:(U.ker f).still j=U.still j⊓(h.step f j).ker:=rfl
@[simp] theorem montage_image :
  (U.image f).montage=(h.shift f).image U.montage :=
 (Hom.image_block_pi (by exact λI=>Plot.app (Hall.legal_room h I) (legal_auto a I)) (by exact λI=>Plot.app (Hall.legal_room h I) (legal_auto b I)) (by exact λI=>Plot.app (Plot.app (Plot.app (Hall.legal_step h I) (legal_auto a I)) (legal_auto b I)) (legal_auto f I)) (by exact λI=>Plot.app (Plot.app (legal_still_fn I) (legal_auto a I)) (legal_auto U I))).symm
@[simp] theorem montage_pre :
  (V.pre f).montage=(h.shift f).preimage V.montage :=
 (Hom.preimage_block_pi (by exact λI=>Plot.app (Hall.legal_room h I) (legal_auto a I)) (by exact λI=>Plot.app (Hall.legal_room h I) (legal_auto b I)) (by exact λI=>Plot.app (Plot.app (Plot.app (Hall.legal_step h I) (legal_auto a I)) (legal_auto b I)) (legal_auto f I)) (by exact λI=>Plot.app (Plot.app (legal_still_fn I) (legal_auto b I)) (legal_auto V I))).symm
@[simp] theorem montage_ker :
  (U.ker f).montage=U.montage⊓(h.shift f).ker:=by
 rw [ker,montage_inf,montage_pre,montage_bot]
 rfl
@[simp] theorem montage_prod :
  (U.prod V).montage =
   (h.shift (Knobs.fst a b)).preimage U.montage ⊓
   (h.shift (Knobs.snd a b)).preimage V.montage:=by
 simp [prod]
@[simp] theorem frame_image :
  (U.image f).frame j=(U.frame j).image (up f)⊔h.d.get b j :=
 (h.desc f j).zone_image (U.still j)
@[simp] theorem frame_pre :
  (V.pre f).frame j=(h.n.get a j).whereIn (up f) (V.frame j) :=
 (h.desc f j).zone_preimage (V.still j)
@[simp] theorem frame_ker :
  (U.ker f).frame j=(U.frame j).whereIn (up f) (h.d.get b j):=by
 apply Zone.ext;intro x
 rw [ker,frame_inf,frame_pre,frame_bot]
 simp
 exact λhx _=>U.hi j hx
@[simp] theorem frame_prod :
  (U.prod V).frame j=(U.frame j).prod (V.frame j):=by
 rw [prod,frame_inf,frame_pre,frame_pre,h.n.prod]
 change (((h.n.get a j).prod (h.n.get b j)).whereIn (Knobs.fst _ _) _ ⊓
   ((h.n.get a j).prod (h.n.get b j)).whereIn (Knobs.snd _ _) _)=_
 apply Zone.ext;intro x
 simp
 exact ⟨λp=>⟨p.1.2,p.2.2⟩,λ⟨hu,hv⟩ =>
  let hn:=And.intro (U.hi j hu) (V.hi j hv)
  ⟨⟨hn,hu⟩,⟨hn,hv⟩⟩⟩
end
end Film
end Low
end EllipticRank
end NumberTheory
end OAI
end
noncomputable section
namespace OAI.NumberTheory.RFS.Square.Patch
variable {D:Script} {S:Square D}
structure Charts (P:S.Patch) where
 put_mem (v w x):P.put v w x∈(P.vert v).suf 0
 proj (v d):(OAI.NumberTheory.RFS.Stage.Obj.Hom ((S.V d).obj) ((P.vert v).bar 0 d))
 surj (v d):Function.Surjective (proj v d)
 ker (v d):(proj v d).ker=(S.spot v.2 d).ker
 see (v d w x):(P.vert v).see 0 d ⟨P.put v w x,put_mem ..⟩ =
  proj v d (S.low v.1 d w x)
 roll (v) {d} (hd:0<=d) {w w'} (hw:w+d<=w') (x) :
  P.put v w' (S.send (D.pow v.1 d) w w' x)=(P.vert v).roll d (P.put v w x)
 op (v):D.R->(P.vert v).Hom (P.vert v)
 sends (v) {f:D.R} (hf:f.Good D.n):(op v f).Sends 0 0
 action (v) {f:D.R} (hf:f.Good D.n) {w w'} (hw:w+f.cost D.n<=w') (x) :
  P.put v w' (S.send f w w' x)=op v f (P.put v w x)
end OAI.NumberTheory.RFS.Square.Patch
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.Growth
namespace OAI
namespace NumberTheory
namespace RankCircuits
namespace XTR
namespace Lab
open NSA Growth Tally HX HX.Obj
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} {E:Lab C}
variable {p:G.R} {X X' Y Y' Z W:E.Ray}
namespace Reel
variable (R:Reel p)
lemma spin_flip (h:X.Integral) (i) :
  X.bend (spin G i).flip=X.bend (spin G (1-i)):=by
 (suffices q0:∀ (w:NSA.Obj.El E.Ω),Flag.rescore (X.val w) (Curve.flip (spin G i)).run (Curve.flip (spin G i)).mono (Curve.flip (spin G i)).mod (Curve.flip (spin G i)).legal=Flag.rescore (X.val w) (spin G (1 - i)).run (spin G (1 - i)).mono (spin G (1 - i)).mod (spin G (1 - i)).legal from (by have q1 := @id (∀ (w:NSA.Obj.El E.Ω),(Ray.bend X (Curve.flip (spin G i))).val w=(Ray.bend X (spin G (1 - i))).val w) q0;exact Ray.pilot_eq _ _ q1));intro w;(suffices q0:∀ (x:NSA.Obj.El (fixed ℝ)), ∀ (y:NSA.Obj.El (fixed ℝ)),(Scale.Mod G x)->(Scale.Mod G y)->(@Eq (NSA.Obj.El (fixed ℝ)) (hintCast (hfloor x)) x)->(Curve.flip (spin G i)).run x=(spin G (1 - i)).run x from (by have q1 := @Stage.Eval.x G κ C (E.V w) (X.val w) (X.val w) (stageOf (X.val w) (X.val w));have q2:=Stage.Eval.rescore q1 _ (@Curve.mono G (Curve.flip (spin G i))) (@Curve.mod G (Curve.flip (spin G i))) (@Curve.legal G (Curve.flip (spin G i)));have q3:=Stage.Eval.rescore q1 _ (@Curve.mono G (spin G (1 - i))) (@Curve.mod G (spin G (1 - i))) (@Curve.legal G (spin G (1 - i)));have q4:=Stage.usingHyp _ (Stage.Two.goal (Stage.Eval.eq_iff q2 q3)) (Stage.Two.hyp (stage_integral q1)) (h w);exact Stage.finish _ q4 q0))
 intro x _ _ _ hx
 rw [Curve.flip_run,spin_run,spin_run,← hx]
 have c:=zcut (1-i) (hfloor x)
 simp only [hintCast_sub,hintCast_one] at c ⊢
 rcases c with b|b
 · rw [if_neg (by linarith only [b]),if_pos b,neg_neg]
 · rw [if_pos (by linarith only [b]),if_neg (by linarith only [b])]
end Reel
end OAI.NumberTheory.RankCircuits.XTR.Lab
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA
open Pin21
open OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.Tropic
open OAI.NumberTheory.RankCircuits.Tropic.Steps
namespace OAI.NumberTheory.RankCircuits.XTR.Lab
open NSA Growth Tally HX HX.Obj
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} {E:Lab C}
variable {p:G.R} {X X' Y Y' Z W:E.Ray}
section Cut
variable {a b c:E.Cut}
lemma wall_compl_dim (h:IsCompl (wall p a) (wall p b)) :
  (AlmostEq p (a.dim+b.dim) 1):=by
 have i:=h.inf_eq_bot;have s:=h.sup_eq_top
 rw [← wall_inf,wall_eq_bot] at i
 rw [← wall_sup,wall_eq_top] at s
 (apply AlmostEq.absorb s i;linarith only [Cut.valuation a b])
def Ports {L:Type*} [Lattice L] (c a b:L):=c<=(c⊓a)⊔(c⊓b)
lemma ports_iff (h:Disjoint (wall p a) (wall p b)) :
  Ports (wall p c) (wall p a) (wall p b) ↔
   (AlmostEq p ((c⊓a).dim+(c⊓b).dim) c.dim):=by
 have i:(AlmostEq p (((c⊓a)⊓(c⊓b)).dim) 0) :=
  wall_eq_bot.mp (by
   apply bot_unique
   exact h (wall_mono p (inf_le_left.trans inf_le_right))
    (wall_mono p (inf_le_right.trans inf_le_right)))
 have l:=(c⊓a).valuation (c⊓b)
 rw [Ports, <- wall_inf, <- wall_inf, <- wall_sup]
 have u:wall p (c⊓a⊔c⊓b)<=wall p c :=
  wall_mono _ (sup_le inf_le_left inf_le_left)
 constructor
 · intro g;(apply AlmostEq.absorb (wall_dim (le_antisymm u g)) i;linarith only [l])
 · intro g;exact (wall_eq_of_dim u (by (apply AlmostLE.absorb (AlmostEq.le i) (AlmostEq.le (AlmostEq.symm g));linarith only [l]))).ge
end Cut
end OAI.NumberTheory.RankCircuits.XTR.Lab
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Lab
open NSA Growth Tally HX HX.Obj
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} {E:Lab C}
variable {H:Scale} {κ':HX.Sig H} {C':HX H κ'} {D:Lab C'}
variable {p:G.R} {q:H.R}
namespace Ports
variable {L:Type*} [Lattice L] {x y a b:L}
lemma symm (h:Ports x a b):Ports x b a:=by rwa [Ports,sup_comm]
lemma sup (h:Ports x a b) (k:Ports y a b):Ports (x⊔y) a b :=
 sup_le (h.trans (sup_le_sup (inf_le_inf le_sup_left le_rfl) (inf_le_inf le_sup_left le_rfl)))
  (k.trans (sup_le_sup (inf_le_inf le_sup_right le_rfl) (inf_le_inf le_sup_right le_rfl)))
lemma sup_eq (h:Ports x a b):x⊔b=(x⊓a)⊔b :=
 le_antisymm (sup_le (h.trans (sup_le_sup le_rfl inf_le_right)) le_sup_right)
  (sup_le_sup inf_le_left le_rfl)
variable [BoundedOrder L] [IsModularLattice L] (c:IsCompl a b)
include c
lemma cancel (e:x<=a):(x⊔b)⊓a=x:=by
 rw [sup_inf_assoc_of_le _ e,c.symm.inf_eq_bot,sup_bot_eq]
lemma inf_eq (h:Ports x a b):(x⊔b)⊓a=x⊓a:=by
 rw [h.sup_eq,cancel c inf_le_right]
lemma sup_inf (h:Ports x a b) (k:Ports y a b) :
  (x⊔y)⊓a=(x⊓a)⊔(y⊓a):=by
 rw [← (h.sup k).inf_eq c,
  show x⊔y⊔b=(x⊓a)⊔(y⊓a)⊔b by
   rw [sup_assoc,k.sup_eq,← sup_assoc,sup_right_comm,h.sup_eq,sup_right_comm],
  cancel c (sup_le inf_le_right inf_le_right)]
lemma inf_sup (h:Ports x a b) (k:Ports y a b) :
  (x⊓y)⊔a=(x⊔a)⊓(y⊔a):=by
 refine le_antisymm (le_inf (sup_le_sup inf_le_left le_rfl) (sup_le_sup inf_le_right le_rfl)) ?_
 rw [h.symm.sup_eq,sup_comm (x⊓b),sup_inf_assoc_of_le _ le_sup_right,
  inf_assoc,inf_comm b,k.symm.inf_eq c.symm,← inf_assoc,sup_comm a]
 exact sup_le_sup inf_le_left le_rfl
lemma inf (h:Ports x a b) (k:Ports y a b):Ports (x⊓y) a b:=by
  let z:=x⊓y
  have e:(z⊔b)⊓a<=z :=
    le_inf
      ((inf_le_inf (sup_le_sup inf_le_left le_rfl) le_rfl).trans
        ((h.inf_eq c).le.trans inf_le_left))
      ((inf_le_inf (sup_le_sup inf_le_right le_rfl) le_rfl).trans
        ((k.inf_eq c).le.trans inf_le_left))
  change z<=_
  have g:z<=z⊓a⊔b:=by
    calc
      _<=(b⊔a)⊓(z⊔b):=le_inf (by rw [c.symm.sup_eq_top];exact le_top) le_sup_left
      _<=_:=by
        rw [sup_inf_assoc_of_le _ le_sup_right,sup_comm b,inf_comm a]
        exact sup_le_sup (le_inf e inf_le_right) le_rfl
  exact (show z<=(z⊓a⊔b)⊓z from le_inf g le_rfl).trans (by
    rw [sup_inf_assoc_of_le _ inf_le_left,inf_comm b])
end Ports
end OAI.NumberTheory.RankCircuits.XTR.Lab
end
noncomputable section
namespace OAI.NumberTheory.RFS.FinSum.Bin.Respects
open Filter OAI.NumberTheory.RankCircuits Conjectures.Bsd.SeedC03.HeckeWeil.AR WC Stage.Obj
open OAI.NumberTheory.RankCircuits.Square (Stamp)
variable {D:Script} [TapeTheory] {S:FinSum D} {b:S.Bin} {e:Gate →* Gate}
 (h:b.Respects e) (s:S.menu)
variable {T:D.Bop}
include h
lemma stable_vLo (k:T.Rat):((S.slot s).act (D.rename e T)).Stable (b.vLo s) :=
 S.tie.stable_view_bop s b.fine_lo.good (k.rename h.inj)
  (λσ=>h.stable_rename_lo (k σ))
lemma stable_vHi (k:T.Rat):((S.slot s).act (D.rename e T)).Stable (b.vHi s) :=
 S.tie.stable_view_bop s b.fine_hi.good (k.rename h.inj)
  (λσ=>h.stable_rename_hi (k σ))
lemma stable_vLo_vert {F:D.R} (k:F.Rat D.n) :
  ((S.slot s).vert (Op.rename e F)).Stable (b.vLo s) :=
 h.stable_vLo s (D.rat_lift k)
lemma stable_vHi_vert {F:D.R} (k:F.Rat D.n) :
  ((S.slot s).vert (Op.rename e F)).Stable (b.vHi s) :=
 h.stable_vHi s (D.rat_lift k)
lemma honors_rename (k:T.Rat) (u):S.Honors b.H u (D.rename e T) :=
 λm hm σ _=>h.stable_rename (k σ) m hm
lemma carries_rLo (k:T.Rat) (u) :
  ((S.slot s).hot u (D.rename e T)).Carries (b.rLo s u) (b.rLo s u) :=
 (S.slot s).carries u (k.rename h.inj) (h.stable_vLo s k)
lemma carries_rHi (k:T.Rat) (u) :
  ((S.slot s).hot u (D.rename e T)).Carries (b.rHi s u) (b.rHi s u) :=
 (S.slot s).carries u (k.rename h.inj) (h.stable_vHi s k)
lemma sends_patch (k:T.Rat) (u) {L K:((S.slot s).loc u).Lat}
  (hs:((S.slot s).hot u (D.rename e T)).Sends L K) :
  (b.patchHot s s u ((S.slot s).hot u (D.rename e T))).Sends (b.ind s u L) (b.ind s u K) :=
 hs.patch _ _ (h.carries_rLo s k u) (h.carries_rHi s k u)
omit h
abbrev board:Board D S.W s.val where
 toFace:=b.spanFace s
 coat w:=(b.span s w).coat
 act T:=b.patch s s ((S.slot s).act (D.rename e T))
 act_one:=by rw [map_one,BAction.act_one,patch,Hom.patch_one]
 act_add k l:=by
  rw [map_add,(S.slot s).act_add (k.rename h.inj) (l.rename h.inj)]
  exact Hom.patch_add (h.stable_vLo s k) (h.stable_vHi s k)
   (h.stable_vLo s l) (h.stable_vHi s l)
 act_mul k l:=by
  rw [map_mul,(S.slot s).act_mul (k.rename h.inj) (l.rename h.inj)]
  exact Hom.patch_mul (h.stable_vLo s k) (h.stable_vHi s k)
   (h.stable_vLo s l) (h.stable_vHi s l)
 enf u:=b.ind s u (S.enfs b.H s u)
 enf_fin:=(b.valid.plate s).enf_fin.mono (λu=>congrArg (b.ind s u))
 hot u T:=b.patchHot s s u ((S.slot s).hot u (D.rename e T))
 sync k w w' u:=b.sync_patch s s w w' u (h.stable_vLo s k) (h.stable_vHi s k)
  ((b.valid.plate s).sync (k.rename h.inj) _ _ u)
 pow_pos u _ hd:=h.sends_patch s (D.rat_lift (D.rat_pow ..)) u
  (by rw [D.rename_pow];exact (b.valid.plate s).pow_pos u hd)
 pow_lo u d:=by
  change Tower.Hom.Sends _ _ ((b.ind s u (S.bases b.H s u)).down _)
  rw [ind,← Tower.Sub.intervalLat_down]
  exact h.sends_patch s (D.rat_lift (D.rat_pow ..)) u
   (by rw [D.rename_pow];exact (b.valid.plate s).pow_lo u d)
end FinSum.Bin.Respects
open OAI.NumberTheory.RankCircuits Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter Topology Stage.Obj WC
open OAI.NumberTheory.RankCircuits.Square (Stamp)
variable {D:Script} [TapeTheory]
namespace FinSum.Bin
variable {S:FinSum D} (b:S.Bin)
variable (s:S.menu)
lemma ev_denom (w):(S.ev s (b.a+w)).map (b.denom w)<=b.vLo s :=
 b.fine_lo.ev_sec _ _ _
lemma ev_numer (w):(S.ev s (b.a+w)).map (b.numer w)<=b.vHi s :=
 b.fine_hi.ev_sec _ _ _
def ev (w:ℝ):(OAI.NumberTheory.RFS.Stage.Obj.Hom (b.stockObj w) (b.spanObj s)) :=
 (S.ev s (b.a+w)).intervalMap _ _ _ _ (b.ev_denom s w) (b.ev_numer s w)
lemma ev_patch (w):b.ev s w=(S.ev s (b.a+w)).patch _ _ _ _ :=
 (Hom.patch_eq ..).symm
lemma integral_ev (w):(b.stock w).Integral (b.span s w) (b.ev s w) :=
 Bundle.fee_intervalMap_of_restrict _ _ _ _ _ _ _ _ _ _ _ _
  (b.valid.ready.integral_sec s b.hi (b.a+w))
variable {w:ℝ}
lemma ev_send_one {v} (hw:v<=w):(b.ev s w).comp (b.send 1 v w)=b.ev s v:=by
 rw [b.ev_patch,send,Hom.comp_patch (b.ev_denom s w) (b.ev_numer s w)
  (b.desc_one hw).denom (b.desc_one hw).numer,S.ev_send_one s (by gcongr),b.ev_patch]
lemma surj (hw:s.val.width+b.δ<=w):Function.Surjective (b.ev s w):=by
 rw [← Hom.range_eq_top]
 apply Cut.pre_injective
 have e:(S.ev s (b.a+w)).map (b.numer w)=b.vHi s :=
  b.valid.ev_sec_opt b.fine_hi b.opt_hi s (by linarith)
 rw [Cut.pre_top,ev,Hom.pre_range,e,sup_eq_right.mpr inf_le_left]
variable {b} {X Y:S.tape.Cut} {B:S.tape.Hist} {m:Move D.K S.tape.Cut}
lemma Valid.ev_sect (k:b.Valid B) (hx:b.Fine X) (w) :
  (b.ev s w).map (b.sect B X w)<=b.view s X:=by
 have h:=hx.good.pre_view s
 unfold pre at h
 rw [ev,Hom.interval_map_le,k.pre_sect hx,h]
 exact hx.cut.ev_sec ..
lemma Valid.kernel_wide (k:b.Valid B) (hx:b.Fine X) (hw:s.val.width<=w) :
  len (b.sect B X w⊓(b.ev s w).ker)=len (b.sect B X (w - s.val.width)):=by
 have e:(S.ev s (b.a+w)).map (S.tape.sec (B ++ b.H) b.lo (b.a+w))=b.vLo s :=
  k.append.ev_sec_opt b.fine_lo k.opt_lo s (by linarith)
 apply add_left_cancel (a:=len ((b.ev s w).map (b.sect B X w)))
 rw [Hom.rank,k.len_sect hx,k.len_sect hx,ev,Hom.len_interval_map,k.pre_sect hx,gap,
  inf_eq_right.mpr (e.ge.trans (Hom.map_mono _ (S.tape.sec_mono _ hx.lo _))),
  k.append.len_ev_sec hx.cut]
 have d:=k.append.len_ev_sec b.fine_lo s (b.a+w)
 rw [e] at d
 rw [d,count,count,add_sub_assoc]
 ring
variable (b) in
lemma inj (hw:w <= s.val.width):Function.Injective (b.ev s w):=by
 have h:=b.valid_nil.kernel_wide s b.fine_high le_rfl
 rw [b.sect_top,top_inf_eq,sub_self,b.valid_nil.len_sect b.fine_high,
  b.valid_nil.count_zero b.le le_rfl,len_eq_zero,Hom.ker_eq_bot] at h
 rw [← b.ev_send_one s hw]
 exact h.comp (b.inj_one hw)
lemma Valid.kernel (k:b.Valid B) (hx:b.Fine X) (w) :
    len (b.sect B X w⊓(b.ev s w).ker)=len (b.sect B X (w - s.val.width)):=by
  rcases le_total s.val.width w with hw | hw
  · exact k.kernel_wide s hx hw
  · rw [Hom.ker_eq_bot.mpr (b.inj s hw),inf_bot_eq,len_bot,k.len_sect hx,
      k.count_zero hx.lo (sub_nonpos.mpr hw)]
end FinSum.Bin
end RFS
namespace RFS.FinSum
open Filter OAI.NumberTheory.RankCircuits Conjectures.Bsd.SeedC03.HeckeWeil.AR WC
open OAI.NumberTheory.RankCircuits.Square (Stamp)
variable {D:Script} [TapeTheory]
variable (S:FinSum D) (s:S.menu) (p:Fee.Probe D)
lemma mask_guard {m:Move D.K S.tape.Cut} (h:S.Fine m.X) (u) :
  S.Mask s (S.guard S.view s m u) :=
 (Mask.view h).sup (.range (D.rat_proj _))
open NSA
lemma mask_web {ι:Type} [Finite ι] (b:(Arr D.S (fixed ι))) (thinner) :
  S.Mask s (S.web s b thinner):=by
 let:=Fintype.ofFinite ι
 rw [Cabinet.web, <- Finset.sup_univ_eq_iSup]
 apply Finset.sup_induction Mask.bot (λ _ h _=>h.sup)
 intro i _
 exact (S.mask_suffix s _).map (D.rat_lift (Op.rat_block ..))
lemma mask_probe:S.Mask s (S.probe s p) :=
 (S.mask_web ..).map p.okA.rat
variable {S} {X:S.tape.Cut}
lemma Good.resizes_view (h:S.Good X):S.Resizes s (S.view s X):=by
 intro t ht
 rw [h.res_view ht,S.tie.len_view s h,S.tie.len_view t h]
 field_simp [s.val.width_pos.ne']
lemma Good.stable_view_of_sp (h:S.Good X) (k:S.tape.Sp X)
  {T:D.Bop} (hr:T.Rat) (hp:T.Pure):((S.slot s).act T).Stable (S.view s X) :=
 S.tie.stable_view_bop s h hr λσ=>k.stable (hr σ) (hp σ)
lemma Good.len_probe_inf_view (h:S.Good X) (k:S.tape.Sp X) :
  len (S.probe s p⊓S.view s X)=len (S.view s X)*p.keep S.menu s.val :=
 S.len_probe_inf s p _ (λ _=>h.stable_view_of_sp s k) (h.resizes_view s)
lemma Good.gap_probe_view (h:S.Good X) (k:S.tape.Sp X) :
  gap (S.probe s p) (S.view s X) =
   (s.val.width*(1 - len X))*p.keep S.menu s.val:=by
 have e:=S.good_top.len_probe_inf_view s p S.tape.sp_top
 rw [S.view_top,inf_top_eq,show len (⊤ : (S.slot s).obj.Cut)=_ from S.slot_vol s] at e
 rw [gap,e,h.len_probe_inf_view s p k,S.tie.len_view s h]
 ring
variable {B:S.tape.Hist}
lemma Valid.bite_probe_le (h:S.Valid B) {m:Move D.K S.tape.Cut}
  (hf:S.Fine m.X) (k:S.tape.Sp m.X) :
  S.bite S.view B s m (S.probe s p) ≤
   S.bite S.view B s m ⊤ * p.keep S.menu s.val:=by
 have hp:=S.mask_probe s p
 refine (h.current.bite_le s hf.good hp.split hp.cal
  (λu=>(hp.inf (S.mask_guard s hf u)).cal)).trans_eq ?_
 rw [hf.good.gap_probe_view s p k,h.current.bite_top s hf.good, <- s.val.rate_mul]
 ring
lemma Valid.paid_probe_le (h:S.Valid B) (k:B.On S.tape.Sp) :
    S.paid S.view B s (S.probe s p) ≤
      S.paid S.view B s ⊤ * p.keep S.menu s.val:=by
  induction B with
  | nil=>simp
  | cons m B ih =>
    rw [S.paid_cons,S.paid_cons,add_mul]
    exact add_le_add (ih h.tail k.tail)
      (h.tail.bite_probe_le s p h.fine.head k.head)
end FinSum
namespace Area
open OAI.NumberTheory.RankCircuits Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter Topology
variable {D:Script} {S:Square D} [TapeTheory]
namespace Trial
open WC Stage.Obj
variable (T:Trial S)
def Lift (W t:ℝ) {w} (X:(S.V w).obj.Cut):Prop :=
 ∀ r,r<w-t -> ∀ ε:ℝ,0<ε →
  ∀ᶠ s in T.low W, ∃ Y,(S.ev s w).map X<=Y ∧
   (T.charged s w).Quote Y (r/s.val.a) (ε*s.val.width/s.val.a)
lemma lift_bot (W t w):T.Lift W t (⊥ : (S.V w).obj.Cut) :=
 λ _ _ _ h=>Eventually.of_forall λs =>
  ⟨⊥, by simp,((T.charged s w).quote_bot _).mono_err
    (div_nonneg (mul_nonneg h.le s.val.width_pos.le) s.val.pos.le)⟩
lemma lift_solutions (W t):T.Lift W t (T.solutions t) :=
 λ _ hr _ h=>Eventually.of_forall λs =>
  ⟨_,le_rfl,((T.ready.quote_sol s t).mono
   (div_nonpos_of_nonpos_of_nonneg (by linarith) s.val.pos.le)).mono_err
     (div_nonneg (mul_nonneg h.le s.val.width_pos.le) s.val.pos.le)⟩
lemma lift_zeroes (W w) (hw:0<=w):T.Lift W (w-T.mu) (T.zeroes w):=by
 intro r hr ε hε
 rw [sub_sub_cancel] at hr
 have he:=(needle_scaled T.showData.all W).const_mul (T.sourceDebt w)
 rw [mul_zero] at he
 filter_upwards [T.quote_zeroes W hw,
  (needle_coupon T.test.val T.showData.all W T.pnt).eventually (le_mem_nhds hr),
  he.eventually (ge_mem_nhds hε)] with s hq hc he
 refine ⟨_,le_rfl,(hq.mono ((div_le_iff₀' s.val.pos).mpr hc)).mono_err ?_⟩
 rwa [le_div_iff₀ s.val.pos, <- div_le_iff₀ s.val.width_pos,mul_div_assoc]
variable {T} {W t w:ℝ} {X Y:(S.V w).obj.Cut}
lemma Lift.down (h:T.Lift W t Y) (hle:X<=Y):T.Lift W t X:=by
 intro r hr ε hε
 filter_upwards [h r hr ε hε] with s hs
 obtain ⟨Z,hz,q⟩:=hs
 exact ⟨Z,((S.ev s w).map_mono hle).trans hz,q⟩
lemma Lift.sup (h:T.Lift W t X) (k:T.Lift W t Y):T.Lift W t (X⊔Y):=by
 intro r hr ε hε
 filter_upwards [h r hr _ (half_pos hε),k r hr _ (half_pos hε)] with s hx hy
 obtain ⟨A,ha,p⟩:=hx
 obtain ⟨B,hb,q⟩:=hy
 rw [Hom.map_sup]
 exact ⟨_,sup_le_sup ha hb,(p.sup_err q).mono_err (le_of_eq (by ring))⟩
lemma Lift.iSup {ι:Type*} [Fintype ι] {F:ι->(S.V w).obj.Cut}
    (h:∀ i,T.Lift W t (F i)):T.Lift W t (⨆ i,F i):=by
  classical
  suffices ∀ s:Finset ι,T.Lift W t (⨆ i∈s,F i) by simpa using this Finset.univ
  intro s
  induction s using Finset.induction with
  | empty=>simpa using T.lift_bot W t w
  | @insert i s _ ih =>
    rw [Finset.iSup_insert]
    exact (h i).sup ih
open OAI.NumberTheory.RankCircuits.Square (Stamp)
lemma lo_lim (T:Trial S) (W) (q) {d} (hd:0<=d) :
  Tendsto (λs:S.menu=>s.val.a*s.val.lo q d) (T.low W) (𝓝 d):=by
 have h:=((needle_ratio T.showData.all W).mul_const d).sub
  ((needle_t T.showData.all W).mul_const (Real.log q.val))
 rw [one_mul,zero_mul,sub_zero] at h
 refine h.congr (λs => ?_)
 rw [Stamp.lo,Stamp.err,min_eq_right
  (div_le_div_of_nonneg_left hd s.val.pos s.val.lt.le)]
 rw [mul_sub,mul_div_cancel₀ _ s.val.pos.ne']
 ring
lemma Lift.pow (h:T.Lift W t X) (q) {d w'} (hd:0<=d) (he:w+d=w') :
  T.Lift W t ((S.send (D.pow q d) w w').map X):=by
 subst w'
 intro r hr ε hε
 obtain ⟨z,hz,hz'⟩:=exists_between (show r-d<w-t by linarith)
 filter_upwards [h z hz' ε hε,(T.lo_lim W q hd).eventually
  (le_mem_nhds (show r-z<d by linarith))] with s hs hd'
 obtain ⟨Y,hy,p⟩:=hs
 rw [← Hom.comp_map,S.ev_send s (D.good_pow q hd) (D.wc_pow _ hd le_rfl),Hom.comp_map]
 refine ⟨_,((S.slot s).vert _).map_mono hy,
  ((T.ready.toCurrent.plate s).quote_pow p q d).mono ?_⟩
 rw [← sub_le_iff_le_add', <- sub_div]
 exact (div_le_iff₀' s.val.pos).mpr hd'
lemma Lift.pow_pair (h:T.Lift W t X) (p q) {c d w'} (hc:0<=c) (hd:0<=d)
  (he:w+d+c=w') :
  T.Lift W t ((S.send (D.pow p c*D.pow q d) w w').map X):=by
 rw [S.send_mul (D.good_pow p hc) (D.good_pow q hd)
   (D.wc_pow _ hc he.le) (D.wc_pow _ hd le_rfl),Hom.comp_map]
 exact (h.pow q hd rfl).pow p hc he
end Trial
end Area
end OAI.NumberTheory.RFS
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open OAI.NumberTheory.RankCircuits.NSA
namespace OAI.NumberTheory.RankCircuits
namespace XTR
open HX HX.Obj
open NSA Growth
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} {V:C.Obj}
variable {O W:C.Obj} {I:NSA.Obj.{0}} [G.Small I]
private lemma block_mono {A B:I->C.Obj} {f:∀ i,(HX.Hom (A i) (B i))}
  (h:∀ i,(f i).Injective)
  (ha:Legal A:=by exact byPlot _) (hb:Legal B:=by exact byPlot _) (hf:Legal f:=by exact byPlot _) :
  (Hom.block f).Injective:=by
 rw [← Hom.ker_eq_bot_iff,Hom.ker_block]
 simp [λi=>(h i).ker]
 all_goals assumption
private lemma block_epi {A B:I->C.Obj} {f:∀ i,(HX.Hom (A i) (B i))}
    (h:∀ i,(f i).Surjective)
    (ha:Legal A:=by exact byPlot _) (hb:Legal B:=by exact byPlot _) (hf:Legal f:=by exact byPlot _) :
    (Hom.block f).Surjective:=by
  rw [← Hom.range_eq_top_iff,Hom.range_block]
  simp (disch:=(first | assumption | exact byPlot _)) [λi=>(h i).range]
  all_goals assumption
namespace Stack
lemma mono (v:Stack O V) {f:(HX.Hom W V)} (h:f.Injective):Stack O W:=by
 obtain ⟨J,j,k,s,⟨e⟩⟩:=v
 obtain ⟨t,n⟩:=Sector.of_mono (e.symm.injective.comp h)
 exact ⟨J,j,k,s.sub t,n⟩
lemma epi (v:Stack O V) {f:(HX.Hom V W)} (h:f.Surjective):Stack O W:=by
 obtain ⟨J,j,k,s,⟨e⟩⟩:=v
 obtain ⟨t,n⟩:=Sector.of_epi (h.comp e.surjective)
 exact ⟨J,j,k,s.sub t,n⟩
lemma refl (O:C.Obj):Stack O O :=
 ⟨fixed Unit,inferInstance,inferInstance,.full _,⟨O.powUnit⟩⟩
lemma iso (v:Stack O V) (e:(HX.Obj.Iso V W)):Stack O W:=v.epi e.surjective
lemma sector (v:Stack O V) (s:V.Sector):Stack O s.obj :=
 (v.mono s.hi.inc_injective).epi s.proj_surjective
lemma power (v:Stack O V) (I:NSA.Obj.{0}) [ledgerD.Small I] [G.Small I] :
  Stack O ((HX.Obj.pi (λ _:I=>V))):=by
 obtain ⟨J,j,k,s,⟨e⟩⟩:=v
 have h:Stack O ((HX.Obj.pi (λ _:I=>(HX.Obj.pi (λ _:J=>O))))) :=
  ⟨(ProdObj I J),inferInstance,inferInstance,.full _,⟨O.powProd I J⟩⟩
 exact (h.mono (block_mono λ _=>s.hi.inc_injective)).epi
  (block_epi λ _=>e.surjective.comp s.proj_surjective)
lemma sectors (v:Stack O V) [ledgerD.Small I] (s:I->V.Sector)
  (hs:Legal s:=by exact byPlot _) :
  Stack O ((HX.Obj.pi (λi=>(s i).obj))) :=
 ((v.power I).mono (block_mono (λi=>(s i).hi.inc_injective)
  (legal_fun λQ _ hi=>(HX.Obj.Sub.legal_obj.map (legal_auto V Q)).app
   ((Sector.legal_hi.map (legal_auto V Q)).app (hs.map hi)))
  (legalK V)
  (legal_fun λQ _ hi=>(HX.Obj.Sub.legal_inc.map (legal_auto V Q)).app
   ((Sector.legal_hi.map (legal_auto V Q)).app (hs.map hi))))).epi
  (block_epi (λi=>(s i).proj_surjective)
   (legal_fun λQ _ hi=>(HX.Obj.Sub.legal_obj.map (legal_auto V Q)).app
    ((Sector.legal_hi.map (legal_auto V Q)).app (hs.map hi)))
   (legal_fun λQ _ hi=>(Sector.legal_obj.map (legal_auto V Q)).app (hs.map hi))
   (legal_fun λQ _ hi=>(Sector.legal_proj.map (legal_auto V Q)).app (hs.map hi)))
end Stack
end XTR
end RankCircuits
end NumberTheory
end OAI
end
noncomputable section
namespace OAI.NumberTheory.RFS.Tape
open Filter Topology Conjectures.Bsd.SeedC03.HeckeWeil.AR Stage Stage.Obj Tower
variable {D:Script} {S:Square D} (t:Tape S)
abbrev base (v):(t.vert v).Lat:=0
class HasCharts:Prop where
 exists_charts:Nonempty t.patch.Charts
variable [t.HasCharts]
def charts:t.patch.Charts:=Classical.choice HasCharts.exists_charts
variable (v:AllVPlace D.K)
def op (f:D.R):(OAI.NumberTheory.RFS.Tower.Hom (t.vert v) (t.vert v)):=t.charts.op v f
lemma op_sends {f:D.R} (hf:f.Good D.n) :
  (t.op v f).Sends (t.base v) (t.base v) :=
 t.charts.sends v hf
lemma put_mem (w x):t.put v w x∈t.base v :=
 t.charts.put_mem v w x
def inlay (w:ℝ) (x:(S.V w).obj):(t.base v).sg:=⟨t.put v w x,t.put_mem v w x⟩
@[simp] theorem inlay_val (w x) :
 (t.inlay v w x).val=t.put v w x:=rfl
lemma put_send {f:D.R} (hf:f.Good D.n) {w w'} (hw:w+f.cost D.n<=w') (x) :
  t.put v w' (S.send f w w' x)=t.op v f (t.put v w x) :=
 t.charts.action v hf hw x
lemma put_pow {s} (hs:0 <= s) {w w'} (hw:w+s<=w') (x) :
  t.put v w' (S.send (D.pow v.1 s) w w' x)=(t.vert v).roll s (t.put v w x) :=
 t.charts.roll v hs hw x
lemma put_prefix {w w'} (hw:w<=w') (x) :
  t.put v w' (S.send 1 w w' x)=t.put v w x:=by
 simpa using t.put_pow v le_rfl (by simpa using hw) x
lemma exists_win (d) :
   ∃ f:(OAI.NumberTheory.RFS.Stage.Obj.Hom ((S.V d).obj) ((t.base v).window ((t.base v).down d))),
    Function.Surjective f/\f.ker=(S.spot v.2 d).ker /\ ∀ w x,
     f (S.low v.1 d w x)=(t.base v).cls ((t.base v).down d) (t.inlay v w x):=by
 rw [show (t.base v).down d=(t.vert v).tail d by
   simpa only [zero_add] using! (Lat.tail_down (T:=t.vert v) 0 d)]
 let e:=(t.vert v).tailIso 0 d
 let f:(OAI.NumberTheory.RFS.Stage.Obj.Hom ((S.V d).obj) ((t.vert v).bar 0 d)):=t.charts.proj v d
 refine ⟨e.symm.hom.comp f,e.symm.surjective.comp (t.charts.surj v d), ?_,λw x => ?_⟩
 · rw [← show f.ker=_ from t.charts.ker v d]
   apply Stage.Obj.Cut.ext;intro x
   rw [Obj.Hom.mem_ker,Obj.Hom.mem_ker,Obj.Hom.comp_apply]
   exact map_eq_zero_iff _ e.symm.injective
 change e.symm (f _)=((t.vert v).tail 0).cls _ _
 apply e.injective
 rw [Obj.Iso.apply_symm_apply]
 unfold e
 rw [tailIso_cls]
 exact (t.charts.see v d w x).symm
def win (d):=(t.exists_win v d).choose
lemma win_surjective (d):Function.Surjective (t.win v d) :=
 (t.exists_win v d).choose_spec.1
lemma win_ker (d):(t.win v d).ker=(S.spot v.2 d).ker :=
 (t.exists_win v d).choose_spec.2.1
lemma len_win_map (d Y):len ((t.win v d).map Y)=len ((S.spot v.2 d).map Y):=by
 rw [Obj.Hom.len_map,Obj.Hom.len_map,win_ker]
lemma win_eq_win (d x y) :
  t.win v d x=t.win v d y↔S.spot v.2 d x=S.spot v.2 d y:=by
 rw [← sub_eq_zero,← map_sub,← Obj.Hom.mem_ker,win_ker,Obj.Hom.mem_ker,map_sub,sub_eq_zero]
lemma win_low (d w x) :
  t.win v d (S.low v.1 d w x)=(t.base v).cls ((t.base v).down d) (t.inlay v w x) :=
 (t.exists_win v d).choose_spec.2.2 w x
lemma win_eq (d x) :
  t.win v d x=(t.base v).cls ((t.base v).down d) (t.inlay v d x):=by
 simpa using t.win_low v d d x
lemma trim_win {a b} (h:a<=b) :
  (Lat.trim le_rfl ((t.base v).down_anti h)).comp (t.win v b) =
   (t.win v a).comp (S.low v.1 a b):=by
 apply Stage.Obj.Hom.ext;intro x
 rw [Obj.Hom.comp_apply,Obj.Hom.comp_apply,win_low,win_eq,Lat.trim_cls]
lemma exists_probe (L:(t.vert v).Lat) (w) :
  ∃ f:(OAI.NumberTheory.RFS.Stage.Obj.Hom ((S.V w).obj) ((t.base v).window L)),
   ∀ x,f x=(t.base v).cls L (t.inlay v w x):=by
 obtain ⟨d,hd⟩:=((t.base v).ev_down_le L).exists
 refine ⟨(Lat.trim le_rfl hd).comp ((t.win v d).comp (S.low v.1 d w)),λx => ?_⟩
 rw [Obj.Hom.comp_apply,Obj.Hom.comp_apply,win_low,Lat.trim_cls]
def probe (L:(t.vert v).Lat) (w):=(t.exists_probe v L w).choose
lemma probe_eq (L w x) :
  t.probe v L w x=(t.base v).cls L (t.inlay v w x) :=
 (t.exists_probe v L w).choose_spec x
lemma probe_base (d w) :
  t.probe v ((t.base v).down d) w =
   (t.win v d).comp (S.low v.1 d w):=by
 apply Stage.Obj.Hom.ext;intro x
 rw [Obj.Hom.comp_apply,win_low,probe_eq]
lemma mem_probe_ker (L w x):x∈(t.probe v L w).ker↔t.put v w x∈L:=by
 rw [Obj.Hom.mem_ker,probe_eq,Lat.cls_eq_zero,inlay_val]
lemma trim_probe {L K} (h:L<=K) (w) :
  (Lat.trim le_rfl h).comp (t.probe v L w)=t.probe v K w:=by
 apply Stage.Obj.Hom.ext;intro x
 rw [Obj.Hom.comp_apply,probe_eq,probe_eq,Lat.trim_cls]
lemma op_win {f:D.R} (hf:f.Good D.n) (d) :
  ((t.op v f).win (t.op_sends v hf) ((t.op_sends v hf).down d)).comp (t.win v d) =
   (t.win v d).comp (S.lowAct v.1 d f):=by
 apply Stage.Obj.Hom.ext;intro x
 rw [Obj.Hom.comp_apply,win_eq,Tower.Hom.win_cls,Obj.Hom.comp_apply,
  S.lowAct_eq _ _ hf le_rfl,Obj.Hom.comp_apply,win_low]
 congr 1
 exact Subtype.ext (t.put_send v hf le_rfl x).symm
lemma probe_prefix (L) {w w'} (hw:w<=w') :
  (t.probe v L w').comp (S.send 1 w w')=t.probe v L w:=by
 apply Stage.Obj.Hom.ext;intro x
 rw [Obj.Hom.comp_apply,probe_eq,probe_eq]
 congr 1
 exact Subtype.ext (t.put_prefix v hw x)
end OAI.NumberTheory.RFS.Tape
end
