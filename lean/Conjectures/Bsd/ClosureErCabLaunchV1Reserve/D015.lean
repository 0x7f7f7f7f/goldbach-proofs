import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.B010
import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D010
import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.B021
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
-- Matrix operations on spells
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX
open NSA
variable {G:Scale} {kx:Sig G} {C:HX G kx} {s:Obs G} {I J K:NSA.Obj.{0}}
namespace Spell
variable {X Y:C.Obj}
def sub {f g:Hom X Y} (p:Spell f) (q:Spell g):Spell (f-g):=
 (p.add q.neg).move (sub_eq_add_neg _ _).symm
variable [G.Small I] [G.Small J] {A:I→C.Obj} {B:J→C.Obj}
def sum {f:I→(Hom X Y)} (p: ∀i,Spell (f i)) (hp:Legal p:=by assumption):
  Spell (Hom.sum f):=
 (codiag _ _).comp (pi p (legalK Y) hp)
def copi {f: ∀i,Hom (A i) X} (p: ∀i,Spell (f i))
  (hA:Legal A:=by assumption) (hf:Legal f:=by assumption) (hp:Legal p:=by assumption):
  Spell (Hom.copi f):=
 sum (fun i=>(p i).comp (.eval ..)) (legal_fun fun W _ b=>
  ((((((((legal_comp W).app ((((Obj.legal_pi W).app (legal_auto I W)).app (plot_proof fun _=>(inferInstance:G.Small I))).app (hA W))).app ((hA W).app b)).app (legal_auto X W)).app (((((Hom.legal_eval W).app (legal_auto I W)).app (plot_proof fun _=>(inferInstance:G.Small I))).app (hA W)).app b)).app ((hf W).app b)).app ((hp W).app b)).app (((((legal_eval W).app (legal_auto I W)).app (plot_proof fun _=>(inferInstance:G.Small I))).app (hA W)).app b)))
set_option maxHeartbeats 1600000 in
theorem legal_sub:Legal (@sub G kx C):=
 legal_fun fun _ x1 h1=>plot_fun fun _ r2 x2 h2=>plot_fun fun _ r3 x3 h3=>plot_fun fun _ r4 x4 h4=>plot_fun fun _ r5 x5 h5=>plot_fun fun W r6 x6 h6=>
  (((((Knobs.Coherent.legal_hadd W).app ((Obj.legal_wire W).app (((((h1.reindex r2).reindex r3).reindex r4).reindex r5).reindex r6))).app ((Obj.legal_wire W).app ((((h2.reindex r3).reindex r4).reindex r5).reindex r6))).app (plot_val (h5.reindex r6))).app ((((Knobs.Coherent.legal_neg W).app ((Obj.legal_wire W).app (((((h1.reindex r2).reindex r3).reindex r4).reindex r5).reindex r6))).app ((Obj.legal_wire W).app ((((h2.reindex r3).reindex r4).reindex r5).reindex r6))).app (plot_val h6)))
set_option maxHeartbeats 1600000 in
theorem legal_sum:Legal (@sum G kx C):=
 legal_fun fun _ x1 h1=>plot_fun fun _ r2 x2 h2=>plot_fun fun _ r3 x3 h3=>plot_fun fun _ r4 x4 h4=>plot_fun fun _ r5 x5 h5=>plot_fun fun _ r6 x6 h6=>plot_fun fun W r7 x7 h7=>
  ((((((Knobs.Coherent.legal_comp W).app ((Obj.legal_wire W).app (((((h2.reindex r3).reindex r4).reindex r5).reindex r6).reindex r7))).app ((((Knobs.Coherent.legal_pi W).app ((((((h1.reindex r2).reindex r3).reindex r4).reindex r5).reindex r6).reindex r7)).app (plot_proof fun _=>kx.arity)).app (plot_fun fun R r _ b=>(((Obj.legal_wire W).app ((((h3.reindex r4).reindex r5).reindex r6).reindex r7)).reindex r)))).app ((Obj.legal_wire W).app ((((h3.reindex r4).reindex r5).reindex r6).reindex r7))).app ((((Knobs.legal_codiag W).app ((((((h1.reindex r2).reindex r3).reindex r4).reindex r5).reindex r6).reindex r7)).app (plot_proof fun _=>kx.arity)).app ((Obj.legal_wire W).app ((((h3.reindex r4).reindex r5).reindex r6).reindex r7)))).app ((((((Knobs.Coherent.legal_tuple W).app ((Obj.legal_wire W).app (((((h2.reindex r3).reindex r4).reindex r5).reindex r6).reindex r7))).app ((((((h1.reindex r2).reindex r3).reindex r4).reindex r5).reindex r6).reindex r7)).app (plot_proof fun _=>kx.arity)).app (plot_fun fun R r _ b=>(((Obj.legal_wire W).app ((((h3.reindex r4).reindex r5).reindex r6).reindex r7)).reindex r))).app (plot_fun fun R r _ b=>(plot_val (((h6.reindex r7).reindex r).app b)))))
set_option maxHeartbeats 1600000 in
theorem legal_copi:Legal (@copi G kx C):=
 legal_fun fun _ x1 h1=>plot_fun fun _ r2 x2 h2=>plot_fun fun _ r3 x3 h3=>plot_fun fun _ r4 x4 h4=>plot_fun fun _ r5 x5 h5=>plot_fun fun _ r6 x6 h6=>plot_fun fun _ r7 x7 h7=>plot_fun fun _ r8 x8 h8=>plot_fun fun W r9 x9 h9=>
  ((((((Knobs.Coherent.legal_comp W).app ((((Knobs.Coherent.legal_pi W).app ((((((((h1.reindex r2).reindex r3).reindex r4).reindex r5).reindex r6).reindex r7).reindex r8).reindex r9)).app (plot_proof fun _=>kx.arity)).app (plot_fun fun R r _ b=>((Obj.legal_wire R).app (((((((h4.reindex r5).reindex r6).reindex r7).reindex r8).reindex r9).reindex r).app b))))).app ((((Knobs.Coherent.legal_pi W).app ((((((((h1.reindex r2).reindex r3).reindex r4).reindex r5).reindex r6).reindex r7).reindex r8).reindex r9)).app (plot_proof fun _=>kx.arity)).app (plot_fun fun R r _ b=>(((Obj.legal_wire W).app (((((((h2.reindex r3).reindex r4).reindex r5).reindex r6).reindex r7).reindex r8).reindex r9)).reindex r)))).app ((Obj.legal_wire W).app (((((((h2.reindex r3).reindex r4).reindex r5).reindex r6).reindex r7).reindex r8).reindex r9))).app ((((Knobs.legal_codiag W).app ((((((((h1.reindex r2).reindex r3).reindex r4).reindex r5).reindex r6).reindex r7).reindex r8).reindex r9)).app (plot_proof fun _=>kx.arity)).app ((Obj.legal_wire W).app (((((((h2.reindex r3).reindex r4).reindex r5).reindex r6).reindex r7).reindex r8).reindex r9)))).app ((((((Knobs.Coherent.legal_tuple W).app ((((Knobs.Coherent.legal_pi W).app ((((((((h1.reindex r2).reindex r3).reindex r4).reindex r5).reindex r6).reindex r7).reindex r8).reindex r9)).app (plot_proof fun _=>kx.arity)).app (plot_fun fun R r _ b=>((Obj.legal_wire R).app (((((((h4.reindex r5).reindex r6).reindex r7).reindex r8).reindex r9).reindex r).app b))))).app ((((((((h1.reindex r2).reindex r3).reindex r4).reindex r5).reindex r6).reindex r7).reindex r8).reindex r9)).app (plot_proof fun _=>kx.arity)).app (plot_fun fun R r _ b=>(((Obj.legal_wire W).app (((((((h2.reindex r3).reindex r4).reindex r5).reindex r6).reindex r7).reindex r8).reindex r9)).reindex r))).app (plot_fun fun R r _ b=>(plot_val ((((((((legal_comp R).app ((((Obj.legal_pi R).app (((((((((h1.reindex r2).reindex r3).reindex r4).reindex r5).reindex r6).reindex r7).reindex r8).reindex r9).reindex r)).app (((((((h3.reindex r4).reindex r5).reindex r6).reindex r7).reindex r8).reindex r9).reindex r)).app ((((((h4.reindex r5).reindex r6).reindex r7).reindex r8).reindex r9).reindex r))).app (((((((h4.reindex r5).reindex r6).reindex r7).reindex r8).reindex r9).reindex r).app b)).app ((((((((h2.reindex r3).reindex r4).reindex r5).reindex r6).reindex r7).reindex r8).reindex r9).reindex r)).app (((((Hom.legal_eval R).app (((((((((h1.reindex r2).reindex r3).reindex r4).reindex r5).reindex r6).reindex r7).reindex r8).reindex r9).reindex r)).app (((((((h3.reindex r4).reindex r5).reindex r6).reindex r7).reindex r8).reindex r9).reindex r)).app ((((((h4.reindex r5).reindex r6).reindex r7).reindex r8).reindex r9).reindex r)).app b)).app ((((((h5.reindex r6).reindex r7).reindex r8).reindex r9).reindex r).app b)).app (((((h6.reindex r7).reindex r8).reindex r9).reindex r).app b)).app (((((legal_eval R).app (((((((((h1.reindex r2).reindex r3).reindex r4).reindex r5).reindex r6).reindex r7).reindex r8).reindex r9).reindex r)).app (((((((h3.reindex r4).reindex r5).reindex r6).reindex r7).reindex r8).reindex r9).reindex r)).app ((((((h4.reindex r5).reindex r6).reindex r7).reindex r8).reindex r9).reindex r)).app b))))))
def matrix {f: ∀j i,Hom (A i) (B j)} (p: ∀j i,Spell (f j i))
  (hA:Legal A:=by assumption) (hB:Legal B:=by assumption)
  (hf:Legal f:=by assumption) (hp:Legal p:=by assumption):
  Spell (Hom.matrix f):=
 pi (fun j=>copi (p j) hA (fun W=>(hf W).app (legal_auto j W)) (fun W=>(hp W).app (legal_auto j W)))
  hB (legal_fun fun W _ b=>((((((((((legal_copi W).app (legal_auto I W)).app (hB.map b)).app (plot_proof fun _=>(inferInstance:G.Small I))).app (hA W)).app (hf.map b)).app (hp.map b)).app (plot_proof fun _=>hA)).app (plot_proof _)).app (plot_proof _)))
def copies (X:C.Obj) (n:(fixed ℕ)) [G.Small (HFin n)]:Spell (Hom.copies X n):=
 sum (fun _=> .id X) (legalK _)
def scalar (X:C.Obj) (a:G.Integer):Spell (Hom.scalar X a):=
 (copies X a.pos).sub (copies X (Scale.Integer.pos (-a)))
set_option maxHeartbeats 1600000 in
theorem legal_matrix:Legal (@matrix G kx C):=
 legal_fun fun _ x1 h1=>plot_fun fun _ r2 x2 h2=>plot_fun fun _ r3 x3 h3=>plot_fun fun _ r4 x4 h4=>plot_fun fun _ r5 x5 h5=>plot_fun fun _ r6 x6 h6=>plot_fun fun _ r7 x7 h7=>plot_fun fun _ r8 x8 h8=>plot_fun fun _ r9 x9 h9=>plot_fun fun _ r10 x10 h10=>plot_fun fun _ r11 x11 h11=>plot_fun fun W r12 x12 h12=>
  ((((((Knobs.Coherent.legal_tuple W).app ((((Knobs.Coherent.legal_pi W).app (((((((((((h1.reindex r2).reindex r3).reindex r4).reindex r5).reindex r6).reindex r7).reindex r8).reindex r9).reindex r10).reindex r11).reindex r12)).app (plot_proof fun _=>kx.arity)).app (plot_fun fun R r _ b=>((Obj.legal_wire R).app (((((((((h5.reindex r6).reindex r7).reindex r8).reindex r9).reindex r10).reindex r11).reindex r12).reindex r).app b))))).app ((((((((((h2.reindex r3).reindex r4).reindex r5).reindex r6).reindex r7).reindex r8).reindex r9).reindex r10).reindex r11).reindex r12)).app (plot_proof fun _=>kx.arity)).app (plot_fun fun R r _ b=>((Obj.legal_wire R).app ((((((((h6.reindex r7).reindex r8).reindex r9).reindex r10).reindex r11).reindex r12).reindex r).app b)))).app (plot_fun fun R r _ b=>(plot_val ((((((((((legal_copi R).app ((((((((((((h1.reindex r2).reindex r3).reindex r4).reindex r5).reindex r6).reindex r7).reindex r8).reindex r9).reindex r10).reindex r11).reindex r12).reindex r)).app ((((((((h6.reindex r7).reindex r8).reindex r9).reindex r10).reindex r11).reindex r12).reindex r).app b)).app ((((((((((h3.reindex r4).reindex r5).reindex r6).reindex r7).reindex r8).reindex r9).reindex r10).reindex r11).reindex r12).reindex r)).app ((((((((h5.reindex r6).reindex r7).reindex r8).reindex r9).reindex r10).reindex r11).reindex r12).reindex r)).app (((((((h7.reindex r8).reindex r9).reindex r10).reindex r11).reindex r12).reindex r).app b)).app ((((((h8.reindex r9).reindex r10).reindex r11).reindex r12).reindex r).app b)).app ((((h9.reindex r10).reindex r11).reindex r12).reindex r)).app (plot_proof _)).app (plot_proof _)))))
set_option maxHeartbeats 1600000 in
theorem legal_copies:Legal (@copies G kx C):=
 legal_fun fun _ x1 h1=>plot_fun fun _ r2 x2 h2=>plot_fun fun W r3 x3 h3=>
  ((((((Knobs.Coherent.legal_comp W).app ((Obj.legal_wire W).app ((h1.reindex r2).reindex r3))).app ((((Knobs.Coherent.legal_pi W).app (plot_readType _ _ (plot_push _ _ (legal_auto empty W) (h2.reindex r3)))).app (plot_proof fun t=> @Sig.arity G kx _ (x3 t))).app (plot_fun fun R r _ b=>(((Obj.legal_wire W).app ((h1.reindex r2).reindex r3)).reindex r)))).app ((Obj.legal_wire W).app ((h1.reindex r2).reindex r3))).app ((((Knobs.legal_codiag W).app (plot_readType _ _ (plot_push _ _ (legal_auto empty W) (h2.reindex r3)))).app (plot_proof fun t=> @Sig.arity G kx _ (x3 t))).app ((Obj.legal_wire W).app ((h1.reindex r2).reindex r3)))).app ((((((Knobs.Coherent.legal_tuple W).app ((Obj.legal_wire W).app ((h1.reindex r2).reindex r3))).app (plot_readType _ _ (plot_push _ _ (legal_auto empty W) (h2.reindex r3)))).app (plot_proof fun t=> @Sig.arity G kx _ (x3 t))).app (plot_fun fun R r _ b=>(((Obj.legal_wire W).app ((h1.reindex r2).reindex r3)).reindex r))).app (plot_fun fun R r _ b=>((Knobs.Coherent.legal_id R).app ((Obj.legal_wire R).app (((h1.reindex r2).reindex r3).reindex r))))))
set_option maxHeartbeats 1600000 in
theorem legal_scalar:Legal (@scalar G kx C):=
 legal_fun fun _ x1 h1=>plot_fun fun W r2 x2 h2=>
  (((((((legal_sub W).app (h1.reindex r2)).app (h1.reindex r2)).app ((((Hom.legal_copies W).app (h1.reindex r2)).app ((Scale.Integer.legal_pos W).app h2)).app (plot_proof fun t=>(inferInstance:G.Small (HFin (Scale.Integer.pos (x2 t))))))).app ((((Hom.legal_copies W).app (h1.reindex r2)).app ((Scale.Integer.legal_pos W).app ((Scale.Integer.legal_neg W).app h2))).app (plot_proof fun t=>(inferInstance:G.Small (HFin (Scale.Integer.pos (-(x2 t)))))))).app ((((legal_copies W).app (h1.reindex r2)).app ((Scale.Integer.legal_pos W).app h2)).app (plot_proof fun t=>(inferInstance:G.Small (HFin (Scale.Integer.pos (x2 t))))))).app ((((legal_copies W).app (h1.reindex r2)).app ((Scale.Integer.legal_pos W).app ((Scale.Integer.legal_neg W).app h2))).app (plot_proof fun t=>(inferInstance:G.Small (HFin (Scale.Integer.pos (-(x2 t))))))))
def actZ {D:Scale} (h:D≤ G) (X:C.Obj) [D.Small I] [D.Small J]
  (F:D.MatZ I J):Spell (Hom.actZ h X F):=
 matrix (fun i j=>scalar X ((F i j).widen h)) (legalK X) (legalK X)
  (legal_fun fun _ _ a=>plot_fun fun W r _ b=>
   (Hom.legal_scalar.map (legal_auto X W)).app
    ((Scale.Integer.legal_widen.map (plot_proof fun _=>h)).app ((F.legal.map (a.reindex r)).app b)))
  (legal_fun fun _ _ a=>plot_fun fun W r _ b=>
   (legal_scalar.map (legal_auto X W)).app
    ((Scale.Integer.legal_widen.map (plot_proof fun _=>h)).app ((F.legal.map (a.reindex r)).app b)))
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxSize 2048 in
set_option synthInstance.maxHeartbeats 500000 in
theorem legal_actZ {D:Scale}:
  Legal (fun I J i j=> @actZ G kx C I J i j D):=
 legal_fun fun _ x1 h1=>plot_fun fun _ r2 x2 h2=>plot_fun fun _ r3 x3 h3=>plot_fun fun _ r4 x4 h4=>plot_fun fun _ r5 x5 h5=>plot_fun fun _ r6 x6 h6=>plot_fun fun _ r7 x7 h7=>plot_fun fun _ r8 x8 h8=>plot_fun fun W r9 x9 h9=>
  (((((((((((((@legal_matrix G kx C W).app (((((((h2.reindex r3).reindex r4).reindex r5).reindex r6).reindex r7).reindex r8).reindex r9)).app ((((((((h1.reindex r2).reindex r3).reindex r4).reindex r5).reindex r6).reindex r7).reindex r8).reindex r9)).app (((((h4.reindex r5).reindex r6).reindex r7).reindex r8).reindex r9)).app ((((((h3.reindex r4).reindex r5).reindex r6).reindex r7).reindex r8).reindex r9)).app (plot_fun fun R r _ b=>((((h6.reindex r7).reindex r8).reindex r9).reindex r))).app (plot_fun fun R r _ b=>((((h6.reindex r7).reindex r8).reindex r9).reindex r))).app (plot_fun fun R r _ b=>(plot_fun fun T s _ b2=>(((Hom.legal_scalar T).app (((((h6.reindex r7).reindex r8).reindex r9).reindex r).reindex s)).app (((Scale.Integer.legal_widen T).app ((((((h5.reindex r6).reindex r7).reindex r8).reindex r9).reindex r).reindex s)).app ((((((((((@Scale.MatZ.legal_entry D W).app ((((((((h1.reindex r2).reindex r3).reindex r4).reindex r5).reindex r6).reindex r7).reindex r8).reindex r9)).app (((((((h2.reindex r3).reindex r4).reindex r5).reindex r6).reindex r7).reindex r8).reindex r9)).app ((h7.reindex r8).reindex r9)).app (h8.reindex r9)).app h9).reindex r).reindex s).app (b.reindex s)).app b2)))))).app (plot_fun fun R r _ b=>(plot_fun fun T s _ b2=>(((legal_scalar T).app (((((h6.reindex r7).reindex r8).reindex r9).reindex r).reindex s)).app (((Scale.Integer.legal_widen T).app ((((((h5.reindex r6).reindex r7).reindex r8).reindex r9).reindex r).reindex s)).app ((((((((((@Scale.MatZ.legal_entry D W).app ((((((((h1.reindex r2).reindex r3).reindex r4).reindex r5).reindex r6).reindex r7).reindex r8).reindex r9)).app (((((((h2.reindex r3).reindex r4).reindex r5).reindex r6).reindex r7).reindex r8).reindex r9)).app ((h7.reindex r8).reindex r9)).app (h8.reindex r9)).app h9).reindex r).reindex s).app (b.reindex s)).app b2)))))).app (plot_proof _)).app (plot_proof _)).app (plot_proof _)).app (plot_proof _))
end Spell
end OAI.NumberTheory.RankCircuits.HX
end
end
end
section
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA
open ShelfModel Transfer Transfer.Prog
universe u v
variable {j b:Stage} {p:Prop} {G:Type u} {A:G→Type v} {I:Obj.{v}} {e:Prog.Env G}
variable {s:Sample→G} {y: ∀i,A (s i)} {x:I} {f: ∀t,A t}
private abbrev zm:= @models_empty j
private abbrev zp:= @models_push j G A I e x s y
private abbrev zt:= @rep_readType j G A e s
private abbrev zr {h:Fits G A f e I}:= @rep_read j G A f e I h s
private abbrev zf:= @Prog.fits j G A f e I s
private abbrev zd (w:I) (a:Sample→Type v):= @discharge j b p I w a
private abbrev zx (w:I) (a:Type v):= @dischargeFixed j b p I w a
private abbrev zb:=doneBase j p
private abbrev zc:=doneClose b p
private abbrev zs {C:Type u}:= @rep_std j C
private abbrev zi {C:Sample→Type v} {w: ∀i,C i}:= @Rep.reidx j I C x w
private abbrev zu (F:G→Type v) {J:Obj.{v}}:=Prog.push G F J
end
section
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Pas
open NSA Growth NSA.Pin21
open scoped Classical
set_option synthInstance.maxSize 2048 in
abbrev Paint (S:Obj.{0}):Obj:=(Arr S (fixed ℝ))
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {S:Obj.{0}} [HIdx S] [Nonempty S]
set_option synthInstance.maxSize 2048 in
def tones (f:Paint S):(fixed ℝ):=(Prog.read ((t:(a:(_:Unit)×Type)×(a.2→ℝ))×(Fintype t.1.2)) (fun ρ=>ℝ) (fun ρ=>letI:Fintype ρ.1.1.2:=ρ.2;((Finset.univ.image ρ.1.2).card:ℝ)) (zu (fun ρ=>Fintype ρ.1.2) (zu (fun ρ=>ρ.2→ℝ) (zu (fun ρ=>Type) Prog.empty S) f) HIdx.idxFin) (fixed ℝ) (zc (fun _=>zx S _ (zs Type) (fun _ h5=>zd HIdx.idxFin _ (zt (zp zm h5)) (fun r6 _ h8=>zd f _ (zt (zp (zp zm (zi h5 r6)) (zs ℝ))) (fun r9 _ h11=>zb (zf (zp (zp (zp zm (zi (zi h5 r6) r9)) h11) (zi h8 r9)) (zs ℝ))))))))
variable (G) in
def Printable (f:Paint S):=tones f≤ G.v∧ ∀i, |f i| ≤ G.v
set_option maxHeartbeats 900000 in
theorem legal_printable:Legal (@Printable G):=by
 rw [show @Printable G= fun {S} [HIdx S] (f:Paint S)=>
      tones f≤ G.v∧(Prog.readProp _ (fun ρ=> ∀i:ρ.1.1.2,(abs (ρ.1.2 i))≤ ρ.2) (zu (fun ρ=>ℝ) (zu (fun ρ=>ρ.2→ℝ) (zu (fun ρ=>Type) Prog.empty S) f) (Scale.v G)))
     by
      funext S _ f;apply propext;unfold Printable;apply and_congr_right;intro _
      generalize G.v=u
      refine (ask (ad (ad (ad start S) f) u) _).use ?_
      rintro ⟨⟨⟨_,S⟩,f⟩,u⟩
      rfl]
 refine legal_fun fun _ _ a=>plot_fun fun _ r _ b=>plot_fun fun I u _ c=>?_
 have s:=(a.reindex r).reindex u
 have d:=(legal_idxFin.map s).app (b.reindex u)
 refine (legal_and.map ?_).app ?_
 · apply legal_truth.map
   apply Lift.plot_map₂ (fun x y:ℝ=>x≤y)
   · exact plot_read _ _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (legal_auto empty I) s) c) d)
   · exact legal_auto G.v I
 · exact plot_readProp _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (legal_auto empty I) s) c) (legal_auto G.v I))
set_option synthInstance.maxSize 2048 in
def specks (f:Paint S):HFinset (fixed ℝ):=(Prog.read ((t:(a:(_:Unit)×Type)×(a.2→ℝ))×(Fintype t.1.2)) (fun ρ=>Finset ℝ) (fun ρ=>letI:Fintype ρ.1.1.2:=ρ.2;Finset.univ.image ρ.1.2) (zu (fun ρ=>Fintype ρ.1.2) (zu (fun ρ=>ρ.2→ℝ) (zu (fun ρ=>Type) Prog.empty S) f) HIdx.idxFin) (HFinset (fixed ℝ)) (zc (fun _=>zx S _ (zs Type) (fun _ h5=>zd HIdx.idxFin _ (zt (zp zm h5)) (fun r6 _ h8=>zd f _ (zt (zp (zp zm (zi h5 r6)) (zs ℝ))) (fun r9 _ h11=>zb (zf (zp (zp (zp zm (zi (zi h5 r6) r9)) h11) (zi h8 r9)) (zt (zp zm (zs ℝ))))))))))
omit [Nonempty S] in
set_option maxHeartbeats 700000 in
lemma mem_specks {f:Paint S} {x:(fixed ℝ)}:x∈ specks f↔ ∃i,f i=x:=by
 refine (ask (ad (ad (ad (ad start S) f) (HIdx.idxFin (I:=S))) x) _).use ?_
 rintro ⟨⟨⟨⟨_,S⟩,f⟩,d⟩,x⟩
 letI:=d
 simp
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 800000 in
def printGrain (f:Paint S) (hp:Printable G f):Grain G where
 points:=specks f
 light:=by
  refine ⟨?_⟩
  have eq:(HFinset.card (specks f):(fixed ℝ))= tones f:=by
   refine (ask (ad (ad (ad start S) f) (HIdx.idxFin (I:=S))) _).use ?_
   rintro ⟨⟨⟨_,S⟩,f⟩,d⟩
   rfl
  rw [eq]
  exact B35.down (B35.selfMod G) (by rw [←eq,←hnatCast_zero (α:=ℝ)];exact hnatCast_le.mpr zero_le) hp.1
 nonempty:=⟨_,mem_specks.mpr ⟨Classical.ofNonempty,rfl⟩⟩
 mod:=by
  intro x hx
  obtain ⟨i,rfl⟩:=mem_specks.mp hx
  exact Grow.trans (Grow.of_abs_le ((hp.2 i).trans (le_abs_self _))) (B35.selfMod G)
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 700000 in
theorem legal_printGrain:Legal (@printGrain G):=by
 refine legal_fun fun _ _ a=>plot_fun fun _ r _ b=>plot_fun fun _ u _ c=>
  plot_fun fun _ v _ d=>plot_fun fun I w _ e=>?_
 have s:=(((a.reindex r).reindex u).reindex v).reindex w
 have h:=((b.reindex u).reindex v).reindex w
 exact plot_read _ _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (legal_auto empty I) s)
  (d.reindex w)) ((legal_idxFin.map s).app h))
omit [HIdx S] [Nonempty S] in
def patch (f:Paint S) (t:(fixed ℝ)):Swatch S:=
 (Prog.read _ (fun ρ=>ρ.1.1.2→Bool) (fun ρ=>fun i=>Decidable.decide (ρ.1.2≤(ρ.2 i))) (zu (fun ρ=>ρ.1.2→ℝ) (zu (fun ρ=>ℝ) (zu (fun ρ=>Type) Prog.empty S) t) f) (Pas.Swatch S) (zc (fun _=>zx t _ (zs ℝ) (fun _ h5=>zx S _ (zs Type) (fun _ h7=>zd f _ (zt (zp (zp zm h7) (zs ℝ))) (fun r8 _ h10=>zb (zf (zp (zp (zp zm (zi h7 r8)) (zi h5 r8)) h10) (zt (zp (zp zm (zi h7 r8)) (zs Bool))))))))))
omit [HIdx S] [Nonempty S] in
lemma patch_eq (f:Paint S) (t:(fixed ℝ)) (i:S):
  patch f t i= std true↔t≤ f i:=by
 refine (ask (ad (ad (ad (ad start S) f) t) i) _).use ?_
 rintro ⟨⟨⟨⟨_,S⟩,f⟩,t⟩,i⟩
 simp
omit [Nonempty S] [HIdx S] in
private lemma patch_iff53 {t:(fixed ℝ)} {f:Paint S} {i:S} {A:Obj.{0}} {g:Paint A} {j:A}
  (e:f i=g j):patch f t i=patch g t j:=by
 have h:(patch f t i=std true)↔(patch g t j=std true):=by rw [patch_eq,patch_eq,e]
 generalize patch f t i=u,patch g t j=v at*
 revert h
 refine (ask (ad (ad start u) v) _).use ?_
 rintro ⟨⟨_,u⟩,v⟩ h
 cases u<;>cases v<;> simp_all
open HX HX.Obj
variable {X:C.Obj}
namespace Board
set_option synthInstance.maxSize 2048 in
def Striped (b:Board S X) (f:Paint S) (Y:X.Flag):=
 ∀t,Y.cut t=(b.mask (patch f t)).range
set_option synthInstance.maxSize 2048 in
def ink (b:Board S X) (f:Paint S) (s:Grain G) (i:s.index):X.Sub:=
 if s.weight i= s.lo then ⊤ else (b.mask (patch f (s.weight i))).range
set_option maxHeartbeats 1000000 in
theorem legal_ink:Legal (@ink G _ C):=by
 refine legal_fun fun _ _ x=>plot_fun fun _ r _ s=>plot_fun fun _ u _ y=>
  plot_fun fun _ v _ b=>plot_fun fun _ w _ f=>plot_fun fun _ m _ h=>plot_fun fun I k _ a=>?_
 have S:=(((((x.reindex r).reindex u).reindex v).reindex w).reindex m).reindex k
 have d:=((((s.reindex u).reindex v).reindex w).reindex m).reindex k
 have X:=(((y.reindex v).reindex w).reindex m).reindex k
 have M:=(((legal_mask.map X).app S).app d).app (((b.reindex w).reindex m).reindex k)
 have t:=Grain.plot_weight (h.reindex k) a
 refine plot_ite (((legal_internal_eq.map (legal_auto (fixed ℝ) I)).app t).app (Grain.legal_lo.map (h.reindex k)))
  (Sub.legal_top.map X) (((Hom.legal_range.map X).app X).app (M.app ?_))
 exact plot_read _ _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (legal_auto empty I) S) t)
  ((f.reindex m).reindex k))
omit [Nonempty S] in
private lemma inkLg (b:Board S X) (f:Paint S) (s:Grain G):Legal (b.ink f s):=
 (((((legal_ink.app (legal_all S)).app (legal_all (inferInstance:HIdx S))).app (legal_all X)).app
  (legal_all b)).app (legal_all f)).app (legal_all s)
set_option synthInstance.maxSize 2048 in
def printFlag (b:Board S X) (f:Paint S) (s:Grain G):X.Flag:=
 Obj.Flag.span s.weight (b.ink f s) Grain.weight_mod (by
  obtain ⟨i,hi⟩:=Grain.exists_weight_eq s.lo_mem
  apply top_unique
  calc ⊤ =_:=(ite_eq_left hi:b.ink f s i= ⊤).symm
   _≤_:=Sub.le_join (b.ink f s) i) s.legal_weight (inkLg b f s)
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 900000 in
theorem legal_printFlag:Legal (@printFlag G _ C):=by
 refine legal_fun fun _ _ x=>plot_fun fun _ r _ s=>plot_fun fun _ u _ y=>
  plot_fun fun _ v _ b=>plot_fun fun _ w _ f=>plot_fun fun I k _ a=>?_
 have S:=((((x.reindex r).reindex u).reindex v).reindex w).reindex k
 have d:=(((s.reindex u).reindex v).reindex w).reindex k
 have X:=((y.reindex v).reindex w).reindex k
 have M:=(((((legal_ink.map S).app d).app X).app ((b.reindex w).reindex k)).app (f.reindex k)).app a
 refine (((((((((Obj.Flag.legal_span.map X).app (Grain.plot_index a)).app (plot_proof _)).app
  (plot_proof _)).app ?_).app M).app (plot_proof _)).app (plot_proof _)).app (plot_proof _)).app (plot_proof _)
 exact plot_fun fun _ l _ t=>Grain.plot_weight (a.reindex l) t
open Classical in
set_option synthInstance.maxSize 2048 in
def stripe (b:Board S X) (f:Paint S):X.Flag:=
 if h:Printable G f then b.printFlag f (printGrain f h) else 0
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 900000 in
theorem legal_stripe:Legal (@stripe G _ C):=by
 refine legal_fun fun _ _ x=>plot_fun fun _ r _ s=>plot_fun fun _ u _ n=>
  plot_fun fun _ v _ y=>plot_fun fun _ w _ b=>plot_fun fun I k _ f=>?_
 have S:=((((x.reindex r).reindex u).reindex v).reindex w).reindex k
 have d:=(((s.reindex u).reindex v).reindex w).reindex k
 have X:=(y.reindex w).reindex k
 have M:=((((legal_printFlag.map S).app d).app X).app (b.reindex k)).app f
 have L:=((((legal_printGrain (G:=G)).map S).app d).app (((n.reindex v).reindex w).reindex k)).app f
 refine plot_dite ((((legal_printable (G:=G)).map S).app d).app f)
  (plot_fun fun _ l _ p=>(M.reindex l).app ((L.reindex l).app p)) ?_
 exact plot_fun fun _ l _ _=>Obj.Flag.legal_zero.map (X.reindex l)
section
omit [Nonempty S]
variable {b:Board S X} {ok} (hb:b.Covers ok) {f g:Paint S}
 {Y Z:X.Flag}
theorem Striped.eq (h:b.Striped f Y) (k:b.Striped f Z):Y=Z:=
 Obj.Flag.ext fun t=>(h t).trans (k t).symm
namespace Covers
include hb
lemma patch_top {t} (h: ∀i,t≤ f i):(b.mask (patch f t)).range= ⊤ :=by
 have e:patch f t= iconst _ (std true):=by
  apply arr_ext
  intro i
  rw [iconst_apply,patch_eq]
  exact h i
 rw [e,hb.mask_true]
 apply Sub.ext;intro a;simp [Hom.mem_range]
lemma patch_bot {t} (h: ∀i,f i< t):(b.mask (patch f t)).range= ⊥ :=by
 have e:patch f t= iconst _ (std false):=by
  apply arr_ext
  intro i
  rw [iconst_apply]
  have l:=not_congr (patch_eq f t i)
  have e:=l.mpr (not_le.mpr (h i))
  generalize patch f t i=a at*
  revert e
  refine (ask (ad start a) _).use ?_
  rintro ⟨_,a⟩ e
  cases a<;> simp_all
 rw [e,hb.mask_false]
 apply Sub.ext;intro a;simp [Hom.mem_range,eq_comm]
lemma patch_le {t u} (h: ∀i,t≤ f i→u≤ g i):
  (b.mask (patch f t)).range≤(b.mask (patch g u)).range:=
 hb.range_mask_le (by simpa only [patch_eq] using h)
lemma print_striped {s:Grain G} (hs: ∀i,f i∈ s):
   b.Striped f (b.printFlag f s):=by
 have hi (i:s.index):
     b.ink f s i=(b.mask (patch f (s.weight i))).range:=by
   unfold ink;split
   · next h=>exact (hb.patch_top (fun j=>h ▸ Grain.lo_le (hs j))).symm
   · rfl
 intro t
 apply eq_of_forall_ge_iff
 intro P
 rw [printFlag,Obj.Flag.cut_span_le]
 simp_rw [hi]
 constructor
 · intro h
   rcases le_or_gt t s.hi with l|r
   · obtain ⟨i,hi⟩:=Grain.exists_weight_eq (Grain.ceil_mem l)
     refine le_trans (hb.patch_le ?_) (h i (hi ▸ Grain.le_ceil l))
     rw [hi]
     exact fun j=>Grain.ceil_le (hs j)
   · rw [hb.patch_bot (fun j=>(Grain.le_hi (hs j)).trans_lt r)]
     exact bot_le
 · exact fun h i hi=>le_trans (hb.patch_le (fun _ k=>hi.trans k)) h
lemma stripe_const {a:(fixed ℝ)} {ma:G.Mod a}:
   b.Striped (iconst S a) (X.const a ma):=by
 intro t
 rw [Obj.Flag.cut_const];split<;>rename_i h
 · exact (hb.patch_top (by intro i;rw [iconst_apply];exact h)).symm
 · exact (hb.patch_bot (by intro i;rw [iconst_apply];exact lt_of_not_ge h)).symm
end Covers
namespace Striped
variable (h:b.Striped f Y)
include hb h
lemma mono (k:b.Striped g Z) (hl: ∀i,f i≤ g i):Y≤Z:=by
 intro t;rw [h t,k t];exact hb.patch_le (fun i l=>l.trans (hl i))
lemma within {l r} (hl: ∀i,l≤ f i) (hr: ∀i,f i≤r):Y.Within l r where
 low k:=(h _).trans (hb.patch_top fun i=>k.trans (hl i))
 high k:=(h _).trans (hb.patch_bot fun i=>lt_of_le_of_lt (hr i) k)
lemma box {r} (hr: ∀i, |f i| ≤r):Y.box r:=
 h.within hb (fun i=>(abs_le.mp (hr i)).1) (fun i=>(abs_le.mp (hr i)).2)
lemma on {s:Grain G} (hs: ∀i,f i∈ s):Y.On s where
 le k:=by rw [h _,h _];exact hb.patch_le (fun i=>k _ (hs i))
 full k:=(h _).trans (hb.patch_top fun i=>k _ (hs i))
 empty k:=(h _).trans (hb.patch_bot fun i=>k _ (hs i))
lemma image {P} (k:b.Striped g Z) (okP:ok P) (fit:Fits P f g) (t):
  (b.seat P).image (Y.cut t)≤Z.cut t:=by
 rw [h t,k t]
 apply hb.image_mask_le okP
 exact fun i j h=>patch_iff53 (fit i j h)
end Striped
end
variable {b:Board S X} {ok} {f:Paint S}
set_option synthInstance.maxSize 2048 in
lemma Covers.stripe (hb:b.Covers ok) (hp:Printable G f):b.Striped f (b.stripe f):=by
 rw [Board.stripe,dite_eq_left hp]
 exact hb.print_striped fun i=>mem_specks.mpr ⟨i,rfl⟩
omit [Nonempty S] in
lemma striped_focus {A:NSA.Obj} [HIdx A] (x:HP S A) (f:Paint A) (Y:X.Flag):
  (b.focus x).Striped f Y↔b.Striped (icomp f (hpGet x)) Y:=by
 unfold Striped;simp_rw [focus_mask]
 apply forall_congr';intro t
 rw [show icomp (patch f t) (hpGet x)= patch (icomp f (hpGet x)) t by apply arr_ext;intro i;rw [icomp_apply];apply patch_iff53;rw [icomp_apply]]
end Board
end OAI.NumberTheory.RankCircuits.Pas
end
end
end
section
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open Filter NSA.ShelfModel NSA.Lift
open NSA.Pin21 hiding ask im ad
open NSA.Pin25
namespace Params
variable (z:Params)
private lemma rb26 {j:Stage} {e:Hy ℕ} {E:Sample→ℕ} {P:HFinset hPrimes} {S:Sample→Finset Nat.Primes}
  (h:Rep j e E) (k:Rep j P S):Rep j (bookCore e P) (fun i=>∏ p∈ S i,p.val^E i):=by
 unfold bookCore
 exact rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h) k)
private lemma lf26 (e:Hy ℤ):Legal (fun p:HPrime=>z.fare p e):=by
 refine legal_fun fun I p h=>?_
 exact PV.div (PV.mul (legal_auto (e:Hy ℝ) I)
  (PV.log (PV.castN (Lift.plot_map (fun q:Nat.Primes=>q.val) h)))) (legal_auto (z.n:Hy ℝ) I)
set_option synthInstance.maxSize 2048 in
def credit:=z.logSize z.bookingNum
set_option synthInstance.maxSize 2048 in
theorem bookingNum_pos:0<z.bookingNum:=by
 obtain ⟨j,E,h⟩:=exists_rep_hy z.booking
 obtain ⟨r,S,k⟩:=(rep_hFinset (rep_std j Nat.Primes)).exists_rep z.primes
 exact (plt (pz _) (rb26 (h.reidx r) k)).mpr (Eventually.of_forall fun i=>
  Finset.prod_pos (fun p _=>pow_pos p.prop.pos _))
set_option synthInstance.maxSize 2048 in
theorem bookingNum_dvd (p) (hp:z.Has p):
   ∃m:(fixed ℕ),z.bookingNum= p.nat^z.booking*m:=by
 obtain ⟨j,E,P,h,u⟩:=pair_rep_hy z.booking p
 obtain ⟨r,S,k⟩:=(rep_hFinset (rep_std j Nat.Primes)).exists_rep z.primes
 have e:=h.reidx r
 have v:=u.reidx r
 refine (tr_ex _ _ _ (fun i m=>(∏q∈ S i,q.val^E (r i))=(P (r i)).val^E (r i)*m)
   (rep_std r.stage ℕ) ?_).mpr ?_
 · intro m t M b
   exact tr_eq _ _ _ _ _ _ ((rb26 e k).reidx t)
    (pm (ppow (rep_map (fun x:Nat.Primes=>x.val) (v.reidx t)) (e.reidx t)) b)
 · filter_upwards [(HFinset.rep_mem (rep_std _ Nat.Primes) k v).mp hp] with i l
   exact Finset.dvd_prod_of_mem _ l
set_option synthInstance.maxSize 2048 in
theorem credit_eq:
   z.credit=hsumOn z.primes (fun p=>z.fare p z.booking):=by
 unfold credit
 obtain ⟨j,E,N,h,v⟩:=pair_rep_hy z.booking z.n
 obtain ⟨r,S,k⟩:=(rep_hFinset (rep_std j Nat.Primes)).exists_rep z.primes
 have e:=h.reidx r
 have n:=v.reidx r
 have t:=rep_heval (rep_std _ Nat.Primes) (HMeasure.rep_count (rep_std _ Nat.Primes) k)
   (fun p=>z.fare p z.booking) (fun i p=>((E (r i):ℤ):ℝ)*Real.log p.val/(N (r i):ℝ))
   (fun p t P b=>pd (pm (phint (phnat (e.reidx t)))
    (rep_map Real.log (phnat (rep_map (fun q:Nat.Primes=>q.val) b)))) (phnat (n.reidx t)))
 apply (pd (rep_map Real.log (phnat (rb26 e k))) (phnat n)).eq_iff t |>.mpr
 apply Eventually.of_forall
 intro i
 push_cast
 rw [FMeasure.eval_count,Real.log_prod,Finset.sum_div]
 · simp_rw [Real.log_pow]<;> push_cast<;>rfl
 · intro p _;exact pow_ne_zero _ (by exact_mod_cast p.prop.ne_zero)
set_option synthInstance.maxSize 2048 in
theorem booking_load:
  z.floorWide≤((z.booking:(fixed ℤ)):(fixed ℝ))/z.n∧z.d.Mod (z.load z.booking):=by
 have w:=zero_le_one.trans z.gaps_floorWide.1.le
 have p:0≤z.floorWide*z.n:=mul_nonneg w z.on_n.1.le
 have e:z.floorWide*z.n≤z.booking∧
   (z.booking:(fixed ℝ))<z.floorWide*z.n+1:=by
  unfold booking;generalize z.floorWide=x at*;generalize z.n=n at*;revert p;refine (ask (ad (ad start x) n) _).use ?_;rintro ⟨⟨_,x⟩,n⟩ p
  exact ⟨Nat.le_ceil _,Nat.ceil_lt_add_one p⟩
 unfold load
 rw [hintCast_hnatCast]
 have l:=(le_div_iff₀ z.on_n.1).mpr e.1
 have t:1≤(z.n:Hy ℝ):=by
  have a:=z.on_n.1
  generalize z.n=n at*
  revert a;refine (ask (ad start n) _).use ?_;rintro ⟨_,n⟩ a
  change (0:ℝ)<n at a
  change (1:ℝ)≤n
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt (by exact_mod_cast a))
 have h:z.u.mid z.basic<z.d:=z.gaps_floorWide.2.2
 have m:z.d.Mod z.floorWide:=Scale.le_def.mp h.le
 refine ⟨l,B35.down (m.add z.d.mod_one) (w.trans l) ((div_le_iff₀ z.on_n.1).mpr ?_)⟩
 rw [add_mul,one_mul]
 exact e.2.le.trans (add_le_add_right t _)
set_option synthInstance.maxSize 2048 in
theorem credit_ok:
   0≤z.credit∧z.d.Mod z.credit:=by
 constructor
 · exact (z.ht_nonneg _).trans (z.ht_natMat _)
 rw [credit_eq]
 have:z.d.Light z.primes:=⟨(z.u.light_mod z.primes).mono z.gaps_d.1.le⟩
 have:=Scale.count_slim z.d z.primes
 apply heval_mod
 · exact lf26 z z.booking
 · intro p hp
   have:z.Has p:=by simpa using hp
   rw [z.fare_eq];exact z.booking_load.2.mul ((z.log_mod p this).mono z.gaps_d.1.le)
set_option synthInstance.maxSize 2048 in
abbrev bank:=z.natMat z.bookingNum
set_option synthInstance.maxSize 2048 in
theorem bank_ht:z.ht z.bank≤z.credit:=z.ht_natMat _
set_option synthInstance.maxSize 2048 in
theorem bank_cheap:z.Cheap z.bank:=by
 have h:z.price z.bank≤z.credit:=z.price_natMat _
 exact B35.down z.credit_ok.2 (z.price_nonneg _) h
set_option synthInstance.maxSize 2048 in
theorem bank_full:z.Full z.bank:=by
 apply z.full_scalar
 have p:=z.bookingNum_pos
 obtain ⟨j,K,N,h,k⟩:=pair_rep_hy z.k z.bookingNum
 apply (tr_not _ _ ((NF.rep_nn h k).eq_iff (NF.rep_fieldZero h))).mpr
 filter_upwards [(plt (pz _) k).mp p] with i l
 exact_mod_cast l.ne'
theorem natMat_mul (a b):z.natMat (a*b)=z.natMat a*z.natMat b:=by
 rw [natMat,natMat,natMat,←scalar_mul]
 congr 1
 obtain ⟨j,K,A,h,k⟩:=pair_rep_hy z.k a
 obtain ⟨r,B,l⟩:=(rep_std j ℕ).exists_rep b
 have t:=h.reidx r
 exact ((NF.rep_nn t (pm (k.reidx r) l)).eq_iff
  (NF.rep_fieldMul t (NF.rep_nn t (k.reidx r)) (NF.rep_nn t l))).mpr (Eventually.of_forall fun _=>Nat.cast_mul ..)
end Params
theorem Plates.bank_flies {plain} (z:Plates plain) [FlightPage z] (s p n) (hp:z.Has p):
  z.FliesV s p (n.twist (-z.booking)) n z.bank:=by
 obtain ⟨m,e⟩:=z.bookingNum_dvd p hp
 unfold Params.bank
 rw [e,Params.natMat_mul,←Params.powMat_ofNat]
 refine z.fliesV_mul ?_ ((z.ok_natMat m).flies ..)
 simpa only [neg_neg] using z.flies_twist_neg s p n (-z.booking)
end OAI.NumberTheory.RankCircuits.Square
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX HX.Obj Yard Curve Curve.Bundle
namespace Station
open Params Chassis Sheets Plates Trial Factory
variable (z:Station)
 {s t:Slot} {x y:(fixed ℝ)} {p:HPrime} {M N:Swatch}
variable {A:z.branch}
def Route (s:Slot) (M N:Swatch) (A:z.branch):Prop:=
 ∀p,z.Has p→z.FliesB s p (M p) (N p) A
variable {z}
theorem Route.twist (h:z.Route s M N A) (p e):
   z.Route s (M.twist p e) (N.twist p e) A:=by
 intro q hq
 rw [Swatch.twist_at,Swatch.twist_at];split
 · exact z.twist_flies (h q hq) e
 · exact h q hq
theorem OkB.route_sep (h:z.OkB A) (s:Slot):z.Route s .sep .sep A:=
 fun p _=>z.flies_sep (h.okLocal p) le_rfl (by simp [Mode.IsSep]) le_rfl s
theorem OkB.route_sep_from (h:z.OkB A) (s:Slot):z.Route s .canon .sep A:=
 fun p hp=>z.flies_from_sub (OkB.route_sep (z:=z) h s p hp) (z.under_sep s p hp)
variable (z)
private lemma nl26:z.d.Mod (z.load (-z.booking)):=by
 unfold load
 rw [hintCast_neg,neg_div]
 exact z.booking_load.2.neg
private lemma lc26 (s:Slot) (M:Swatch):Legal (fun p=>z.cost s p (M p)):=
 legal_fun fun _ _ h=>((z.legal_cost.map (legal_all s).plot).app h).app (M.legal.map h)
private lemma kg26:z.d.Mod z.K0:=B35.unif z.bound_K0.2 _
private lemma fm26 {p:HPrime} (hp:z.Has p):z.d.Mod (z.fare p z.booking):=by
 rw [z.fare_eq]
 exact z.booking_load.2.mul ((z.log_mod p hp).mono z.gaps_d.1.le)
def advance (M:Swatch):Swatch where
 atP p:=(M p).twist (-z.booking)
 legal:=legal_fun fun _ _ h=>Lift.plot_map₂ _ (M.legal.map h) (legal_all (-z.booking:Hy ℤ)).plot
theorem worn_advance (hm:z.Worn M):z.Worn (z.advance M):=
 fun p hp=>(hm p hp).twist (nl26 z)
set_option maxHeartbeats 650000 in
theorem index_advance (hs:z.Live s) (hm:z.Worn M):
   AlmostEq z.G.v (z.index s (z.advance M)-z.index s M:z.G.R).val (s.nu*z.credit):=by
 have L:=lf26 z.toParams z.booking
 have t:=Scale.count_slim z.G z.primes
 rw [Params.credit_eq,index,index,←Scale.sumOn_sub (G:=z.G) z.primes
   (lc26 z _ (z.advance M)) (lc26 z _ M)]
 · unfold hsumOn
   rw [←heval_mul _ s.nu L]
   have u (p) (hp:z.Has p):
     AlmostEq z.G.v (s.nu*z.fare p z.booking)
      ((z.cost s p ((z.advance M) p)-z.cost s p (M p):z.G.R):(fixed ℝ)):=by
    change AlmostEq _ _ (z.cost _ _ ((M p).twist (-z.booking))-z.cost s p (M p):z.G.R).val
    rw [z.cost_twist hs hp (hm p hp) (nl26 z),z.fare_neg_exp,neg_mul,mul_comm (z.fare p _)]
    have m:=((Slot.nu35 hs.mod).mul (fm26 z hp)).mono z.dg35
    rw [Scale.res_neg _,sub_neg_eq_add,add_sub_cancel_left]
    exact Scale.res_approx m
   exact (Scale.sumOn_approx (f:=fun p=>z.cost s p ((z.advance M) p)-z.cost s p (M p)) (g:=fun p=>s.nu*z.fare p z.booking) z.primes
    (legal_fun fun _ _ a=>PV.mul (legal_all s.nu).plot (L.map a)) u).symm
variable {z}
namespace Ticket
variable {i:(fixed ℕ)} (a:z.Ticket s x i) (b:z.Ticket s y i)
private theorem advance_vol:
  AlmostEq z.r.v (b.deck (z.advance (z.untwist i .canon))).vol.val
   (b.rent.val+y*s.nu+z.credit*s.nu):=by
 have hm:=z.worn_canon.untwist b.seat
 have e:=b.shift (z.worn_advance hm) hm
 rw [←base,←b.rent_add] at e
 rw [mul_comm z.credit]
 have q:=z.index_advance b.live hm
 have ys:=(b.wide.1.2.mul (Slot.nu35 b.live.mod)).mono z.dg35
 have a:z.r.Tiny (_-_):=e
 have k:=Scale.Tiny.mono q z.rG.le
 have j:=Scale.Tiny.mono (Scale.res_approx ys) z.rG.le
 change z.r.Tiny _
 convert (a.add k).sub j using 1
 simp only [Scale.R.val_sub,Scale.R.val_add]
 abel
private theorem booked_pole (hd:z.Dyad s) (ha:z.OkB A) (hc:z.CheapB A)
   (hw:AlmostLE z.sharp.v (x+z.htB A+z.credit) y):
   (a.deck (z.untwist i .canon)).Budget z.r (b.deck (z.untwist i .canon))
    ((z.ver s z.bank).comp (z.br s A)) (y*s.nu+z.K0*s.self-b.base):=by
 have cv:z.CheapB (z.vert z.bank):=by simpa using z.bank_cheap
 have cb:z.CheapB (z.booked A):=by
   change z.CheapB (z.vert z.bank*A)
   exact cv.mul hc
 rw [ver,←z.br_mul a.live cv hc]
 change (a.deck _).Budget _ _ (z.br s (z.booked A)) _
 have h:AlmostLE z.h.v ((a.deck (z.untwist i .canon)).pole (b.deck (z.untwist i .canon))
    (z.br s (z.booked A))+b.base:z.G.R).val (z.height (z.MM s x y (z.booked A))).val:=by
   rw [←a.pull_MM b cb]
   exact a.straight.pole_le b.straight _ _
 constructor
 · exact le_rfl
 have r:=z.ht_MM a.live a.wide b.wide hd ha hw
 have m:=(b.wide.1.2.mul (Slot.nu35 b.live.mod)).add ((kg26 z).mul (Slot.self35 b.live.mod))
 refine B35.move (B35.seq (B35.weaken z.on_h.2.le h) (B35.resLe z.rG.le (m.mono z.dg35) r)) ?_
 rw [Scale.R.val_add];exact le_of_eq (by abel)
theorem dyad_pole (hd:z.Dyad s) (ha:z.OkB A) (hc:z.CheapB A)
  (hw:AlmostLE z.sharp.v (x+z.htB A) y):
  (a.deck (z.untwist i .canon)).Budget z.r
    (b.deck (z.advance (z.untwist i .canon))) (z.br s A) (z.tax s):=by
 have c:z.Ticket s (y+z.credit) i:=⟨a.live,
  ⟨⟨add_nonneg b.wide.1.1 z.credit_ok.1,b.wide.1.2.add z.credit_ok.2⟩,
    b.wide.2.trans (le_add_of_nonneg_right z.credit_ok.1)⟩,a.seat⟩
 have hm:=z.worn_canon.untwist b.seat
 have g:=b.arrow_ver c (z.worn_advance hm) hm
  (show z.OK z.bank from z.ok_natMat _) (B35.le (add_le_add_right z.bank_ht _))
  (fun p hp=>z.bank_flies _ _ _ hp)
 have full:=z.ver_full a.live z.bank_cheap z.bank_full
 have left:((z.ver s z.bank).inv full).comp (z.ver s z.bank)=Hom.id _:=by
  apply Hom.ext;intro x;simp
 have h:=((g.budget le_rfl).inverse _ (by apply Hom.ext;intro x;simp) left).comp
  (a.booked_pole c hd ha hc (B35.plus hw (B35.le le_rfl)))
 rw [←Hom.comp_assoc,left,Hom.id_comp,←base,add_mul] at h
 refine h.relax (B35.combine (B35.right le_rfl b.advance_vol) b.rent_lower ?_)
 linarith only [z.tax_covers s]
end Ticket
end Station
end OAI.NumberTheory.RankCircuits.Square
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX HX.Obj Yard Curve Curve.Bundle
namespace Station
open Params Chassis Sheets Plates Trial Factory
variable (z:Station)
 {s t:Slot} {x y:(fixed ℝ)} {p:HPrime} {M N:Swatch}
open Terrace
variable {A:z.branch}
private lemma tax26 (hs:s.Mod z.u):z.r.Mod (z.tax s):=
 (B35.unif (B35.plusTwo z.bound_K0.2) _).mul ((Slot.self35 hs).mono z.ur35)
private lemma cheap26 (hx:z.u.Mod x) (hy:z.u.Mod y) (ha:z.OkB A) (w:AlmostLE z.u.v (x+z.htB A) y):
 z.CheapB A:=B35.down ((B35.ht hx hy (z.htB_nonneg A) w).mono z.gaps_d.1.le)
  (z.priceB_nonneg A) (z.priceB_le ha)
theorem slot_br_transfer (hs:z.Live s)
  {c} {M₀ N₀:Swatch}
  (h:(z.slot s x M₀).Budget z.u (z.slot s y N₀) (z.br s A) c)
  (hr:z.r.Mod c) (hm₀:z.Worn M₀) (hn₀:z.Worn N₀)
  (hm:z.Worn M) (hn:z.Worn N) (hc:z.CheapB A)
  (k:z.Route s M N A):
  (z.slot s x M).Budget z.u (z.slot s y N) (z.br s A) c:=
 z.slot_transfer hs hs h hr hm₀ hn₀ hm hn fun p hp=>
  ⟨_,z.slot_spec_br hs hp x y (hm p hp) (hn p hp) hc (k p hp)⟩
theorem slot_br_dyad (hs:s.Mod z.u) (hd:z.Dyad s)
  (hx:z.u.Mod x) (hy:z.u.Mod y) (hm:z.Worn M) (hn:z.Worn N)
  (ha:z.OkB A) (w:AlmostLE z.u.v (x+z.htB A) y) (k:z.Route s M N A):
  (z.slot s x M).Budget z.u (z.slot s y N) (z.br s A) (z.tax s):=by
 have hy' :z.u.Mod (x+z.htB A):=hx.add (B35.ht hx hy (z.htB_nonneg A) w)
 have ls:z.Live s:=z.live hs
 have hc:z.CheapB A:=cheap26 z hx hy ha w
 have ho:=z.worn_canon.untwist (seat z s)
 have h:(z.slot s x M).Budget z.u (z.slot s (x+z.htB A) N) (z.br s A) (z.tax s):=by
  apply z.slot_br_transfer ls _ (tax26 z hs) ho (z.worn_advance ho) hm hn hc k
  rw [z.slot_eq ls,z.slot_eq ls]
  refine (Ticket.dyad_pole _ _ hd ha hc ?_).coarsen (z.ur35)
  rw [widen_at z s hx,widen_at z s hy']
  rw [add_assoc];exact B35.le le_rfl
 simpa only [Hom.id_comp,add_zero] using (z.slot_width hs hy' hy hn w).comp h
private theorem via_dyad (hs:s.Mod z.u)
  (hy:z.u.Mod y) (hm:z.Worn M) (hn:z.Worn N)
  (ha:z.OkB A) (hc:z.CheapB A)
  (w:AlmostLE z.u.v (s.mu+z.htB A) y) (k:z.Route s M N A):
  (z.slot s s.mu M).Budget z.u (z.slot s y N) (z.br s A) (6*z.tax s):=by
 have ls:z.Live s:=z.live hs
 apply z.slot_br_transfer ls _ ((B35.unif (show Grow (2:Hy ℝ) 6 1 from ⟨3,by norm_num⟩) _).mul (tax26 z hs)) z.worn_canon z.worn_sep hm hn hc k
 obtain ⟨t,i,ht,tax,d⟩:=z.dyad_above_cost hs
 have lt:z.Live t:=z.live ht
 have hx:z.u.Mod s.mu:=Slot.mu35 hs
 have b:=z.slot_br_dyad ht d hx hy z.worn_canon z.worn_sep ha w (OkB.route_sep_from ha _)
 have a:=(z.slot_ev ht ls.mu hx (B35.le le_rfl)).comp (z.slot_critical hs)
 have g:=((z.slot_res lt i hy z.worn_sep).comp b).comp a
 rw [Hom.comp_id,z.res_br lt i hc,Hom.comp_assoc,z.res_ev lt i ls.mu,z.ev_self ls,Hom.comp_id] at g
 exact g.relax (B35.le (by linarith only [tax]))
theorem slot_shift_to (hs:s.Mod z.u) (ht:t.Mod z.u)
  {x' y' :(fixed ℝ)} (hx:z.u.Mod x) (hy:z.u.Mod y) (hx' :z.u.Mod x')
  (eq:AlmostEq z.u.v (x'-x) (y'-y))
  (hm:z.Worn M) (hn:z.Worn N)
  {f:Hom (z.X s) (z.X t)} {c}
  (sq: ∀e,z.Cheap (z.powMat z.q e)→
    f.comp (z.ver s (z.powMat z.q e))=(z.ver t (z.powMat z.q e)).comp f)
  (h: ∀e,z.Worn (M.twist z.q e)→z.Worn (N.twist z.q e)→
    (z.slot s x' (M.twist z.q e)).Budget z.u (z.slot t y' (N.twist z.q e)) f c):
  (z.slot s x M).Budget z.u (z.slot t y N) f c:=by
 obtain ⟨e,he⟩: ∃e,AlmostEq z.u.v (x+z.fare z.q e) x':=by
  let u:=max (x'-x) 0
  let v:=max (x-x') 0
  use z.step z.q u-(z.step z.q v:Hy ℤ)
  rw [z.fare_sub_exp]
  have a:=Scale.Tiny.mono (z.step_approx z.q_mem (show 0≤u from le_max_right ..)) z.ug35
  have b:=Scale.Tiny.mono (z.step_approx z.q_mem (show 0≤v from le_max_right ..)) z.ug35
  change z.u.Tiny _
  convert a.sub b using 1
  unfold u v
  rcases le_total x x' with h|h
  · rw [max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h)];abel
  · rw [max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h)];abel
 have m:=z.fareMod35 hx hx' he
 have de:z.d.Mod (z.load e):=by
  have a:=m
  rw [z.fare_eq] at a
  exact (B35.fareUndo z.q.log_bounds.1 a).mono z.gaps_d.1.le
 have g:=h e (hm.twist _ de) (hn.twist _ de)
 have a:=z.slot_twist hs z.q_mem hx hx' hm he
 have ey:AlmostEq z.u.v (y+z.fare z.q e) y':=by
  change z.u.Tiny _
  convert Scale.Tiny.add (G:=z.u) (x:=x+z.fare z.q e-x') (y:=(x'-x)-(y'-y)) he eq using 1
  abel
 have b:=z.slot_twist_back ht z.q_mem hy (B35.subeq ey (hy.add m)) hn ey
 have v:=b.comp (g.comp a)
 rwa [sq e (z.fee35 (m.mono z.gaps_d.1.le)),←Hom.comp_assoc,
  (z.turn_inverse (z.live ht) (m.mono z.gaps_d.1.le)).2,Hom.id_comp,zero_add,add_zero] at v
theorem slot_br (hs:s.Mod z.u)
   (hx:z.u.Mod x) (hy:z.u.Mod y) (hm:z.Worn M) (hn:z.Worn N)
   (ha:z.OkB A) (w:AlmostLE z.u.v (x+z.htB A) y) (k:z.Route s M N A):
   (z.slot s x M).Budget z.u (z.slot s y N) (z.br s A) (6*z.tax s):=by
 have hc:z.CheapB A:=cheap26 z hx hy ha w
 refine z.slot_shift_to (x' :=s.mu) (y' :=s.mu-x+y)
   hs hs hx hy (Slot.mu35 hs) (by
    rw [add_sub_cancel_right];exact B36.anti (B35.le le_rfl) (B35.le le_rfl)) hm hn ?_ ?_
 · intro e he
   exact z.br_scalar_comm (z.live hs) he hc
 · intro e hm' hn'
   exact z.via_dyad hs (((Slot.mu35 hs).sub hx).add hy) hm' hn' ha hc (B35.move w (by exact le_of_eq (by abel))) (k.twist _ _)
end Station
end OAI.NumberTheory.RankCircuits.Square
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
variable {z:Station} {s:Slot} {p:HPrime} {θ:(fixed ℝ)}
variable {X:z.C.Obj} {Y:z.H.Obj}
variable {P:RadialView X} {v:z.mat→Hom X X} {R:X.Sub→Y.Sub}
variable {E:RadialView Y} {f:(fixed ℕ)→Hom Y Y}
namespace VLModel
variable {g:Scale} {d:z.G.R} {U V:X.Sub} {i:(fixed ℕ)}
variable (h:VLModel z s p θ P v R E f)
include h
theorem fee_scaled_mono (gd:g≤z.d)
  (d0:0≤d) (dm:g.Mod (d*s.hrate z.G).val)
  (tm:g.Mod θ) (m:g.Mod (z.fare p i)) (e:HX.LeAt (Scale.eye g _) U V):
  AlmostLE g.v (d*(R U).leak (f i).range).val
   (d*(R V).leak (f i).range).val:=by
 have t:=mul_le_mul_of_nonneg_left (h.fee_lipschitz (i:=i) (m.mono gd) U V) d0
 rw [mul_sub,←mul_assoc,mul_left_comm d] at t
 have l:=gd.trans z.dg35
 have a:=(B35.resMod l m).add (B35.resMod l tm)
 have q:=Scale.R.val_le.mpr t
 rw [Scale.R.val_sub,Scale.R.val_mul _ (U.leak V),mul_comm _ (U.leak V).val] at q
 exact B35.bound (e.tiny.mul_mod (a.mul dm)) q
theorem fee_scaled_congr (gd:g≤z.d)
  (d0:0≤d) (dm:g.Mod (d*s.hrate z.G).val)
  (tm:g.Mod θ) (m:g.Mod (z.fare p i)) (e:HX.EqAt (Scale.eye g _) U V):
  AlmostEq g.v (d*(R U).leak (f i).range).val
   (d*(R V).leak (f i).range).val:=by
 exact B36.anti (h.fee_scaled_mono gd d0 dm tm m e.1) (h.fee_scaled_mono gd d0 dm tm m e.2)
theorem fee_scaled_add (gd:g≤z.d)
  (d0:0≤d) (dm:g.Mod (d*s.hrate z.G).val)
  (tm:g.Mod θ) (m:g.Mod (z.fare p i)) {j:(fixed ℕ)} (n:g.Mod (z.fare p j))
  (e:HX.EqAt (Scale.eye g _) ((v (z.powMat p i)).image U) U):
  AlmostEq g.v (d*(R U).leak (f (i+j)).range).val
   (d*(R U).leak (f i).range+d*(R U).leak (f j).range).val:=by
 rw [h.cocycle_preimage (m.mono gd) (n.mono gd),mul_add]
 have e' :HX.EqAt (Scale.eye g _) ((v (z.powMat p i)).preimage U) U:=by
  conv_rhs=>rw [←(h.bijective (i:=i) (m.mono gd)).1.preimage_image U]
  rw [Obj.Sub.eqAt_iff];intro x;rw [Hom.mem_preimage,Hom.mem_preimage]
  exact Obj.Sub.eqAt_mem e.symm
 have a:=h.fee_scaled_congr gd d0 dm tm n e'
 rw [Scale.R.val_add,Scale.R.val_add]
 exact AlmostEq.add (show AlmostEq g.v _ _ from B36.anti (B35.le le_rfl) (B35.le le_rfl)) a
private theorem iterate (gd:g≤z.d)
   (d0:0≤d) (dm:g.Mod (d*s.hrate z.G).val)
   (tm:g.Mod θ) (m:g.Mod (z.fare p i))
   (e:HX.EqAt (Scale.eye g _) ((v (z.powMat p i)).image U) U)
   (mr:g.Mod (d*P.hlR s U).val) (ml:g.Mod (d*P.hl s U).val):
   AlmostLE g.v (z.G.res (z.fare p i)*(d*P.hlR s U)).val
     (d*(R U).leak (f i).range).val∧
   AlmostLE g.v (d*(R U).leak (f i).range).val
     (z.G.res (z.fare p i)*(d*P.hl s U)).val:=by
 have c:g.Mod (z.G.res θ*(d*P.hlR s U)).val:=(B35.resMod (gd.trans z.dg35) tm).mul mr
 have c' :g.Mod (z.G.res θ*(d*P.hl s U)).val:=(B35.resMod (gd.trans z.dg35) tm).mul ml
 have gG:g≤z.G:=gd.trans z.dg35
 have fare (n:(fixed ℕ)):z.fare p (n*i:(fixed ℕ))=n*z.fare p i:=by
   unfold Params.fare
   rw [hintCast_hnatCast,hintCast_hnatCast,hnatCast_mul];ring
 have mod (n:(fixed ℕ)) (mn:g.Mod n):g.Mod (z.fare p (n*i:(fixed ℕ))):=by
   rw [fare];exact mn.mul m
 have lf:Legal f:=h.legal
 have L:Legal (fun n:Hy ℕ=>d*(R U).leak (f (n*i)).range):=by
   refine legal_fun fun I _ a=>?_
   exact (Scale.legal_mul.app (legal_all d)).map
     (((Obj.Sub.legal_leak.app (legal_all Y)).app (legal_all (R U))).map
      (((Hom.legal_range.app (legal_all Y)).app (legal_all Y)).map
       (lf.map (Lift.plot_map₂ (fun n k:ℕ=>n*k) a (legal_auto i I)))))
 refine slope_sandwich (f:=fun n=>d*(R U).leak (f (n*i)).range)
   gG c c' ?_ ?_ ?_ L
 · rw [zero_mul,h.zero,show (Hom.id Y).range= ⊤ by apply Obj.Sub.ext;intro x;simp [Hom.mem_image,Hom.mem_range]]
   simp
 · intro n mn
   have m' :z.d.Mod (z.fare p (n*i:(fixed ℕ))):=(mod n mn).mono gd
   have l:=mul_le_mul_of_nonneg_left (h.fee_lower m' U) d0
   have r:=mul_le_mul_of_nonneg_left (h.fee_upper m' U) d0
   rw [fare,Scale.res_mul (mn.mono gG) (m.mono gG)] at l r
   constructor
   · apply le_trans _ l;exact le_of_eq (by ring)
   · apply le_trans r;exact le_of_eq (by ring)
 · intro n mn
   rw [add_mul,one_mul,add_comm _ i]
   conv_rhs=>rw [add_comm]
   exact h.fee_scaled_add gd d0 dm tm m (mod n mn) e
set_option maxHeartbeats 800000 in
theorem fee_sharp_scaled (gd:g≤z.d)
  (d0:0≤d) (dm:g.Mod (d*s.hrate z.G).val)
  (tm:g.Mod θ) (m:g.Mod (z.fare p i))
  (um:g.Mod U.dim.val)
  (e:HX.LeAt (Scale.eye g _) ((v (z.powMat p i)).image U) U):
  AlmostLE g.v (d*(z.G.res (z.fare p i)*P.hl' s U)).val
   (d*(R U).leak (f i).range).val∧
  AlmostLE g.v (d*(R U).leak (f i).range).val
   (d*(z.G.res (z.fare p i)*P.hl s U)).val:=by
 have e' :=e.eq_of_approx_dim (by
  rw [(h.bijective (m.mono gd)).1.dim_image];exact B35.le le_rfl)
 have r:=h.cold.hl_le h.live.inRange U
 rw [←h.live.inRange.hrate] at r
 have ml:g.Mod (d*P.hl s U).val:=by
  have b:=mul_le_mul_of_nonneg_left r d0
  rw [←mul_assoc] at b
  have t:=Scale.R.val_le.mpr b
  rw [Scale.R.val_mul _ U.dim] at t
  exact B35.down (dm.mul um) (by simpa only [Scale.R.val_zero] using Scale.R.val_le.mpr (mul_nonneg d0 (h.cold.hl_nonneg U))) t
 have mr:g.Mod (d*P.hlR s U).val:=by
  refine B35.down ml (by simpa only [Scale.R.val_zero] using Scale.R.val_le.mpr (mul_nonneg d0 (h.cold.hlR_nonneg U)))
   (Scale.R.val_le.mpr (mul_le_mul_of_nonneg_left ?_ d0))
  rw [h.cold.hlR_eq]
  exact (sub_le_self _ (mul_nonneg (mul_nonneg (s.hrate_nonneg _) (inv_nonneg.mpr (RateGrid.N_pos _).le))
   U.dim_nonneg)).trans (h.cold.hl'_le U)
 obtain ⟨l,u⟩:=h.iterate gd d0 dm tm m e' mr ml
 rw [mul_left_comm d,mul_left_comm d _ (P.hl s U)]
 refine ⟨?_,u⟩
 rw [h.cold.hlR_eq,mul_sub,mul_sub] at l
 have a:=B35.resMod (gd.trans z.dg35) m
 have w:=RateGrid.tiny_inverse z.G (gd.trans_lt h.live.warm.2)
 have q:=((w.mul_mod dm).mul_mod um).mul_mod a
 rw [Scale.R.val_sub] at l
 refine B35.seq (B35.bound q ?_) l
 simp only [Scale.R.val_mul]<;>exact le_of_eq (by ring)
end VLModel
end OAI.NumberTheory.RankCircuits.Square
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
variable {z:Station} {s:Slot} {p:HPrime} {θ:(fixed ℝ)}
variable {X:z.C.Obj} {Y:z.H.Obj}
variable {P:RadialView X} {v:z.mat→Hom X X} {R:X.Sub→Y.Sub}
variable {E:RadialView Y} {f:(fixed ℕ)→Hom Y Y}
namespace VLModel
variable {g:Scale} {d:z.G.R} {U V:X.Sub} {i:(fixed ℕ)}
variable (h:VLModel z s p θ P v R E f)
include h
theorem fee_prefix (m:z.d.Mod (z.fare p i))
  {x:(fixed ℝ)} (ax:s.a≤x) (xb:x≤ s.b)
  (u:U≤(P x).range):
  ((z.G.res (z.fare p i)-z.G.res θ)*z.G.res x⁻¹)*U.dim≤
    (R U).leak (f i).range:=by
 have t:=h.leak_sup_eq ((h.window m).lower ax xb) u
 apply le_trans _ (le_trans t.ge (Obj.Sub.leak_anti_right _ le_sup_left))
 rw [h.leak]
 apply mul_le_mul_of_nonneg_right (le_min (le_max_left ..) _) U.dim_nonneg
 have a:=Slot.mi36 h.live.mod ax
 have t:=B35.down (h.live.mod.2.2.mul h.bounds.2.1) h.error.1 h.error.2
 rw [←Scale.res_sub (m.mono z.dg35) (t.mono z.dg35),
  ←Scale.res_mul ((m.sub t).mono z.dg35) (a.mono z.dg35)]
 have d:=(m.sub t).mul a
 exact B35.res (d.mono z.dg35) (z.on_r.2.mono (z.on_h.2.le.trans z.on_G.2.1.le))
  (B35.far d z.gaps_d.2 z.gaps.2.2.1).le
theorem fee (m:z.d.Mod (z.fare p i)) (um:z.h.Mod U.dim.val):
  AlmostLE z.h.v ((z.G.res (z.fare p i)-z.G.res θ)*P.hl' s U).val
   ((R U).leak (f i).range).val∧
  AlmostLE z.h.v ((R U).leak (f i).range).val
   ((z.G.res (z.fare p i)+z.G.res θ)*P.hl s U).val:=by
 have l:=h.fee_lower m U
 have r:=h.fee_upper m U
 refine ⟨?_,AlmostLE.of_le r⟩
 clear r
 rw [h.cold.hlR_eq,mul_sub] at l
 have t:=B35.down (h.live.mod.2.2.mul h.bounds.2.1) h.error.1 h.error.2
 have k:=z.dr35.trans z.on_h.2.le
 have a:=((B35.resMod z.dg35 m).sub (B35.resMod z.dg35 t)).mono k
 have b:=(B35.resMod z.dg35 h.live.mod.2.1).mono k
 have q:=(((RateGrid.tiny_inverse z.G z.on_G.2.1).mul_mod b).mul_mod um).mul_mod a
 have j:=Scale.R.val_le.mpr l
 rw [Scale.R.val_sub,h.live.inRange.hrate] at j
 refine B35.seq (B35.bound q ?_) (B35.le j)
 simp only [Scale.R.val_mul,Scale.R.val_sub]<;>exact le_of_eq (by ring)
theorem fee_sharp (gd:g≤z.d) (sr:g.Mod s.a⁻¹)
  (tm:g.Mod θ) (m:g.Mod (z.fare p i)) (um:g.Mod U.dim.val)
  (e:HX.LeAt (Scale.eye g _) ((v (z.powMat p i)).image U) U):
  AlmostLE g.v (z.G.res (z.fare p i)*P.hl' s U).val ((R U).leak (f i).range).val∧
  AlmostLE g.v ((R U).leak (f i).range).val (z.G.res (z.fare p i)*P.hl s U).val:=by
 simpa only [one_mul] using h.fee_sharp_scaled (d:=1) gd zero_le_one
  (by rw [one_mul,h.live.inRange.hrate];exact B35.resMod (gd.trans z.dg35) sr) tm m um e
theorem fee_stable (gd:g≤z.d) (sm:s.Mod g)
  (tm:g.Mod θ) (m:g.Mod (z.fare p i)) (um:g.Mod U.dim.val)
  (u:StableFor z P v g U):
  AlmostEq g.v ((R U).leak (f i).range).val (z.G.res (z.fare p i)*P.hl s U).val:=by
 have warm:s.Warm g z.G:=⟨sm,gd.trans_lt h.live.warm.2⟩
 have e:AlmostEq g.v (P.hl' s U).val (P.hl s U).val:=u.split.hl'_eq h.cold warm
 have t:=h.fee_sharp gd sm.2.1 tm m um (u.scalar.pow m)
 have mm:g.Mod (z.G.res (z.fare p i)).val:=B35.resMod (gd.trans z.dg35) m
 exact t.2.antisymm ((e.symm.mul_left mm).le.trans t.1)
end VLModel
end OAI.NumberTheory.RankCircuits.Square
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
namespace Tune
variable {G L:Scale} {t:Tune G L} {C:L.R} {X Y:G.R}
open Oracle Filter OAI.NumberTheory.RankCircuits.NSA.Transfer
set_option synthInstance.maxSize 2048 in
def clip (t:Tune G L) (C:L.R) (X:G.R):=
 L.res (min C.val (X/t.unit).val)
set_option synthInstance.maxSize 2048 in
theorem clip_approx (h:0≤X):
  (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (L.v) (min C.val (X/t.unit).val) ((t.clip C X).val)):=
 Scale.res_approx (by
  have p:0≤(X/t.unit).val:=by
    rw [←Scale.R.val_zero (G:=G),Scale.R.val_le]
    exact div_nonneg h t.pos.le
  rcases le_total C.val (X/t.unit).val with e|e
  · rw [min_eq_left e]
    exact C.mod
  · rw [min_eq_right e]
    exact Grow.trans (Grow.of_abs_le (by rw [abs_of_nonneg p,abs_of_nonneg (p.trans e)];exact e)) C.mod)
set_option synthInstance.maxSize 2048 in
theorem clip_le (h:0≤X):
  (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (L.v) ((t.clip C X).val) ((X/t.unit).val)):=by
 exact AlmostLE.trans (AlmostEq.le (AlmostEq.symm (clip_approx (C:=C) (t:=t) h))) (AlmostLE.of_le (min_le_right ..))
set_option synthInstance.maxSize 2048 in
theorem clip_mono (h:0≤X) (e:X≤Y):t.clip C X≤ t.clip C Y:=by
 have:X/t.unit≤Y/t.unit:=by gcongr;exact t.pos.le
 apply Scale.R.le_iff.mpr
 exact AlmostLE.trans (AlmostEq.le (AlmostEq.symm (clip_approx (C:=C) (t:=t) h)))
  ((AlmostLE.of_le (min_le_min le_rfl (Scale.R.val_le.mpr this))).trans
   (AlmostEq.le (clip_approx (C:=C) (t:=t) (h.trans e))))
set_option synthInstance.maxSize 2048 in
theorem clip_le_of (h:0≤X) {x} (w:t.Span X x):t.clip C X≤x:=by
 unfold Span at w
 exact Scale.R.le_iff.mpr (AlmostLE.trans (clip_le (t:=t) (C:=C) h) (AlmostEq.le w))
set_option synthInstance.maxSize 2048 in
theorem clip_span (h:0≤X) (k:t.clip C X<C):t.Span X (t.clip C X):=by
 unfold Span
 have a:=clip_approx (C:=C) (t:=t) h
 rcases le_total (X/t.unit).val C.val with e|e
 · rwa [min_eq_right e] at a
 · rw [min_eq_left e] at a
   exact (k.ne (Scale.R.eq_iff.mpr (AlmostEq.symm a))).elim
set_option synthInstance.maxSize 2048 in
private theorem pair {r s:Read} {S:Site} {x:L.R}
   (hr:Safe S L r) (hs:Safe S L s)
   (h:(OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (L.v) (max (master.eval r) (master.eval s)) (x.val))):
   Offers S (either (Oracle.single r) (Oracle.single s)) x:=by
 constructor
 · simp [mem_either,hr,hs]
 · simp only [mem_either,Oracle.mem_single]
   rintro _ (rfl|rfl)
   · exact (AlmostLE.of_le (le_max_left ..)).trans (AlmostEq.le h)
   · exact (AlmostLE.of_le (le_max_right ..)).trans (AlmostEq.le h)
 · rcases le_total (master.eval r) (master.eval s) with k|k
   · rw [max_eq_right k] at h
     exact ⟨s,by simp [mem_either],h⟩
   · rw [max_eq_left k] at h
     exact ⟨r,by simp [mem_either],h⟩
private theorem norm78 (t:Tune G L) {x:fixed ℝ} {y:G.R}
  (e:AlmostEq G.v x y.val):
  AlmostEq G.v (x/t.unit.val) ((y/t.unit).val):=by
 rw [Scale.R.val_div]
 change G.Tiny (x/t.unit.val-y.val/t.unit.val)
 rw [←sub_div,div_eq_mul_inv]
 exact Scale.Tiny.mul_mod e (show G.Mod t.unit.val⁻¹ from (t.unit⁻¹).mod)
set_option maxHeartbeats 950000 in
private theorem internal78 {I:NSA.Obj} (b:Arr I (fixed ℝ)) (r:Arr I Read)
  (a:fixed ℝ):
  IsInternal (fun i=>either (Oracle.single (iconst _ (-b i)))
   (Oracle.single (-(a•(r i))))):=by
 have co:IsInternal (fun x:fixed ℝ=>iconst Worlds x):=
  fixed_internal (fun j=>rep_std j ℝ) Oracle.rep_read _ (fun x _=>x)
   (fun h=>rep_iconst (rep_std _ Oracle.World) (rep_std _ ℝ) h)
 have hc:IsInternal (fun i=>Oracle.single (iconst _ (-b i))):=by
  simpa only [Arr.neg_apply] using
   (Oracle.single_internal.comp (co.comp (isInternal_arr (-b))))
 have sm:=Oracle.binary_internal (fun j=>rep_std j ℝ) Oracle.rep_read Oracle.rep_read
  (fun x f=>x•f) (fun x f=>x•f)
  (fun h k=>rep_arrLift (rep_std _ Oracle.World) (fun x y:ℝ=>x*y)
   (rep_iconst (rep_std _ Oracle.World) (rep_std _ ℝ) h) k)
  (iconst I (-a)) r
 have hd:IsInternal (fun i=>Oracle.single (-(a•(r i)))):=by
  simpa only [iconst_apply,neg_smul] using Oracle.single_internal.comp sm
 obtain ⟨c,hc⟩:=hc
 obtain ⟨d,hd⟩:=hd
 have e:(fun i=>either (Oracle.single (iconst _ (-b i)))
   (Oracle.single (-(a•(r i)))))=(fun i=>either (c i) (d i)):=by
  funext i
  exact congrArg₂ either (congrFun hc i) (congrFun hd i)
 exact e.symm ▸ Oracle.either_internal c d
set_option maxHeartbeats 1400000 in
set_option synthInstance.maxSize 2048 in
theorem penalty_clip (low:Low L) (thin:Thin G.v)
   {I:NSA.Obj} {F:I→G.R} {c:I→L.R}
   (read:Readout F (fun _ x=>0≤x)) (nn: ∀i,0≤ F i) (g:Global c):
   Penalty (fun i=>t.clip (c i) (F i)):=by
 obtain ⟨r,hr,S⟩:=read
 obtain ⟨b,hb⟩:=g
 refine Reward.of_menus ⟨_,S⟩ (fun i=>either (Oracle.single (iconst _ (-b i)))
   (Oracle.single (-(t.unit.val⁻¹•(r i))))) (fun i=> ?_) (internal78 b r _)
 apply pair
 · exact ⟨fun _ _ _=>by
     rw [Observer.eval_const]
     have a:L.Tiny (b i-(c i).val):=hb i
     have y:=a.mod.add (c i).mod
     rw [sub_add_cancel] at y
     exact low.guarded y.neg,
     fun n=>(n low).elim⟩
 · refine ⟨fun _ ω k=> ?_,fun n=>(n low).elim⟩
   obtain ⟨m,h⟩:=k i
   rw [Observer.eval_neg,Observer.eval_smul,←div_eq_inv_mul]
   have:0≤ G.res (ω.eval (r i))/t.unit:=div_nonneg h t.pos.le
   have a:=norm78 t (Scale.res_approx m)
   have p:0≤(G.res (ω.eval (r i))/t.unit).val:=by
     rw [←Scale.R.val_zero (G:=G),Scale.R.val_le]
     exact this
   have q:=AlmostLE.trans (AlmostLE.of_le p) (AlmostEq.le (AlmostEq.symm a))
   have tiny:G.Tiny (max (0- ω.eval (r i)/t.unit.val) 0):=q
   rw [zero_sub] at tiny
   have y:G.Mod (-(ω.eval (r i)/t.unit.val)):=by
     rw [div_eq_mul_inv]
     exact (m.mul (show G.Mod t.unit.val⁻¹ from (t.unit⁻¹).mod)).neg
   refine ⟨gap_of_base thin y, ?_⟩
   have u:=(low.guarded (tiny.mono t.le).mod).2
   rw [max_eq_left (le_max_right _ _)] at u
   exact u
 · rw [Observer.eval_const,Observer.eval_neg,Observer.eval_smul,←div_eq_inv_mul,
      Scale.R.val_neg]
   have q:G.Tiny (master.eval (r i)/t.unit.val-(F i/t.unit).val):=
     norm78 t (hr i)
   have e:=AlmostEq.min (hb i) (q.mono t.le)
   have v:=AlmostEq.neg (AlmostEq.trans e (clip_approx (t:=t) (C:=c i) (nn i)))
   rcases le_total (b i) (master.eval (r i)/t.unit.val) with h|h
   · rw [min_eq_left h] at v
     rw [max_eq_left (neg_le_neg h)]
     exact v
   · rw [min_eq_right h] at v
     rw [max_eq_right (neg_le_neg h)]
     exact v
end Tune
end OAI.NumberTheory.EllipticRank.Low
end
end
end
section
section
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Prism
open Assembly Pas NSA ScaleSeq Growth
open NSA.Pin21 NSA.ShelfModel NSA.HMeasure Filter
open Igneous (pencilWidth pencilWidthN shearBase)
abbrev lane:Obj:=(ProdObj (HFin pencilWidthN) (fixed Bool))
abbrev comb:(fixed ℕ):=QN 400000
instance:Nonempty lane:=by
 have h:=QN_pos 1000000000
 revert h
 refine (ask (ad start (QN 1000000000)) _).use ?_
 rintro ⟨_,n⟩ h
 exact ⟨⟨⟨0,h⟩,false⟩⟩
def eSig (d:Recipe) (q:Strip) (b:Bool):ℝ:=
 if d.rank then 1 else q.σ*(if b then-1 else 1)
def jitterU:Paint lane:=
 (Prog.read _ (fun ρ=>((Fin ρ.1.2)×Bool)→ℝ) (fun ρ=>fun i=>Prism.jitter ρ.2 i.1) (Prog.push _ (fun ρ=>ℕ) _ (Prog.push Unit (fun ρ=>ℕ) _ Prog.empty (ScaleSeq.QN 1000000000)) (ScaleSeq.QN 400000)) (Pas.Paint Prism.lane) (doneClose _ _ (fun j0=>dischargeFixed _ _ _ (ScaleSeq.QN 400000) _ (rep_std _ ℕ) (fun y1 h2=>dischargeFixed _ _ _ (ScaleSeq.QN 1000000000) _ (rep_std _ ℕ) (fun y3 h4=>doneBase _ _ (Prog.fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h4) h2) (rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h4))) (rep_std _ Bool)))) (rep_std _ ℝ)))))))))
def color (d:Recipe) (q:Strip):Paint lane:=
 (Prog.read _ (fun ρ=>((Fin ρ.2)×Bool)→ℝ) (fun ρ=>fun i=>Prism.eSig d q i.2) (Prog.push Unit (fun ρ=>ℕ) _ Prog.empty (ScaleSeq.QN 1000000000)) (Pas.Paint Prism.lane) (doneClose _ _ (fun j2=>dischargeFixed _ _ _ (ScaleSeq.QN 1000000000) _ (rep_std _ ℕ) (fun y3 h4=>doneBase _ _ (Prog.fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h4) (rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h4))) (rep_std _ Bool)))) (rep_std _ ℝ))))))))
lemma teethP:(Prog.readProp _ (fun ρ=>Prism.Teeth ρ.1.2 ρ.2) (Prog.push _ (fun ρ=>ℕ) _ (Prog.push Unit (fun ρ=>ℕ) _ Prog.empty (ScaleSeq.QN 1000000000)) (ScaleSeq.QN 400000))):=by
 obtain ⟨w,h⟩:=QN_dvd (show 400000≤1000000000 by decide)
 have p:=QN_pos 1000000000
 obtain ⟨j,n,r,e,k⟩:=pair_rep_hy (QN 1000000000) (QN 400000)
 obtain ⟨u,T,t⟩:=(rep_std j ℕ).exists_rep w
 have N:=e.reidx u
 have R:=k.reidx u
 refine (tr_readProp _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty N) R)).mpr ?_
 filter_upwards [((plt (pz _) N).mp p),(N.eq_iff (pm R t)).mp h] with i a b
 exact ⟨a,T i,b⟩
lemma eSig_sign (d:Recipe) (q:Strip) (b):
  eSig d q b=1∨eSig d q b= -1:=by
 unfold eSig;cases d.rank<;>cases b<;>rcases q.sign with h|h<;> simp [h]
variable (d:Recipe) (q:Strip)
lemma color_eq (i):color d q i= if d.rank then 1 else
   std q.σ*(if isnd i= std true then-1 else 1):=by
 cases hr:d.rank
 · rw [if_neg (by decide)]
   split
   · rename_i h
     revert h
     refine (ask (ad (ad start pencilWidthN) i) _).use ?_
     rintro ⟨⟨_,n⟩,⟨i,b⟩⟩ h
     change eSig d q b=q.σ* -1
     change b=true at h
     simp [eSig,h,hr]
   · rename_i h
     revert h
     refine (ask (ad (ad start pencilWidthN) i) _).use ?_
     rintro ⟨⟨_,n⟩,⟨i,b⟩⟩ h
     change eSig d q b=q.σ*1
     change b≠true at h
     simp [eSig,h,hr]
 · rw [if_pos rfl]
   refine (ask (ad (ad start pencilWidthN) i) _).use ?_
   rintro ⟨⟨_,n⟩,⟨i,b⟩⟩
   change eSig d q b=1
   simp [eSig,hr]
lemma color_sign (i):color d q i=1∨color d q i= -1:=by
 refine (ask (ad (ad start pencilWidthN) i) _).use ?_
 rintro ⟨⟨_,n⟩,⟨i,b⟩⟩
 exact eSig_sign d q b
section
private theorem samples51:∃ (j:Stage) (n r:Sample→ℕ),Rep j pencilWidthN n∧Rep j comb r∧
  ∀i,Teeth (n i) (r i):=by
 obtain ⟨j,n,r,h,k⟩:=pair_rep_hy pencilWidthN comb
 have a:Tr j _ (fun i=>Teeth (n i) (r i)):=
  tr_readProp _ (fun t:((_:(_:Unit)× ℕ)× ℕ)=>Teeth t.1.2 t.2) _ _
   (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h) k)
 obtain ⟨p,_,u⟩:=reindex_of_eventually (a.mp teethP)
 exact ⟨p.stage,_,_,h.reidx p,k.reidx p,u⟩
variable {j:Stage} {n r:Sample→ℕ} (h:Rep j pencilWidthN n) (k:Rep j comb r)
private lemma rows51 (h:Rep j pencilWidthN n):Rep j lane (fun i=>Fin (n i)×Bool):=
 rep_prod (rep_hfin h) (rep_std _ _)
private lemma jit51 (h:Rep j pencilWidthN n) (k:Rep j comb r):
  Rep j jitterU (fun i (x:Fin (n i)×Bool)=>jitter (r i) x.1):=
 rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h) k)
private lemma col51 (h:Rep j pencilWidthN n):
  Rep j (color d q) (fun i (x:Fin (n i)×Bool)=>eSig d q x.2):=
 rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h)
private lemma all51 (h:Rep j pencilWidthN n):
  Rep j (HFinset.univ lane) (fun i=>(Finset.univ:Finset (Fin (n i)×Bool))):=by
 convert HFinset.rep_allS (rows51 h) (inferInstance:HFinite lane).out (fun _=>inferInstance) using 1
 all_goals try rfl
 all_goals try apply heq_of_eq
 funext i
 exact congrArg (@Finset.univ (Fin (n i)×Bool)) (Subsingleton.elim ..)
private lemma uniform51 (h:Rep j pencilWidthN n) (u:∀i,0<n i) (f:lane→Hy ℝ)
  (F:∀ i,Fin (n i)×Bool→ℝ)
  (a:∀ (x:lane) (s:Reidx j) (v:∀i,Fin (n (s i))×Bool),Rep s.stage x v→
    Rep s.stage (f x) (fun i=>F (s i) (v i))):
  Rep j (hexpect (HDist.unif lane) f) (fun i=>(∑x,F i x)/(n i*2:ℝ)):=by
 have e (i):(Finset.univ:Finset (Fin (n i)×Bool)).Nonempty:=
  ⟨⟨⟨0,u i⟩,false⟩,Finset.mem_univ _⟩
 have m:=HDist.rep_uniform (rows51 h) (all51 h) (show ∃x,x∈HFinset.univ lane from
  ⟨Classical.ofNonempty,HFinset.mem_univ _⟩) e
 have b:=rep_heval (rows51 h) (HDist.rep_measure (rows51 h) m) f F a
 have g (i):(FProb.uniform Finset.univ (e i)).toFMeasure.eval (F i)=
    (∑x,F i x)/(n i*2:ℝ):=by
  rw [FProb.eval_uniform]
  simp
 simp_rw [g] at b
 exact b
end
lemma u_abs (i):|jitterU i| ≤1:=by
 obtain ⟨j,n,r,h,k,t⟩:=samples51
 obtain ⟨s,v,u⟩:=(rows51 h).exists_rep i
 have e:=rep_ieval ((rows51 h).reidx s) (rep_std _ _) ((jit51 h k).reidx s) u
 rw [abs_le]
 exact ⟨(ple (pn (po _)) e).mpr (Eventually.of_forall fun l=>(abs_le.mp
  ((t (s l)).jitter_abs (v l).1)).1),(ple e (po _)).mpr (Eventually.of_forall fun l=>(abs_le.mp
  ((t (s l)).jitter_abs (v l).1)).2)⟩
lemma u_mean_zero:hexpect (HDist.unif lane) (fun i=>jitterU i)=0:=by
 obtain ⟨j,n,r,h,k,t⟩:=samples51
 have e:=uniform51 h (fun i=>(t i).1) (fun x=>jitterU x) (fun i x=>jitter (r i) x.1)
  (fun _ s _ w=>rep_ieval ((rows51 h).reidx s) (rep_std _ _) ((jit51 h k).reidx s) w)
 refine (e.eq_iff (pz j)).mpr (Eventually.of_forall ?_)
 intro i
 rw [Fintype.sum_prod_type_right]
 simp [(t i).jitter_sum]
lemma u_color_zero:hexpect (HDist.unif lane) (fun i=>jitterU i*color d q i)=0:=by
 obtain ⟨j,n,r,h,k,t⟩:=samples51
 have e:=uniform51 h (fun i=>(t i).1) (fun x=>jitterU x*color d q x)
  (fun i x=>jitter (r i) x.1*eSig d q x.2)
  (fun _ s _ w=>pm (rep_ieval ((rows51 h).reidx s) (rep_std _ _) ((jit51 h k).reidx s) w)
   (rep_ieval ((rows51 h).reidx s) (rep_std _ _) ((col51 d q h).reidx s) w))
 refine (e.eq_iff (pz j)).mpr (Eventually.of_forall ?_)
 intro i
 rw [Fintype.sum_prod_type_right]
 simp [←Finset.sum_mul,(t i).jitter_sum]
lemma u_mean_sq:
  hexpect (HDist.unif lane) (fun i=>jitterU i^2)=(1-(1/(comb:Hy ℝ))^2)/3:=by
 obtain ⟨j,n,r,h,k,t⟩:=samples51
 have e:=uniform51 h (fun i=>(t i).1) (fun x=>jitterU x^2) (fun i x=>jitter (r i) x.1^2)
  (fun _ s _ w=>pnp 2 (rep_ieval ((rows51 h).reidx s) (rep_std _ _) ((jit51 h k).reidx s) w))
 refine (e.eq_iff (pd (ps (po j) (pnp 2 (pd (po j) (phnat k)))) (rep_std _ (3:ℝ)))).mpr
  (Eventually.of_forall ?_)
 intro i
 rw [Fintype.sum_prod_type_right]
 have p:=(t i).1
 simp only [(t i).jitter_sq,Finset.sum_const,Finset.card_univ,Fintype.card_bool,nsmul_eq_mul,Nat.cast_ofNat]
 rw [div_eq_iff (by positivity)]
 ring
def δ:ℝ:=1/((d.N:ℝ)*√q.s)
def rampAmt (j:ℕ):ℝ:=δ d q*(2*j*q.C/d.N)
lemma δ_pos:0< δ d q:=by
 exact one_div_pos.mpr (mul_pos (zero_lt_one.trans_le d.casts) (Real.sqrt_pos.mpr q.s_pos))
lemma rampAmt_nn (j:ℕ):0≤rampAmt d q j:=by
 exact mul_nonneg (δ_pos d q).le (div_nonneg
  (mul_nonneg (by positivity) q.clip.le) (Nat.cast_nonneg _))
lemma rampAmt_le {j:ℕ} (hj:j≤d.N):
  rampAmt d q j≤ δ d q*(2*q.C):=by
 have:(j:ℝ)≤d.N:=by exact_mod_cast hj
 refine mul_le_mul_of_nonneg_left ((div_le_iff₀ (zero_lt_one.trans_le d.casts)).mpr ?_) (δ_pos d q).le
 rw [mul_right_comm]
 exact mul_le_mul_of_nonneg_left this (mul_nonneg zero_le_two q.clip.le)
private lemma colors {S:Type} [Fintype S] {n r} (t:Teeth n r) (f:S→ℝ)
  (p:S→Fin n×Bool)
  (h: ∀i j,jitter r (p i).1=jitter r (p j).1→(p i).2=(p j).2→f i= f j):
  (Finset.univ.image f).card≤r*2:=by
 let g (i):Fin r×Bool:=
  (⟨tooth n r (p i).1,t.tooth_lt (p i).1.isLt⟩,(p i).2)
 have:Function.FactorsThrough f g:=by
  intro i j he
  refine h i j ?_ (congrArg Prod.snd he:(g i).2=(g j).2)
  unfold jitter center
  have:tooth n r (p i).1= tooth n r (p j).1:=
   congrArg (fun v:Fin r×Bool=>v.1.val) he
  rw [this]
 rw [←this.extend_comp (0:Fin r×Bool→ℝ), ←Finset.image_image]
 exact Finset.card_image_le.trans (Finset.card_le_univ _ |>.trans (by simp))
section
variable {j:Stage} {S:Obj.{0}} {s:Sample→Type} {n r:Sample→ℕ}
private lemma fact51 (H:Rep j S s) (N:Rep j pencilWidthN n) (R:Rep j comb r)
  {f:Paint S} {p:Arr S lane} {F:∀ i,s i→ℝ} {P:∀i,s i→Fin (n i)×Bool}
  (l:Rep j f F) (u:Rep j p P)
  (h:∀ i k,jitterU (p i)=jitterU (p k)→isnd (p i)=isnd (p k)→f i=f k):
  ∀ᶠ i in base j,∀x y,jitter (r i) (P i x).1=jitter (r i) (P i y).1→
    (P i x).2=(P i y).2→F i x=F i y:=by
 refine (tr_all S s _ _ H ?_).mp h
 intro x a X e
 refine tr_all S _ _ _ (H.reidx a) ?_
 intro y b Y w
 have C:=((rows51 N).reidx a).reidx b
 have V:=(H.reidx a).reidx b
 have g:=(u.reidx a).reidx b
 have m:=(l.reidx a).reidx b
 have B:=((rep_hfin N).reidx a).reidx b
 have K:=((jit51 N R).reidx a).reidx b
 have i:=rep_ieval V C g (e.reidx b)
 have k:=rep_ieval V C g w
 exact tr_arrow _ _ _ _
  ((rep_ieval C (rep_std _ ℝ) K i).eq_iff (rep_ieval C (rep_std _ ℝ) K k))
  (tr_arrow _ _ _ _ ((rep_isnd B (rep_std _ Bool) i).eq_iff (rep_isnd B (rep_std _ Bool) k))
  ((rep_ieval V (rep_std _ ℝ) m (e.reidx b)).eq_iff (rep_ieval V (rep_std _ ℝ) m w)))
set_option maxHeartbeats 1000000 in
private lemma tones51 [HIdx S] (a:Rep j S s) {f:Paint S} {F:∀i,s i→ℝ} (h:Rep j f F)
  {D:∀i,Fintype (s i)} (d:Rep j (HIdx.idxFin (I:=S)) D):
  Rep j (tones f) (fun i=>letI:=D i;((Finset.univ.image (F i)).card:ℝ)):=
 rep_read ((t:(a:(_:Unit)×Type)×(a.2→ℝ))×Fintype t.1.2) (fun _=>ℝ)
  (fun t=>letI:Fintype t.1.1.2:=t.2;((Finset.univ.image t.1.2).card:ℝ)) _ _ _ _
  (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty a) h) d)
end
set_option maxHeartbeats 1300000 in
lemma tones_le {S:Obj} [HIdx S] (f:Paint S) (p:(Arr S lane))
  (h: ∀i j,jitterU (p i)=jitterU (p j)→isnd (p i)= isnd (p j)→f i= f j):
  tones f≤comb*2:=by
 obtain ⟨j,n,r,N,R,t⟩:=samples51
 obtain ⟨a,T,H⟩:=(rep_std j (Type 0)).exists_rep S
 obtain ⟨b,D,l⟩:=(rep_FintObj H).exists_rep (HIdx.idxFin (I:=S))
 obtain ⟨c,F,L⟩:=(rep_arr (H.reidx b) (rep_std _ ℝ)).exists_rep f
 obtain ⟨d,P,M⟩:=(rep_arr ((H.reidx b).reidx c) ((((rows51 N).reidx a).reidx b).reidx c)).exists_rep p
 have B:=((H.reidx b).reidx c).reidx d
 have W:=(((N.reidx a).reidx b).reidx c).reidx d
 have U:=(((R.reidx a).reidx b).reidx c).reidx d
 have q:=fact51 B W U (L.reidx d) M h
 refine (ple (tones51 B (L.reidx d) ((l.reidx c).reidx d))
  (pm (phnat U) (rep_std _ (2:ℝ)))).mpr ?_
 filter_upwards [q] with i k
 letI:=D (c (d i))
 exact_mod_cast colors (t (a (b (c (d i))))) (F (d i)) (P i) k
end OAI.NumberTheory.RankCircuits.Prism
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv
open Gems
open scoped BigOperators
structure Roll where
 Ω:Type
 [fintype:Fintype Ω]
 [nonempty:Nonempty Ω]
 bit:Ω→Bool
 fair (f:Bool→ℝ):2*(𝔼 t,f (bit t))= f false+f true
instance cabLaunchInst0227x1:(fun {t:Sort _} (_:t)=>t) (@Roll.fintype):= @Roll.fintype
instance cabLaunchInst0227x2:(fun {t:Sort _} (_:t)=>t) (@Roll.nonempty):= @Roll.nonempty
variable {g:Grid}
structure Coupon (C:Catalog.{0,0} g) (r:Roll) where
 src:Shape g
 fog:Shape g
 noise:Bundle C fog
 dst:r.Ω→Shape g
 test:(t:r.Ω)→(src.prod fog).Hom (dst t)
 S:ℝ
namespace Coupon
variable {C:Catalog.{0,0} g} {r:Roll}
abbrev pi {ι:Type} [Fintype ι] (d:ι→ Coupon C r):Coupon C r where
 src:= .pi fun i=>(d i).src
 fog:= .pi fun i=>(d i).fog
 noise:= .pi fun i=>(d i).noise
 dst t:= .pi fun i=>(d i).dst t
 test t:={
  toFun x i:=(d i).test t (x.1 i,x.2 i)
  map_add' x y:=funext fun i=>map_add ((d i).test t) (x.1 i,x.2 i) (y.1 i,y.2 i)
  map_smul' a x:=funext fun i=>map_smul ((d i).test t) a (x.1 i,x.2 i) }
 S:= ∑i,(d i).S
abbrev pad (C:Catalog.{0,0} g) (r:Roll) (α:Shape g):Coupon C r where
 src:=α
 fog:= .empty g
 noise:= .nil C
 dst _:=α
 test t:=if r.bit t then LinearMap.fst _ _ _ else 0
 S:=0
def ask {K:Clock} {W:Catalog g} (d:Coupon C r)
  (ρ:Rename C.Sym W.Sym) (p:Db W.Sym K) (x:Bundle W d.src):ℝ:=
 𝔼 t,p.ent (x.ctx.prod (ρ.ctx d.noise.ctx)) (fun u j=>d.test t (u.1 j,u.2 j))
end Coupon
structure Palette where
 g:Grid
 C:Catalog.{0,0} g
 K:Clock
 s:Scale
 rate:C.Slot→ℝ
 cost:C.Slot→ℝ
 roll:Roll
 accept:Coupon C roll→Prop
 pads (α:Shape g) (h:α.vol≤ s.M):accept (.pad C roll α)
 wt_nn (v):0≤K.wt v
 wt_le: ∑v,K.wt v≤ s.l
 vol_le (k):(C.shape k).vol≤ s.M
 rate_nn (a):0≤rate a
 rate_le (a):rate a≤(s.M:ℝ)^4
 cost_nn (a):0≤cost a
 cost_le (a):cost a≤(s.M:ℝ)^4
 zero (α:Shape g) (h:α.vol≤ s.M): ∃k:C.Key,
  Nonempty ((C.shape k).Iso α)∧rate (.key k)=0∧cost (.key k)=0
 src_le {d} (h:accept d):d.src.vol≤ s.M
 noise_le {d} (h:accept d):d.noise.l.size≤ s.M
 S_le {d} (h:accept d): |d.S| ≤(s.M:ℝ)^5
end OAI.NumberTheory.EllipticRank.Inv
end
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gems
open OAI.NumberTheory.RankCircuits.Flow
def SlotList.total {W V:Type*} [AddCommMonoid V] (l:SlotList W) (f:W→V):V:=
 ∑i,f (l.slot i)
def SlotList.All {W:Type*} (l:SlotList W) (f:W→Prop):Prop:=
 ∀i,f (l.slot i)
def Catalog.Slot.All {g:Grid} {C:Catalog g} (f:C.Key→Prop):C.Slot→Prop
 | .key k=>f k
 | .aux _=>True
def Block.Clamp {W:Type*} {α:W→Type} {P:Ports} (A:Block α P) (d:ℝ):Prop:=
 (∀i, |A.s i| ≤d)∧ ∀r∈A.t,r.depth≤d
def Db.rkey {g:Grid} {C:Catalog g} {K:Clock} (p:Db C.Sym K) (k:C.Key):ℝ:=
 p.rate (.key k)
namespace Catalog.Fork
variable {g:Grid} {C:Catalog.{0,0} g}
def input (f:C.Fork):Bundle C.tokens (f.K.shape.prod f.I.shape):=
 (f.src.wrap C.tokens).turn f.e
end Catalog.Fork
end OAI.NumberTheory.EllipticRank.Gems
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow
variable (P:Palette)
abbrev Table:=Db P.C.tokens.Sym P.K
def Good (t:P.C.Tok):Prop:=t.Fits P.s.M∧t.depth≤P.s.J
def GoodFork (f:P.C.Fork):Prop:=f.Fits P.s.M∧f.depth≤P.s.J
def GoodLot (l:SlotList P.C.Tok):Prop:=l.size≤P.s.M∧l.All P.Good
structure Menu where
 keys:Finset P.C.Tok
 card:keys.card≤P.s.M
 good: ∀t∈keys,P.Good t
abbrev Extra:=P.Menu→Set P.Table
variable {P}
def Menu.fits (m:P.Menu) (l:SlotList P.C.tokens.Slot):Prop:=
 l.size≤P.s.M^5∧l.All (Catalog.Slot.All fun t=>
  t∈ m.keys∨ ∃k,t= .seed k)
structure Blanket (p:P.Table):Prop extends Db.Invariant p where
 bound (v A) {d} (hd:0≤d) (c:Block.Clamp A d):
  |p.cost v A| ≤d*(P.s.M:ℝ)^20
 fresh (a:P.C.Slot):
  |p.rate (P.C.offer.slot a)-P.rate a| ≤(P.s.M:ℝ)⁻¹
structure Prices (E:P.Extra) (m:P.Menu) (p:P.Table):Prop where
 supports (c:Ctx P.C.tokens.Sym) (hc:m.fits c.toSlotList):
  Db.Local p c (P.s.M:ℝ)⁻¹
 cap (t:P.C.Tok) (ht:t∈ m.keys):
  p.rkey t≤ t.shape.vol
 abs_self (t:P.C.Tok) (ht:t∈ m.keys):
  p.diff (.single P.C.tokens t) (.single P.C.tokens t)≤ p.rkey t+P.s.slack t.shape.vol
 extra:p∈convexHull ℝ (E m)
structure Cut (p:P.Table) (f:P.C.Fork):Prop where
 proj: |p.proj f.input-p.rkey f.i| ≤(P.s.M:ℝ)⁻¹
 rate: |f.src.total p.rkey-p.rkey f.k-p.rkey f.i| ≤(P.s.M:ℝ)⁻¹
 abs_ker:p.minusK f.input (.single P.C.tokens f.k)≤ f.src.total p.rkey+P.s.slack f.shape.vol
 abs_img:p.minusI (.single P.C.tokens f.i) f.input≤ p.rkey f.i+P.s.slack f.shape.vol
variable (P) in
inductive Trade
 | reset {α:Shape P.g} (x y:Bundle P.C.tokens α)
  (hx:P.GoodLot x.l) (hy:P.GoodLot y.l)
 | split (f:P.C.Fork) (good:P.GoodFork f) (earn:Bool)
 | cash (d:Coupon P.C P.roll) (accept:P.accept d)
  (x:Bundle P.C.tokens d.src) (good:P.GoodLot x.l)
namespace Trade
def input:P.Trade→SlotList P.C.Tok
 | .reset x .. =>x.l
 | .split f .. =>f.src
 | .cash _ _ x _=>x.l
def output:P.Trade→SlotList P.C.Tok
 | .reset _ y .. =>y.l
 | .split f .. => .prod (.single f.k) (.single f.i)
 | .cash .. => .nil _
def payout:P.Trade→ℝ
 | .split _ _ true=>1-P.s.disc
 | _=>1
def payoff (p:P.Table):P.Trade→ℝ
 | .reset x y .. =>
  -P.s.L*(2*p.diff x y-x.l.total p.rkey-y.l.total p.rkey)
 | .split _ _ false=>0
 | .split f _ true=>p.rebate P.s.B f.input
 | .cash d _ x _=>
  (P.s.L*x.l.total p.rkey-2*P.s.L*d.ask P.C.offer p x-d.S)/(1+P.s.disc)
def vol (t:P.Trade):ℝ:=t.input.total (fun k=>k.shape.vol)
def Honest (p:P.Table) (h:P.C.Tok→ℝ) (t:P.Trade):Prop:=
 t.payout*t.output.total h+t.payoff p≤ t.input.total h+P.s.slack t.vol
end Trade
structure Cap (h:P.C.Tok→ℝ):Prop where
 nn (t):0≤h t
 le (t):h t≤(P.s.G:ℝ)^3*t.shape.vol
 offer (k):h (.seed k)≤P.cost (.key k)
variable (P)
structure Joint where
 v:Option P.K.V
 list:SlotList (Block P.C.tokens.Sym (P.K.ports v))
 size:list.size≤P.s.M
 total:(Block.pi list.slot).slots.size≤P.s.M^5
 clamp (j):(list.slot j).Clamp P.s.M
 good (j):(list.slot j).slots.All (Catalog.Slot.All P.Good)
inductive Ticket
 | menu (m:P.Menu)
 | cut (f:P.C.Fork) (good:P.GoodFork f)
 | trade (t:P.Trade)
 | add (j:P.Joint)
variable {P}
def Joint.Adds (p:P.Table) (j:P.Joint):Prop:=
 |p.cost j.v (.pi j.list.slot)-j.list.total (p.cost j.v)| ≤(P.s.M:ℝ)⁻¹
def Holds (E:P.Extra) (p:P.Table) (h:P.C.Tok→ℝ):P.Ticket→Prop
 | .menu m=>Prices E m p
 | .cut f _=>Cut p f
 | .trade t=>t.Honest p h
 | .add j=>j.Adds p
def Contract (E:P.Extra):Prop:=
 ∀s:Finset P.Ticket,s.card≤P.s.M→
  ∃(p:P.Table) (h:P.C.Tok→ℝ),
   Blanket p∧Cap h∧ ∀t∈ s,Holds E p h t
end OAI.NumberTheory.EllipticRank.Inv.Palette
end
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank
open Gems OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
namespace Gems
open OAI.NumberTheory.RankCircuits.Flow
set_option synthInstance.maxSize 2048 in
def Admits {P:Ports} (book:P.Label→Prop):Band P→Prop
 | .exact _=>True
 | .probe e=>book e
set_option synthInstance.maxSize 2048 in
def Qualified {P:Ports} {Ω:Type} (book:P.Label→Prop) (t:Test P Ω):=
 ∀r∈ t,Admits book r.band
end Gems
namespace FQ
set_option synthInstance.maxSize 2048 in
abbrev Book (K:Clock):=(v:K.V)→(K.hot v).Label→Prop
set_option synthInstance.maxSize 2048 in
abbrev admits {K:Clock} (book:Book K):(v:Option K.V)→(K.ports v).Label→Prop
 | none=>fun _=>True
 | some v=>book v
set_option synthInstance.maxSize 2048 in
def Requested {P:Inv.Palette} (book:Book P.K):P.Ticket→Prop
 | .add j=> ∀i,Qualified (admits book j.v) (j.list.slot i).t
 | _=>True
set_option synthInstance.maxSize 2048 in
structure Reader (P:Inv.Palette) (E:P.Extra) (book:Book P.K) where
 table:Oracle.World→P.Table
 fee:Oracle.World→P.C.Tok→ℝ
 blanket (w):Inv.Palette.Blanket (table w)
 cap (w):Inv.Palette.Cap (fee w)
 honors (t:P.Ticket) (q:Requested book t):
  ∃x:Oracle.Ticket, ∀w:Oracle.World,w.card≤P.s.M→x∈w→
   Inv.Palette.Holds E (table w) (fee w) t
namespace Reader
variable {P:Inv.Palette} {E:P.Extra} {b:Book P.K} (r:Reader P E b)
set_option synthInstance.maxSize 2048 in
def quote (u:Query P.C.tokens.Sym P.K):Oracle.Reader:=
 fun w=>r.table w u
set_option synthInstance.maxSize 2048 in
def spend (t:P.C.Tok):Oracle.Reader:=
 fun w=>r.fee w t
set_option synthInstance.maxSize 2048 in
def fresh (u:Query P.C.Sym P.K):Oracle.Reader:=
 r.quote (P.C.offer.query u)
set_option synthInstance.maxSize 2048 in
def ask (v) (d:Block P.C.Sym (P.K.ports v)):Oracle.Reader:=
 r.fresh ⟨d.c,v,d.s,d.t⟩
end Reader
structure Frame extends Inv.Palette where
 extra:toPalette.Extra
 key_small:Countable C.Key
 book:Book K
 reader:Reader toPalette extra book
 depth:ℝ
 depth_nn:0≤depth
 depth_le:depth≤ s.B
 Label:Type
 labels:Finset Label
 group:Label→Finset K.V
 grouped (p) (hp:p∈labels):(∑v∈ group p,K.wt v)=1
 disjoint (p q) (hp:p∈labels) (hq:q∈labels) (h:p≠q):
  Disjoint (group p) (group q)
end FQ
end EllipticRank
end NumberTheory
end OAI
end
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank
open Gems OAI.NumberTheory.RankCircuits Flow NSA
namespace Gems.Qualified
variable {P:Ports} {Ω Ω' :Type} {q:P.Label→Prop} {t u:Test P Ω}
set_option synthInstance.maxSize 2048 in
@[simp] theorem zero:Qualified q (0:Test P Ω):=by simp [Qualified]
@[simp] theorem exact {d} {f:Ω→Ω'}:
  Qualified q (Test.exact d f):=by
 intro r hr
 cases Test.mem_exact.mp hr
 trivial
@[simp] theorem add_iff:
  Qualified q (t+u)↔Qualified q t∧Qualified q u:=by
 simp [Qualified,or_imp,forall_and]
set_option synthInstance.maxSize 2048 in
theorem add (h:Qualified q t) (k:Qualified q u):Qualified q (t+u):=
 (add_iff).mpr ⟨h,k⟩
set_option synthInstance.maxSize 2048 in
theorem pull (h:Qualified q t) {f:Ω'→Ω}:Qualified q (t.pull f):=by
 intro r hr
 obtain ⟨s,hs,rfl⟩:=Test.mem_pull.mp hr
 exact h s hs
set_option synthInstance.maxSize 2048 in
theorem retime (h:Qualified q t) {f}:Qualified q (t.retime f):=by
 intro r hr
 obtain ⟨s,hs,rfl⟩:=Test.mem_retime.mp hr
 exact h s hs
set_option synthInstance.maxSize 2048 in
theorem shift (h:Qualified q t) {d}:Qualified q (t.shift d):=h.retime
theorem sum {ι:Type*} {s:Finset ι} {t:ι→Test P Ω}
  (h: ∀i∈ s,Qualified q (t i)):
  Qualified q (∑i∈ s,t i):=
 Finset.sum_induction _ _ (fun _ _=>add) zero h
end Gems.Qualified
end EllipticRank
end NumberTheory
end OAI
end
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.FQ
open Gems OAI.NumberTheory.RankCircuits Flow
set_option synthInstance.maxSize 2048 in
structure Spine {P:Ports} (book:P.Label→Prop) where
 Key:Type
 lab:Key→P.Label
 covers (x):book x→x∈ Set.range lab
 space:Space 6 Key
 val (i):Space 6 (P.Val (lab i))
variable {P:Ports} {book:P.Label→Prop}
namespace Spine
variable (s:Spine book)
set_option synthInstance.maxSize 2048 in
def dry (b:Clock.dry.Label→Prop):Spine b where
 Key:=Empty
 lab:=Empty.elim
 covers x:=x.elim
 space:=Space.countable
 val i:=i.elim
set_option synthInstance.maxSize 2048 in
abbrev Line (Ω:Type):Type:=
 ℝ×((Ω→Set Ω)⊕ Σ i,Ω→P.Val (s.lab i))
variable {Ω:Type}
theorem space_line [Finite Ω]:Space 7 (s.Line Ω):=
 .prod .real (.sum .countable (.sigma (s.space.mono (by decide))
  (fun i=> .arrow .countable (s.val i))))
set_option synthInstance.maxSize 2048 in
def test:s.Line Ω→Test P Ω
 | ⟨d,.inl f⟩=> .exact d f
 | ⟨d,.inr ⟨i,f⟩⟩=> .probe d (s.lab i) f
set_option synthInstance.maxSize 2048 in
def render (l:List (s.Line Ω)):Test P Ω:=
 (l.map s.test).sum
set_option synthInstance.maxSize 2048 in
theorem covers_read (r:Read P Ω) (q:Admits book r.band):
   ∃a,s.test a≤{r}∧{r}≤ s.test a:=by
 rcases r with ⟨d,A|p,f⟩
 · let g (x):={ y | f x= f y }
   change Ω→A at f
   refine ⟨⟨d,.inl g⟩, ?_, ?_⟩
   · change Test.exact d g≤(Test.exact d f:Test P _)
     refine Test.exact_le.mpr fun x y h=> ?_
     unfold g
     rw [h.eq le_rfl]
   · change Test.exact d f≤(Test.exact d g:Test P _)
     refine Test.exact_le.mpr fun x y h=> ?_
     exact show y∈ g x from h.eq le_rfl ▸ (show y∈ g y from rfl)
 · obtain ⟨i,rfl⟩:=s.covers p q
   exact ⟨⟨d,.inr ⟨i,f⟩⟩,le_rfl,le_rfl⟩
set_option synthInstance.maxSize 2048 in
theorem covers_test (t:Test P Ω) (q:Qualified book t):
  ∃l,s.render l≤ t∧t≤ s.render l:=by
 induction t using Test.induction with
 | zero=>exact ⟨[],le_rfl,le_rfl⟩
 | step r t ih=>
  obtain ⟨qr,qt⟩:=Qualified.add_iff.mp q
  obtain ⟨a,L,M⟩:=s.covers_read r (qr r (by simp))
  obtain ⟨l,h,k⟩:=ih qt
  refine ⟨a::l, ?_⟩
  simpa [render] using And.intro (add_le_add L h) (add_le_add M k)
end Spine
variable {W:Type} {K:Clock} {b:Book K}
set_option synthInstance.maxSize 2048 in
abbrev Spines (b:Book K):=(v:K.V)→Spine (b v)
namespace Spines
variable (α:W→Type) (s:Spines b)
set_option synthInstance.maxSize 2048 in
def spine:(v:Option K.V)→Spine (admits b v)
 | none=>Spine.dry _
 | some v=>s v
set_option synthInstance.maxSize 2048 in
abbrev Code:Type:=
 Σ (n:ℕ) (f:Fin n→W) (v:Option K.V),
  (Fin n→ℝ)×List ((s.spine v).Line (Ctx.ofFamily α f).Ω)
set_option synthInstance.maxSize 2048 in
theorem space [∀w,Finite (α w)] (hw:Space 6 W):Space 7 (s.Code α):=
 .sigma .countable fun _=>
 .sigma (.arrow .countable hw) fun _=>
 .sigma .countable fun v=>
 .prod (.arrow .countable .real) (s.spine v).space_line.list
set_option synthInstance.maxSize 2048 in
def render:s.Code α→Query α K
 | ⟨_,f,v,d,l⟩=>⟨.ofFamily α f,v,d,(s.spine v).render l⟩
variable {α}
section
variable (c:Ctx α) {n:ℕ} (a:Fin n≃c.I)
set_option synthInstance.maxSize 2048 in
def index:Ctx.Reindex (.ofFamily α (c.slot∘a)) c:=
 let e:=c.symbols.trans (Equiv.piCongrLeft' _ a.symm)
 ⟨a,e.symm,fun _=>rfl,fun i x=>congrFun (e.apply_symm_apply x).symm i⟩
end
set_option synthInstance.maxSize 2048 in
theorem covers (q:Query α K) (h:Qualified (admits b q.v) q.t):
  ∃c, ∀(p:Db α K),p.Invariant→ p q= p (s.render α c):=by
 let a:=(Fintype.equivFin q.c.I).symm
 let r:=index q.c a
 obtain ⟨l,x,y⟩:=(s.spine q.v).covers_test (q.t.pull r.b) h.pull
 refine ⟨⟨_,q.c.slot∘a,q.v,q.s∘a,l⟩,fun p i=>(i.reindex r q.v q.s q.t).symm.trans ?_⟩
 exact le_antisymm (i.mono _ _ (add_le_add le_rfl y)) (i.mono _ _ (add_le_add le_rfl x))
end Spines
end FQ
end EllipticRank
end NumberTheory
end OAI
end
end
section
noncomputable section
open scoped Classical
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.RankCircuits.ScoreSector
variable {S S' I K X Y:Type} {W:Finset S→ℝ} {L:Layout S X} {M:Layout S Y}
 {w w' :X→ℝ} {T:X→K}
open Filter
namespace OAI.NumberTheory.RankCircuits.ScoreSector
namespace Trial
def comp (t:Trial L) (r:Trial t.M):Trial L where
 I:=r.I×t.I
 A:=r.A
 M:=r.M
 word a i:=t.word (r.word a i.1) i.2
 loc i:=(t.loc i.2).comp (r.loc i.1)
lemma len_comp (t:Trial L) (r:Trial t.M):
 (t.comp r).len=r.len*t.len:=Fintype.card_prod _ _
lemma score_comp (t:Trial L) (r:Trial t.M) (w:X→ℝ):
  (t.comp r).score w=r.score (t.score w):=
 funext fun _=>Fintype.sum_prod_type _
lemma read_comp [CommMonoid K] (t:Trial L) (r:Trial t.M) (T:X→K):
  (t.comp r).read T=r.read (t.read T):=
 funext fun _=>Fintype.prod_prod_type _
lemma hist_comp (t:Trial L) {r:Trial t.M} (hr:r.Hist):
  (t.comp r).Hist:=fun a b s=>by
 obtain ⟨e,he⟩:=hr a b s
 exact ⟨e.prodCongr (.refl _),fun i=>t.loc i.2 _ (he i.1)⟩
end Trial
lemma eventually_log_types (I:Type) [Finite I] {c ε:ℝ} (hc:0≤c) (hε:0< ε):
   ∀ᶠ n:ℕ in atTop,c*Real.log (Nat.card (I→Fin (n+1)))≤n* ε:=by
 rcases hc.eq_or_lt with rfl | hc
 · exact Eventually.of_forall fun n=>by rw [zero_mul];positivity
 filter_upwards [eventually_bits_types I (show 0< ε/c/Real.log 2 by positivity)] with n hn
 rw [bits,Real.logb,mul_comm _ (n:ℝ), ←mul_div_assoc,div_le_div_iff_of_pos_right
   (show 0<Real.log 2 by positivity), ←mul_div_assoc,le_div_iff₀ hc] at hn
 rwa [mul_comm]
namespace Slice
variable {n:ℕ}
abbrev Bins (L:Layout S X):=(s:L.supp)×L.Leg s
def counts (L:Layout S X) (x:Fin n→X) (b:Bins L):Fin (n+1):=
 wordType (fun i=>L.coord b.1 (x i)) b.2
lemma sameHist_of_counts {x y:Fin n→X} (h:counts L x=counts L y):
   L.SameHist x y:=fun s=>by
 by_cases hs:s∈L.supp
 · have he:wordType (fun i=>L.coord s (x i))=wordType (fun i=>L.coord s (y i)):=
    funext fun j=>congrFun h ⟨⟨s,hs⟩,j⟩
   obtain ⟨σ,hσ⟩:=perm_of_wordType_eq he
   exact ⟨σ,fun i=>(L.coord_eq_iff ..).mp (hσ i).symm⟩
 · exact ⟨.refl _,fun _=>L.rel_of_notMem hs _ _⟩
def countsFiber (b:Bins L→Fin (n+1)):Set (Fin n→X):={x | counts L x=b}
lemma rectangle_part (b:Bins L→Fin (n+1)):(L.pow n).Rectangle (countsFiber b):=
 fun _ x hx=>funext fun ⟨s,j⟩=>by
  obtain ⟨y,hy,h⟩:=hx s
  have e:(fun i=>L.coord s (x i))= fun i=>L.coord s (y i):=
   funext fun i=>L.at_coord s _ _ (h i)
  calc
   _=counts L y ⟨s,j⟩:=congrFun (congrArg wordType e) j
   _=_:=congrFun (show counts L y=b from hy) _
variable [Finite X]
def trial [NeZero n] (b:Bins L→Fin (n+1)):Trial L where
 I:=Fin n
 A:=countsFiber b
 M:=(rectangle_part b).layout
 word:=Subtype.val
 loc i _ _ _ h:=h i
lemma hist_trial [NeZero n] (b:Bins L→Fin (n+1)):(trial b).Hist:=
 fun x y=>sameHist_of_counts (Eq.trans x.property (Eq.symm y.property))
end Slice
end OAI.NumberTheory.RankCircuits.ScoreSector
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price
open Trial
variable [Field K] {v:AbsoluteValue K ℝ} (P:Price W v)
open Slice in
lemma exists_hist_trial [Finite X] (L:Layout S X) (hT:T≠0) {ε:ℝ} (hε:0< ε):
   ∃t:Trial L,t.Hist∧t.read T≠0∧
     (t.len:ℝ)*(P.real L T- ε)≤P.real t.M (t.read T):=by
 rcases isEmpty_or_nonempty S with h | ⟨⟨s⟩⟩
 · refine ⟨single L,fun _ _ s=>isEmptyElim s,by rwa [read_single], ?_⟩
   rw [len_single,read_single,Nat.cast_one,one_mul]
   exact sub_le_self _ hε.le
 have:Finite ↥L.supp:=L.finite_supp
 let s' :=insert s L.finite_supp.toFinset
 have hs:s'.Nonempty:=Finset.insert_nonempty ..
 have hL:L.supp⊆ s' :=by simp [s']
 obtain ⟨n,hn,hnε⟩:=((eventually_gt_atTop 0).and
   (eventually_log_types (Bins L) (P.width_nonneg _ hs) hε)).exists
 have:NeZero n:=⟨hn.ne'⟩
 let:=Fintype.ofFinite (Bins L)
 let D (b:Bins L→Fin (n+1)):=(countsFiber b).indicator (tpow T n)
 have hd: ∑b,D b= tpow T n:=by
   funext x
   simp only [Finset.sum_apply,D,Set.indicator,countsFiber,Set.mem_ofPred_eq]
   classical
   rw [Finset.sum_eq_single (counts L x)]
   · exact ite_eq_left rfl
   · intro b _ hb
     exact ite_eq_right (Ne.symm hb)
   · exact fun h=>(h (Finset.mem_univ _)).elim
 obtain ⟨b,hb,hp⟩:=P.exists_term_real hs ((L.supp_pow n).trans hL)
   (T:=D) (hd ▸ tpow_ne_zero hT n)
 refine ⟨trial b,hist_trial b, ?_, ?_⟩
 · apply (P.val_eq_bot (L:=(rectangle_part b).layout)).not.mp
   rw [show (trial b).read T= fun x:countsFiber b=>tpow T n x from rfl,P.val_rectangle]
   exact P.val_eq_bot.not.mpr hb
 · have hpow:P.real (L.pow n) (tpow T n)=n*P.real L T:=by
     simpa using P.real_tpi (fun _:Fin n=>L) (fun _=>hT)
   rw [show (trial b).len=n from Fintype.card_fin n]
   change _≤P.real (rectangle_part b).layout (fun x=>tpow T n x)
   rw [P.real_rectangle,mul_sub,sub_le_iff_le_add]
   rw [hd,hpow, ←Nat.card_eq_fintype_card] at hp
   exact hp.trans (add_le_add le_rfl hnε)
lemma sector_le_of_hist_flat {z:EReal}
  (h: ∀t:Trial L,t.Hist→t.Flat w→ ∀a,t.read T a≠0→ ↑(t.payoff P w T a)≤z):
  P.sector L w T≤z:=by
 refine P.sector_le fun t ht a ha=> ?_
 by_contra! hlt
 obtain ⟨y,hy,hyy⟩:=EReal.exists_between_coe_real hlt
 rw [EReal.coe_lt_coe_iff,payoff,lt_div_iff₀ t.cast_len_pos] at hyy
 obtain ⟨r,hr,hne,hp⟩:=P.exists_hist_trial t.M
  (show t.read T≠0 from fun e=>ha (congrFun e _)) (sub_pos.mpr hyy)
 obtain ⟨b,hb⟩:=Function.ne_iff.mp hne
 have hscore (x):(t.comp r).score w x=r.len*t.score w a:=by
  conv_lhs=>rw [score_comp,show t.score w= fun _=>t.score w a from funext fun j=>ht j a]
  exact score_const ..
 have hz:=h _ (t.hist_comp hr) (fun _ _=>by rw [hscore,hscore]) b
  (by rw [read_comp];exact hb)
 simp only [payoff,read_comp] at hz
 have hi:=EReal.coe_lt_coe_iff.mp (hz.trans_lt hy)
 rw [div_lt_iff₀ (t.comp r).cast_len_pos,len_comp,Nat.cast_mul] at hi
 change P.real r.M _+_<_ at hi
 rw [hscore b] at hi
 linarith only [hp,hi]
lemma sector_le_of_hist {z:EReal}
  (h: ∀t:Trial L,t.Hist→ ∀a,t.read T a≠0→ ↑(t.payoff P w T a)≤z):
  P.sector L w T≤z:=
 P.sector_le_of_hist_flat fun t ht _=>h t ht
end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
end
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.FQ.Reader
open Gems OAI.NumberTheory.EllipticRank.Inv Palette
variable {P:Palette} {b:Book P.K} {E:P.Extra}
structure State (P:Palette) where
 table:P.Table
 fee:P.C.Tok→ℝ
 blanket:Blanket table
 cap:Cap fee
set_option synthInstance.maxSize 2048 in
def wins (E:P.Extra) (x:State P):=Holds E x.table x.fee
set_option synthInstance.maxSize 2048 in
abbrev Data (s:Spines b):Type:=
 (s.Code P.C.tokens.Sym→ℝ)×(P.C.Tok→ℝ)×Set P.Menu
set_option synthInstance.maxSize 2048 in
def digest (E:P.Extra) (s:Spines b) (x:State P):Data s:=
 (x.table∘s.render _,x.fee,{ m | wins E x (.menu m) })
set_option synthInstance.maxSize 2048 in
theorem space [Countable P.C.Key] (s:Spines b) (a:Space 6 P.C.Aux):Space 8 (Data s):=by
 have w:Space 6 P.C.tokens.Slot:=by
  apply Space.surj (Sum.elim Catalog.Slot.key Catalog.Slot.aux)
  · exact .sum .countable a
  · rintro (t|u)
    · exact ⟨.inl t,rfl⟩
    · exact ⟨.inr u,rfl⟩
 have:Countable P.Menu:=by
  apply Function.Injective.countable (f:=Menu.keys)
  rintro ⟨_,_,_⟩ ⟨_,_,_⟩ rfl;rfl
 exact .prod (.arrow (s.space _ w) .real) (.prod (.arrow .countable .real) (.set .countable))
variable {s:Spines b} {x y:State P}
set_option synthInstance.maxSize 2048 in
def Same (E:P.Extra) (s:Spines b) (x y:State P):=digest E s x=digest E s y
namespace Same
variable (h:Same E s x y)
include h
set_option synthInstance.maxSize 2048 in
theorem query (q:Query P.C.tokens.Sym P.K) (u:Qualified (admits b q.v) q.t):
  x.table q=y.table q:=by
 obtain ⟨c,hc⟩:=s.covers q u
 rw [hc _ x.blanket.toInvariant,hc _ y.blanket.toInvariant]
 exact congrFun (congrArg Prod.fst h) c
theorem ent (c) {A:Type} (f:_→A):
 x.table.ent c f=y.table.ent c f:=h.query _ Qualified.exact
set_option synthInstance.maxSize 2048 in
theorem cost (v) (b' :Block P.C.tokens.Sym (P.K.ports v))
 (u:Qualified (admits b v) b'.t):
 x.table.cost v b'=y.table.cost v b' :=h.query _ u
theorem rkey:x.table.rkey=y.table.rkey:=
 funext fun _=>h.ent _ _
set_option synthInstance.maxSize 2048 in
theorem proj {K I} (X:Bundle P.C.tokens (.prod K I)) (v) (a d:ℝ):
  x.table.cost v (X.proj a d)=y.table.cost v (X.proj a d):=
 h.cost _ _ Qualified.exact
set_option synthInstance.maxSize 2048 in
theorem payoff (t:P.Trade):t.payoff x.table= t.payoff y.table:=by
 cases t with
 | reset=>simp only [Trade.payoff,Db.diff,h.rkey,h.ent]
 | split f _ earn=>
  cases earn
  · rfl
  · simp only [Trade.payoff,Db.rebate,h.proj]
 | cash=>simp only [Trade.payoff,Coupon.ask,h.rkey,h.ent]
set_option synthInstance.maxSize 2048 in
theorem cut (f:P.C.Fork):Cut x.table f→Cut y.table f:=by
 rintro ⟨a,b',c,d⟩
 simp only [Db.proj,h.proj,h.rkey,Db.minusK,Db.minusI,h.ent] at a b' c d
 exact ⟨a,b',c,d⟩
theorem joint (j:P.Joint) (u:Requested b (.add j)):
  j.Adds x.table→j.Adds y.table:=by
 have h1 (i):=h.cost _ _ (u i)
 have h2:=h.cost j.v (.pi j.list.slot) (Qualified.sum fun i _=>(u i).pull)
 simp only [Joint.Adds,SlotList.total,h1,h2,imp_self]
set_option synthInstance.maxSize 2048 in
theorem winning (t:P.Ticket) (u:Requested b t):wins E x t→wins E y t:=by
 cases t with
 | menu m=>
  change m∈(digest E s x).2.2→m∈(digest E s y).2.2
  rw [h]
  exact id
 | cut=>exact h.cut _
 | add=>exact h.joint _ u
 | trade=>
  have g:x.fee=y.fee:=congrArg (fun d=>d.2.1) h
  simp only [wins,Holds,Trade.Honest,g,h.payoff,imp_self]
end Same
end Reader
end FQ
end EllipticRank
end NumberTheory
end OAI
end
end
section
noncomputable section
open scoped Classical
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.RankCircuits.ScoreSector
variable {S S' I K X Y:Type} {W:Finset S→ℝ} {L:Layout S X} {M:Layout S Y}
 {w w' :X→ℝ} {T:X→K}
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price
open Trial
variable [Field K] {v:AbsoluteValue K ℝ} (P:Price W v) {U:Y→K} {u:Y→ℝ}
lemma sector_le_of_pull_mul
   {f:Y→X} {g:Y→K}
   (hw:L.IsScore w) (hf:M.Local L f) (hg:M.Pure g)
   (he: ∀y,U y=T (f y)*g y)
   (hi: ∀y,U y≠0→u y+Real.log (v (g y))≤w (f y)):
   P.sector M u U≤P.sector L w T:=by
 refine P.sector_le_of_hist fun t ht a ha=> ?_
 have heq:t.read U= t.read g a•t.read (fun y=>T (f y)):=by
   funext b
   rw [Pi.smul_apply,smul_eq_mul,ht.read_eq hg a b,mul_comm]
   simp only [Trial.read,he,Finset.prod_mul_distrib]
 have hp:t.read U≠0:=fun e=>ha (congrFun e _)
 obtain ⟨hc,hb⟩:t.read g a≠0∧t.read (fun y=>T (f y)) a≠0:=by
   rwa [heq,Pi.smul_apply,smul_eq_mul,mul_ne_zero_iff] at ha
 have heprice:
     P.real t.M (t.read U)=
     Real.log (v (t.read g a))+P.real t.M (t.read (fun y=>T (f y))):=by
   apply WithBot.coe_eq_coe.mp
   rw [←P.val_eq_real _ hp,heq,P.val_smul,logBot,ite_eq_right ((map_ne_zero v).mpr hc),
     P.val_eq_real _ (fun e=>hb (congrFun e _)),WithBot.coe_add]
 refine le_trans (EReal.coe_le_coe_iff.mpr ?_)
   (P.payoff_le_sector ((ht.push hf).flat hw) (t:=t.push hf) (a:=a) hb)
 unfold payoff
 refine div_le_div_of_nonneg_right ?_ t.cast_len_pos.le
 rw [heprice,add_comm (Real.log _),add_assoc,add_comm (Real.log _)]
 refine add_le_add le_rfl ?_
 unfold score
 rw [Trial.read,map_prod,Real.log_prod, ←Finset.sum_add_distrib]
 · exact Finset.sum_le_sum fun _ _=>hi _ (read_ne_zero_iff.mp ha _)
 · exact fun _ _=>(map_ne_zero v).mpr (read_ne_zero_iff.mp hc _)
lemma sector_score_mono (hw:L.IsScore w) (hi: ∀x,T x≠0→w' x≤w x):
  P.sector L w' T≤P.sector L w T:=
 P.sector_le_of_pull_mul hw L.local_id (L.pure_const 1) (by simp) (by simpa)
lemma sector_score_congr (hw:L.IsScore w) (hw' :L.IsScore w')
  (hi: ∀x,T x≠0→w x=w' x):
  P.sector L w T=P.sector L w' T:=
 le_antisymm (P.sector_score_mono hw' (fun _ h=>(hi _ h).le))
  (P.sector_score_mono hw (fun _ h=>(hi _ h).ge))
lemma sector_ne_top [Finite X] (L:Layout S X) (w:X→ℝ) (T:X→K):
   P.sector L w T≠ ⊤ :=by
 by_cases h:T=0
 · rw [h,sector_zero_tensor];exact bot_ne_top
 obtain ⟨c,hc⟩:=(Set.finite_range w).bddAbove
 have hh:=P.sector_score_mono (w' :=w) (T:=T) (Layout.IsScore.const L c)
   (fun x _=>hc ⟨x,rfl⟩)
 rw [P.sector_const_score L _ h] at hh
 exact (hh.trans_lt (EReal.coe_lt_top _)).ne
lemma sector_le_deg_zero {d:X→ℝ} (hd:L.IsScore d) (w:X→ℝ) {U:X→K}
  (hneg: ∀x,d x<0→T x=0)
  (hzero: ∀x,d x=0→U x=T x)
  (hoff: ∀x,U x≠0→d x=0):
  P.sector L w U≤P.sector L w T:=by
 refine P.sector_le_of_hist_flat fun t ht hw a ha=> ?_
 have he:t.read U= t.read T:=by
  funext b
  by_cases h: ∀i,d (t.word b i)=0
  · exact Finset.prod_congr rfl fun i _=>hzero _ (h i)
  have hU:t.read U b=0:=by
    by_contra g
    exact h (fun _=>hoff _ (read_ne_zero_iff.mp g _))
  rw [hU]
  symm
  by_contra g
  have hsum:t.score d b=0:=by
    rw [ht.flat hd b a]
    exact Finset.sum_eq_zero fun _ _=>hoff _ (read_ne_zero_iff.mp ha _)
  rw [score,Finset.sum_eq_zero_iff_of_nonneg] at hsum
  · exact h (fun _=>hsum _ (Finset.mem_univ _))
  · exact fun i _=>le_of_not_gt fun hn=>read_ne_zero_iff.mp g i (hneg _ hn)
 rw [payoff,he]
 exact P.payoff_le_sector hw (he ▸ ha)
section
private def expandTrial [Finite Y] (t:Trial L) (M:Layout S Y):Trial (L.prod M) where
 I:=t.I
 A:=t.A×(t.I→Y)
 M:=t.M.prod (Layout.pi fun _=>M)
 word ay i:=(t.word ay.1 i,ay.2 i)
 loc i s _ _ h:=⟨t.loc i s h.1,h.2 i⟩
lemma sector_le_of_contract [Fintype Y] (L:Layout S X) (M:Layout S Y) (w:X→ℝ)
  {D:X×Y→K} (he: ∀x,T x= ∑y,D (x,y)):
  P.sector L w T≤P.sector (L.prod M) (fun z=>w z.1) D:=by
 refine P.sector_le fun t ht a ha=> ?_
 let r:=expandTrial t M
 have hp:P.val t.M (t.read T)≤P.val r.M (r.read D):=by
  have heq:t.read T= fun a=> ∑y:t.I→Y,r.read D (a,y):=by
    funext a
    rw [Trial.read]
    simp_rw [he]
    exact Fintype.prod_sum _
  rw [heq]
  exact P.val_contract_le t.M (Layout.pi fun _=>M) _
 rw [P.val_eq_real _ (fun h=>ha (congrFun h a))] at hp
 have hne:r.read D≠0:=fun h=>by simp [h] at hp
 obtain ⟨b,hb⟩:=Function.ne_iff.mp hne
 have hr:r.Flat (fun z=>w z.1):=fun _ _=>ht _ _
 refine le_trans (EReal.coe_le_coe_iff.mpr ?_) (P.payoff_le_sector hr hb)
 rw [P.val_eq_real _ hne,WithBot.coe_le_coe] at hp
 exact div_le_div_of_nonneg_right (add_le_add hp (ht a b.1).le) t.cast_len_pos.le
end
lemma sector_le_of_pull_contract {Z:Type} [Fintype Z]
  (N:Layout S Z) (f:Y×Z→X) (g:Y×Z→K)
  (hw:L.IsScore w) (hf:(M.prod N).Local L f) (hg:(M.prod N).Pure g)
  (he: ∀y,U y= ∑z,T (f (y,z))*g (y,z))
  (hi: ∀i,T (f i)≠0→ g i≠0→u i.1+Real.log (v (g i))≤w (f i)):
  P.sector M u U≤P.sector L w T:=
 (P.sector_le_of_contract M N u (D:=fun i=>T (f i)*g i) he).trans
  (P.sector_le_of_pull_mul hw hf hg (fun _=>rfl) (fun i h=>
   hi i (left_ne_zero_of_mul h) (right_ne_zero_of_mul h)))
lemma sector_le_of_pull_contract' {Z:Type} [Fintype Z]
  (N:Layout S Z) (f:Y×Z→X) (g:Y×Z→K) (c:ℝ)
  (hw:L.IsScore w) (hf:(M.prod N).Local L f) (hg:(M.prod N).Pure g)
  (he: ∀y,U y= ∑z,T (f (y,z))*g (y,z))
  (hi: ∀i,T (f i)≠0→ g i≠0→u i.1+Real.log (v (g i))≤w (f i)+c):
  P.sector M u U≤P.sector L w T+c:=by
 rw [←P.sector_add_const]
 exact P.sector_le_of_pull_contract N f g (hw.add (.const L c)) hf hg he hi
lemma sector_mono_kernel [Fintype X] {g:X×Y→K}
  (hw:L.IsScore w) (hg:(L.prod M).Pure g)
  (he: ∀y,U y= ∑x,T x*g (x,y))
  (hi: ∀x y,T x≠0→ g (x,y)≠0→u y+Real.log (v (g (x,y)))≤w x):
  P.sector M u U≤P.sector L w T:=
 P.sector_le_of_pull_contract L Prod.snd (fun z=>g (z.2,z.1)) hw (M.local_snd L)
  (hg.pull ((M.local_snd L).prod (M.local_fst L))) he (fun _=>hi _ _)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
end
end
section
noncomputable section
open scoped Classical
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.RankCircuits.ScoreSector
variable {S S' I K X Y:Type} {W:Finset S→ℝ} {L:Layout S X} {M:Layout S Y}
 {w w' :X→ℝ} {T:X→K}
variable {U:Y→K} {u:Y→ℝ}
namespace OAI.NumberTheory.Transcendence.Tensor.Layout.IsScore
lemma prod (hw:L.IsScore w) (hu:M.IsScore u):
  (L.prod M).IsScore (fun p=>w p.1+u p.2):=
 (hw.pull (L.local_fst M)).add (hu.pull (L.local_snd M))
lemma pi [Fintype I] {X:I→Type} {L: ∀i,Layout S (X i)} {w: ∀i,X i→ℝ}
  (hw: ∀i,(L i).IsScore (w i)):
  (Layout.pi L).IsScore (fun x=> ∑i,w i (x i)):=
 sum (w:=fun i (x: ∀j,X j)=>w i (x i)) (fun i _=>(hw i).pull (local_eval L i))
end OAI.NumberTheory.Transcendence.Tensor.Layout.IsScore
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price
open Trial
private abbrev grid (t:Trial L) (r:Trial M):Trial (L.prod M) where
 I:=t.I×r.I
 A:=(r.I→t.A)×(t.I→ r.A)
 M:=(Layout.pi fun _=>t.M).prod (Layout.pi fun _=>r.M)
 word x i:=(t.word (x.1 i.2) i.1,r.word (x.2 i.1) i.2)
 loc _ _ _ _ h:=⟨t.loc _ _ (h.1 _),r.loc _ _ (h.2 _)⟩
variable [Field K] {v:AbsoluteValue K ℝ} (P:Price W v)
lemma sector_add_le {b c:EReal}
   (h: ∀t:Trial L,t.Flat w→ ∀a,t.read T a≠0→ ↑(t.payoff P w T a)+b≤c):
   P.sector L w T+b≤c:=by
 rcases eq_or_ne b ⊥ with rfl | hb
 · simp
 rcases eq_or_ne c ⊤ with rfl | hc
 · exact le_top
 simp only [←EReal.le_sub_iff_add_le (.inl hb) (.inr hc)] at*
 exact P.sector_le h
lemma add_sector_le_sector_tmul (L:Layout S X) (M:Layout S Y)
  (w:X→ℝ) (u:Y→ℝ) (T:X→K) (U:Y→K):
  P.sector L w T+P.sector M u U≤
   P.sector (L.prod M) (fun p=>w p.1+u p.2) (tmul T U):=by
 refine P.sector_add_le fun t ht a ha=> ?_
 rw [add_comm]
 refine P.sector_add_le fun r hr b hb=> ?_
 have hs (x):(grid t r).score (fun p=>w p.1+u p.2) x=
   r.len*t.score w a+t.len*r.score u b:=by
  simp only [grid,score,Finset.sum_add_distrib]
  rw [Fintype.sum_prod_type_right,Fintype.sum_prod_type]
  change ∑j,t.score w (x.1 j)+ ∑i,r.score u (x.2 i)=_
  simp_rw [ht (x.1 _) a,hr (x.2 _) b]
  simp [len,score]
 have hf:(grid t r).Flat (fun p=>w p.1+u p.2):=
  fun _ _=>by rw [hs,hs]
 have he:(grid t r).read (tmul T U)=
   tmul (tpi fun _:r.I=>t.read T) (tpi fun _:t.I=>r.read U):=by
  funext x
  simp only [grid,Trial.read,tmul_apply,Finset.prod_mul_distrib]
  rw [Fintype.prod_prod_type_right,Fintype.prod_prod_type]
  rfl
 have hT:t.read T≠0:=fun e=>ha (congrFun e a)
 have hU:r.read U≠0:=fun e=>hb (congrFun e b)
 have hn:(grid t r).read (tmul T U)≠0:=by
  rw [he]
  exact tmul_ne_zero (tpi_ne_zero (fun _=>hT)) (tpi_ne_zero (fun _=>hU))
 obtain ⟨x,hx⟩:=Function.ne_iff.mp hn
 refine le_trans ?_ (P.payoff_le_sector hf hx)
 unfold payoff
 rw [←EReal.coe_add,EReal.coe_le_coe_iff,hs,he]
 have hp:
   P.real ((Layout.pi fun _=>t.M).prod (Layout.pi fun _=>r.M))
    (tmul (tpi fun _:r.I=>t.read T) (tpi fun _:t.I=>r.read U))=
   r.len*P.real t.M (t.read T)+t.len*P.real r.M (r.read U):=by
  rw [P.real_tmul _ _ (tpi_ne_zero (fun _=>hT)) (tpi_ne_zero (fun _=>hU)),
   P.real_tpi _ (fun _=>hT),P.real_tpi _ (fun _=>hU)]
  simp [len]
 rw [hp]
 rw [show (grid t r).len= t.len*r.len from Fintype.card_prod _ _,Nat.cast_mul]
 apply le_of_eq
 field_simp [t.cast_len_pos.ne',r.cast_len_pos.ne']
 ring
lemma sector_tmul (hw:L.IsScore w) (hu:M.IsScore u) (T:X→K) (U:Y→K):
  P.sector (L.prod M) (fun p=>w p.1+u p.2) (tmul T U)=
   P.sector L w T+P.sector M u U:=by
 refine le_antisymm (P.sector_le_of_hist fun t ht a ha=> ?_) (P.add_sector_le_sector_tmul ..)
 let t₁:=t.push (L.local_fst M)
 let t₂:=t.push (L.local_snd M)
 have he (b):t.read (tmul T U) b= t₁.read T b*t₂.read U b:=Finset.prod_mul_distrib
 obtain ⟨h₁,h₂⟩:=mul_ne_zero_iff.mp (he a ▸ ha)
 refine le_trans ?_ (add_le_add
  (P.payoff_le_sector (t:=t₁) ((ht.push _).flat hw) h₁)
  (P.payoff_le_sector (t:=t₂) ((ht.push _).flat hu) h₂))
 have hp:=P.val_le_of_pull (M:=t.M) (L:=t₁.M.prod t₂.M)
  (T:=tmul (t₁.read T) (t₂.read U)) (f:=fun x=>(x,x)) (fun _ _ _ h=>⟨h,h⟩) he
 rw [P.val_tmul,P.val_eq_real _ (fun e=>ha (congrFun e a)),
  P.val_eq_real t₁.M (fun e=>h₁ (congrFun e a)),
  P.val_eq_real t₂.M (fun e=>h₂ (congrFun e a)),
  ←WithBot.coe_add,WithBot.coe_le_coe] at hp
 unfold payoff
 rw [←EReal.coe_add,EReal.coe_le_coe_iff,
  show t₁.len= t.len from rfl,show t₂.len= t.len from rfl,
  ←add_div,add_add_add_comm _ (t₁.score w a),score_add]
 exact div_le_div_of_nonneg_right (add_le_add hp le_rfl) t.cast_len_pos.le
lemma sector_tpi {I:Type} [Fintype I] {X:I→Type} {L: ∀i,Layout S (X i)} {w: ∀i,X i→ℝ}
   (hw: ∀i,(L i).IsScore (w i)) (T: ∀i,X i→K):
   P.sector (Layout.pi L) (fun x=> ∑i,w i (x i)) (tpi T)=
    ∑i,P.sector (L i) (w i) (T i):=by
 rcases isEmpty_or_nonempty I with h | ⟨⟨i⟩⟩
 · rw [show tpi T= fun _=>1 from funext fun _=>Fintype.prod_empty _]
   simp only [Fintype.sum_empty]
   have hne:(fun _:(∀i,X i)=>(1:K))≠0:=fun e=>
    one_ne_zero (congrFun e (fun i=>isEmptyElim i))
   have hp:=P.val_one (Layout.pi L)
   rw [P.val_eq_real _ hne, ←WithBot.coe_zero,WithBot.coe_eq_coe] at hp
   rw [P.sector_zero_score _ hne,hp,EReal.coe_zero]
 rw [Fintype.sum_eq_add_sum_subtype_ne (fun i=>P.sector (L i) (w i) (T i)) i,
   ←sector_tpi (fun j:{j // j≠i}=>hw j) (fun j=>T j),
   ←P.sector_tmul (hw i) (.pi fun j:{j // j≠i}=>hw j)]
 exact P.sector_equiv (Equiv.piSplitAt i X)
   (fun _ _ _ h=>⟨h i,fun j=>h j⟩)
   (fun _=>Fintype.prod_eq_mul_prod_subtype_ne _ _)
   (fun _=>Fintype.sum_eq_add_sum_subtype_ne _ _)
termination_by Fintype.card I
decreasing_by exact Fintype.card_subtype_lt (x:=i) (· rfl)
lemma sector_tpow (hw:L.IsScore w) (T:X→K) (n:ℕ):
  P.sector (L.pow n) (fun x=> ∑i,w (x i)) (tpow T n)=n•P.sector L w T:=by
 simpa using P.sector_tpi (fun _:Fin n=>hw) (fun _=>T)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
end
end
section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Apex
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.RankCircuits.ScoreSector Trial
variable {S X K:Type} [Field K] {L:Layout S X}
variable {W:Finset S→ℝ} {v:AbsoluteValue K ℝ}
private def unfoldTrial {n:ℕ} [NeZero n] (t:Trial (L.pow n)):Trial L where
 I:=t.I×Fin n
 A:=t.A
 M:=t.M
 word a i:=t.word a i.1 i.2
 loc i s _ _ h:=t.loc i.1 s h i.2
lemma long (P:Price W v) {T:X→K} {w:X→ℝ} (score:L.IsScore w)
  {x:ℝ} (hx:(x:EReal)<P.sector L w T) (N:ℕ):
  ∃(t:Trial L),N≤ t.len∧t.Hist∧
    ∃a,t.read T a≠0∧x< t.payoff P w T a:=by
 obtain ⟨y,lo,hi⟩:=EReal.exists_between_coe_real hx
 by_contra! short
 let n:=N+1
 have gap:((x*n:ℝ):EReal)<n•P.sector L w T:=
  lt_of_lt_of_le (by
    rw [←EReal.coe_nsmul,nsmul_eq_mul,mul_comm (n:ℝ),EReal.coe_lt_coe_iff]
    exact mul_lt_mul_of_pos_right (EReal.coe_lt_coe_iff.mp lo) (by unfold n;positivity))
    (nsmul_le_nsmul_right hi.le n)
 rw [←P.sector_tpow score] at gap
 refine gap.not_ge (P.sector_le_of_hist fun t hist a nz=>EReal.coe_le_coe ?_)
 have read_eq:(unfoldTrial t).read T= t.read (tpow T n):=
  funext fun _=>Fintype.prod_prod_type _
 have score_eq:(unfoldTrial t).score w a= t.score (fun z=> ∑i,w (z i)) a:=
  Fintype.sum_prod_type _
 have len_eq:(unfoldTrial t).len= t.len*n:=
  (Fintype.card_prod _ _).trans (congrArg (t.len* ·) (Fintype.card_fin n))
 have bound:=short (unfoldTrial t)
  (by rw [len_eq]
      exact (Nat.le_succ N).trans (Nat.le_mul_of_pos_left n t.len_pos))
  (fun i j s=>by
    obtain ⟨e,he⟩:=hist i j s
    exact ⟨e.prodCongr (.refl _),fun k=>he k.1 k.2⟩)
  a (by rwa [read_eq])
 unfold payoff at bound
 erw [read_eq,score_eq,div_le_iff₀ (unfoldTrial t).cast_len_pos,
  len_eq,Nat.cast_mul,mul_comm (t.len:ℝ), ←mul_assoc] at bound
 exact (div_le_iff₀ t.cast_len_pos).mpr bound
end OAI.NumberTheory.EllipticRank.Apex
end
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.FQ.Reader
open OAI.NumberTheory.EllipticRank.Inv Palette OAI.NumberTheory.RankCircuits NSA
variable {P:Palette} {E:P.Extra}
set_option synthInstance.maxSize 2048 in
theorem exists_reader [Countable P.C.Key] (a:Space 6 P.C.Aux)
  {b:Book P.K} (s:Spines b) (c:Contract E):Nonempty (Reader P E b):=by
 classical
 let screen (t:P.Ticket):Set (Data s):=digest E s '' {x | wins E x t}
 obtain ⟨enc⟩:Nonempty (Set (Data s) ↪ ShelfModel.Alphabet 32):=
  (space s a).set.mono (by decide)
 let post (t:P.Ticket):Oracle.Ticket:=⟨enc (screen t)⟩
 have:Nonempty P.Ticket:=⟨.menu ⟨∅,by simp,by simp⟩⟩
 let pre:=Function.invFun post
 have obtain_state (w:Oracle.World):
    ∃x:State P,w.card≤P.s.M→ ∀i∈w,wins E x (pre i):=by
  by_cases h:w.card≤P.s.M
  · obtain ⟨p,f,u,v,g⟩:=c (w.image pre) (Finset.card_image_le.trans h)
    exact ⟨⟨p,f,u,v⟩,fun _ _ hi=>g _ (Finset.mem_image_of_mem _ hi)⟩
  · obtain ⟨p,f,u,v,_⟩:=c ∅ (by simp)
    exact ⟨⟨p,f,u,v⟩,fun h'=>(h h').elim⟩
 choose x wx using obtain_state
 refine ⟨⟨_,_,fun w=>(x w).blanket,fun w=>(x w).cap,fun t u=>⟨post t,fun w h m=> ?_⟩⟩⟩
 have show_mem:digest E s (x w)∈ screen t:=by
  have eq:post (pre (post t))= post t:=Function.invFun_eq ⟨t,rfl⟩
  have eq' :screen (pre (post t))= screen t:=
    enc.injective (congrArg Oracle.Ticket.code eq)
  rw [←eq']
  exact ⟨_,wx w h _ m,rfl⟩
 obtain ⟨y,hy,g⟩:=show_mem
 exact Same.winning g t u hy
end Reader
end FQ
end EllipticRank
end NumberTheory
end OAI
end
end
section
noncomputable section
open scoped Classical
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.RankCircuits.ScoreSector
variable {S S' I K X Y:Type} {W:Finset S→ℝ} {L:Layout S X} {M:Layout S Y}
 {w w' :X→ℝ} {T:X→K}
namespace OAI.NumberTheory.Transcendence.Tensor.Layout
lemma Local.exists_inner_inverse {f:Y→X} (hf:M.Local L f) [Nonempty Y]:
   ∃g,L.Local M g∧ ∀y,f (g (f y))= f y:=by
 let inv (s:S):=Function.invFun (fun y=>L.coord s (f y))
 choose g hg using fun x:X=>M.glue (Classical.arbitrary Y) (fun s=>inv s (L.coord s x))
 refine ⟨g,fun s x y h=>M.trans (hg x s) ?_,fun y=>L.separate (fun s=> ?_)⟩
 · rw [L.at_coord s _ _ h]
   exact M.symm (hg y s)
 · refine L.trans (hf _ (hg _ s)) ((L.coord_eq_iff ..).mp ?_)
   exact Function.invFun_eq (f:=fun y=>L.coord s (f y)) ⟨y,rfl⟩
lemma finite_of_local_cover (hL:L.supp.Finite) {t:Set X}
   [Finite Y] (f:Y→X) (h: ∀x∈ t, ∀s, ∃y,L.rel s x (f y)):
   t.Finite:=by
 have:Finite ↥L.supp:=hL
 choose g hg using fun x:t=>fun s:L.supp=>h x x.property s
 change Finite ↥t
 refine Finite.of_injective g fun x y e=>Subtype.ext (L.separate fun s=> ?_)
 by_cases hs:s∈L.supp
 · refine L.trans (hg x ⟨s,hs⟩) ?_
   rw [e]
   exact L.symm (hg y ⟨s,hs⟩)
 · exact L.rel_of_notMem hs _ _
lemma exists_rectangle (hL:L.supp.Finite) {u:Set X} (hu:u.Finite):
  ∃t:Set X,u⊆ t∧L.Rectangle t∧t.Finite:=by
 have:Finite ↥u:=hu
 refine ⟨{x | ∀s, ∃y:u,L.rel s x y},fun x hx s=>⟨⟨x,hx⟩,L.refl _ _⟩,
  fun _ x h s=> ?_,finite_of_local_cover hL (Y:=u) Subtype.val (fun _ h=>h)⟩
 obtain ⟨z,hz,hxz⟩:=h s
 obtain ⟨y,hy⟩:=hz s
 exact ⟨y,L.trans hxz hy⟩
end OAI.NumberTheory.Transcendence.Tensor.Layout
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price
open Trial
variable [Field K] {v:AbsoluteValue K ℝ} (P:Price W v) {U:Y→K} {u:Y→ℝ}
 {z:EReal}
lemma sector_le_of_finite_match
  (h: ∀s:Set X,s.Finite→s.Nonempty→
   ∃(w' :X→ℝ) (T' :X→K),
    s.EqOn w w'∧s.EqOn T T'∧P.sector L w' T'≤z):
  P.sector L w T≤z:=by
 refine P.sector_le fun t ht a ha=> ?_
 let f (p:t.A×t.I):=t.word p.1 p.2
 have:Nonempty t.A:=⟨a⟩
 obtain ⟨w',T',hw,hT,hp⟩:=h _ (Set.finite_range f) (Set.range_nonempty f)
 have hs (b):t.score w b= t.score w' b:=
  Finset.sum_congr rfl fun i _=>hw ⟨(b,i),rfl⟩
 have hr:t.read T= t.read T' :=
  funext fun b=>Finset.prod_congr rfl fun i _=>hT ⟨(b,i),rfl⟩
 have ht' :t.Flat w' :=fun _ _=>by rw [←hs, ←hs,ht]
 rw [payoff,hs,hr]
 exact (P.payoff_le_sector ht' (hr ▸ ha)).trans hp
lemma sector_le_of_cofinal
  (h: ∀s:Set X,s.Finite→s.Nonempty→
   ∃(Y:Type) (M:Layout S Y) (f:Y→X),
    M.Local L f∧s⊆ Set.range f∧P.sector M (fun y=>w (f y)) (fun y=>T (f y))≤z):
  P.sector L w T≤z:=by
 refine P.sector_le_of_finite_match fun s hs hne=> ?_
 obtain ⟨Y,M,f,hf,hsf,hp⟩:=h s hs hne
 obtain ⟨_,y,_⟩:=hne.mono hsf
 have:Nonempty Y:=⟨y⟩
 obtain ⟨g,hg,he⟩:=hf.exists_inner_inverse
 have hx {x} (h:x∈ s):x= f (g x):=by obtain ⟨a,rfl⟩:=hsf h;exact (he a).symm
 exact ⟨_,_,fun _ h=>congrArg w (hx h),fun _ h=>congrArg T (hx h),
  (P.sector_pull_le (fun y=>w (f y)) (fun y=>T (f y)) hg).trans hp⟩
lemma sector_le_of_rectangle (hL:L.supp.Finite)
  (h: ∀(s:Set X) (hs:L.Rectangle s),s.Finite→
   P.sector hs.layout (fun x=>w x) (fun x=>T x)≤z):
  P.sector L w T≤z:=by
 refine P.sector_le_of_cofinal fun u hu _=> ?_
 obtain ⟨s,hus,hs,hfin⟩:=Layout.exists_rectangle hL hu
 exact ⟨_,_,_,hs.local_val,fun x hx=>⟨⟨x,hus hx⟩,rfl⟩,h s hs hfin⟩
lemma sector_le_of_contract_finsum (L:Layout S X) (hM:M.supp.Finite) (w:X→ℝ)
   {D:X×Y→K}
   (hfin: ∀x,(Function.support fun y=>D (x,y)).Finite)
   (he: ∀x,T x= ∑ᶠ y,D (x,y)):
   P.sector L w T≤P.sector (L.prod M) (fun z=>w z.1) D:=by
 refine P.sector_le_of_finite_match fun s hs _=> ?_
 obtain ⟨t,hst,ht,htfin⟩:=Layout.exists_rectangle hM (hs.biUnion fun x _=>hfin x)
 let:=htfin.fintype
 refine ⟨w,fun x=> ∑y:t,D (x,y),fun _ _=>rfl,fun x hx=> ?_, ?_⟩
 · rw [he,finsum_eq_sum_of_support_subset_of_finite _ _ htfin]
   · exact Finset.sum_subtype _ (fun _=>htfin.mem_toFinset) _
   · exact fun _ hy=>hst (Set.mem_biUnion hx hy)
 · refine (P.sector_le_of_contract L ht.layout w (D:=fun p=>D (p.1,p.2)) (fun _=>rfl)).trans ?_
   have hh:=P.sector_pull_le (fun p:X×Y=>w p.1) D ((L.local_fst _).prod (ht.local_val.comp (L.local_snd _)))
   exact hh
lemma sector_le_of_pull_contract_finsum {Z:Type}
  {N:Layout S Z} (hN:N.supp.Finite) (f:Y×Z→X) (g:Y×Z→K)
  (hw:L.IsScore w) (hf:(M.prod N).Local L f) (hg:(M.prod N).Pure g)
  (hfin: ∀y,(Function.support fun z=>T (f (y,z))*g (y,z)).Finite)
  (he: ∀y,U y= ∑ᶠ z,T (f (y,z))*g (y,z))
  (hi: ∀i,T (f i)≠0→ g i≠0→u i.1+Real.log (v (g i))≤w (f i)):
  P.sector M u U≤P.sector L w T:=
 (P.sector_le_of_contract_finsum M hN u (D:=fun i=>T (f i)*g i) hfin he).trans
  (P.sector_le_of_pull_mul hw hf hg (fun _=>rfl) (fun i h=>
    hi i (left_ne_zero_of_mul h) (right_ne_zero_of_mul h)))
end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
end
end
section
noncomputable section
open scoped Classical
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.RankCircuits.ScoreSector
variable {S S' I K X Y:Type} {W:Finset S→ℝ} {L:Layout S X} {M:Layout S Y}
 {w w' :X→ℝ} {T:X→K}
namespace OAI.NumberTheory.Transcendence.Tensor.Layout
def histFiber (L:Layout S X) (x:I→X):Set (I→X):=
 {y | L.SameHist y x}
lemma rectangle_histFiber (L:Layout S X) (x:I→X):
  (pi fun _=>L).Rectangle (L.histFiber x):=
 fun _ y h s=>by
  obtain ⟨z,hz,hyz⟩:=h s
  obtain ⟨σ,hσ⟩:=hz s
  exact ⟨σ,fun i=>L.trans (hyz i) (hσ i)⟩
lemma finite_histFiber (hL:L.supp.Finite) [Finite I] (x:I→X):
  (L.histFiber x).Finite:=by
 have h:(pi fun _:I=>L).supp.Finite:=hL.subset <|
  (supp_pi _).trans (Set.iUnion_subset fun _=>subset_rfl)
 exact finite_of_local_cover h (fun σ:Equiv.Perm I=>fun i=>x (σ i))
  (fun _ hy s=>hy s)
end OAI.NumberTheory.Transcendence.Tensor.Layout
namespace OAI.NumberTheory.RankCircuits.ScoreSector.Trial
section
variable [Fintype I] [Nonempty I] (hL:L.supp.Finite) (x:I→X)
def fiber:Trial L where
 I:=I
 A:=L.histFiber x
 finiteA:=L.finite_histFiber hL x
 M:=(L.rectangle_histFiber x).layout
 word:=Subtype.val
 loc i _ _ _ h:=h i
def fiberCenter:(fiber hL x).A:=⟨x,Layout.SameHist.refl L x⟩
lemma hist_fiber:(fiber hL x).Hist:=
 fun y z=>Layout.SameHist.trans y.property (Layout.SameHist.symm z.property)
end
lemma supp_subset {t:Trial L} (ht:Function.Injective t.word):t.M.supp⊆L.supp:=by
 rintro s ⟨x,y,h⟩
 by_contra hs
 exact h ((t.local_word.rel_iff ht ..).mp fun _=>L.rel_of_notMem hs _ _)
lemma castLeg_bound {t:Trial L} (ht:Function.Injective t.word) (s:S)
  [Finite (L.Leg s)]:
  Nat.card (t.M.Leg s)≤Nat.card (L.Leg s)^t.len:=by
 let f (a:t.M.Leg s):t.I→L.Leg s:=fun i=>L.coord s (t.word a.out i)
 have hf:Function.Injective f:=by
  intro a b h
  rw [←t.M.coord_out s a, ←t.M.coord_out s b,t.M.coord_eq_iff]
  exact (t.local_word.rel_iff ht ..).mp fun i=>(L.coord_eq_iff ..).mp (congrFun h i)
 simpa [Nat.card_fun,len] using Nat.card_le_card_of_injective f hf
end OAI.NumberTheory.RankCircuits.ScoreSector.Trial
variable [Field K] {v:AbsoluteValue K ℝ} {N:Layout S' X} {z:EReal}
namespace OAI.NumberTheory.RankCircuits.ScoreSector.Trial
def mPay (t:Trial N) (P:Price W v) (f:S'→S) (w:X→ℝ) (T:X→K)
  (a:t.A):ℝ:=
 (P.real (t.M.map f) (t.read T)+t.score w a)/t.len
lemma mPay_id (t:Trial L) (P:Price W v) (w:X→ℝ) (T:X→K) (a:t.A):
 t.mPay P id w T a= t.payoff P w T a:=by rw [mPay,Layout.map_id];rfl
end OAI.NumberTheory.RankCircuits.ScoreSector.Trial
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price
open Trial
variable (P:Price W v)
lemma mPay_le_sector {t:Trial N} {a:t.A} (f:S'→S) (ht:t.Flat w)
  (ha:t.read T a≠0):
  ↑(t.mPay P f w T a)≤P.sector (N.map f) w T:=
 P.payoff_le_sector (t:=t.map f) (a:=a) ht ha
lemma sector_map_le_of_fiber (hN:N.supp.Finite) (f:S'→S)
  (h: ∀(I:Type) [Fintype I] [Nonempty I] (x:I→X),(∀i,T (x i)≠0)→
   ↑((fiber hN x).mPay P f w T (fiberCenter hN x))≤z):
  P.sector (N.map f) w T≤z:=by
 refine P.sector_le_of_hist fun t ht a ha=> ?_
 let x:=t.word a
 let r:=fiber hN x
 let g (b:t.A):r.A:=⟨t.word b,(ht b a).of_map⟩
 have hg:t.M.Local (r.M.map f) g:=fun s _ _ h s' e i=>t.loc i s h s' e
 have hp:=(P.val_le_of_pull (U:=t.read T) (T:=r.read T) hg (fun _=>rfl)).trans
  (P.val_le_real _ _)
 rw [P.val_eq_real _ (fun e=>ha (congrFun e a)),WithBot.coe_le_coe] at hp
 refine le_trans (EReal.coe_le_coe_iff.mpr ?_) (h _ x (read_ne_zero_iff.mp ha))
 exact div_le_div_of_nonneg_right (add_le_add hp le_rfl) t.cast_len_pos.le
lemma sector_le_of_fiber (hL:L.supp.Finite)
  (h: ∀(I:Type) [Fintype I] [Nonempty I] (x:I→X),(∀i,T (x i)≠0)→
   ↑((fiber hL x).payoff P w T (fiberCenter hL x))≤z):
  P.sector L w T≤z:=by
 rw [←L.map_id]
 exact P.sector_map_le_of_fiber hL id fun I _ _ x hx=>by rw [mPay_id];exact h I x hx
lemma sector_map_le_of_hist (hN:N.supp.Finite) (f:S'→S)
  (h: ∀t:Trial N,t.Hist→Function.Injective t.word→ ∀a,t.read T a≠0→
   ↑(t.mPay P f w T a)≤z):
  P.sector (N.map f) w T≤z:=
 P.sector_map_le_of_fiber hN f fun _ _ _ x hx=>
  h _ (hist_fiber hN x) Subtype.val_injective _ (read_ne_zero_iff.mpr hx)
lemma sector_le_of_hist_inj (hL:L.supp.Finite)
  (h: ∀t:Trial L,t.Hist→Function.Injective t.word→ ∀a,t.read T a≠0→
   ↑(t.payoff P w T a)≤z):
  P.sector L w T≤z:=by
 rw [←L.map_id]
 exact P.sector_map_le_of_hist hL id fun t ht hi a ha=>by
  rw [mPay_id];exact h t ht hi a ha
end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
namespace Station
open Params Chassis Sheets Plates Trial Factory
open HX.Obj
variable (z:Station)
variable {g:Scale} {s l r:Slot}
set_option synthInstance.maxSize 2048 in
theorem hl_widen (hs:z.Live s) (w:s.Warm g z.G) (h:l.RadSub s) (U):
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (g.v) (((z.rad s).hl s ((z.widen s l).image U)).val) (
    ((z.rad l).hl l U).val):=by
 have hl:=hs.mono h.le
 have wl:l.Warm g z.G:=⟨h.mod w.1,w.2⟩
 have p:=z.rad_sized hl
 have px:(z.rad l).On s.a s.b:=
  ⟨p.legal,p.comp,p.of_le h.1,p.of_ge h.2.1⟩
 rw [px.hl_injection ((z.rad_sized hs).toOn) (z.widen_inj hs h) (z.widen_rad hs h)]
 have m:g.Mod (z.X l).dim:=by rw [z.dim_X hl];exact B35.resMod w.2.le (Slot.mu35 wl.1)
 exact px.hl_rebase p.toOn w wl (B35.down m U.dim_nonneg U.dim_le)
set_option synthInstance.maxSize 2048 in
theorem hl_res (hs:z.Live s) (w:s.Warm g z.G) (h:l.RadSub s) (U):
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (g.v) (((z.rad s).hl s (((z.rad s).slice l.a l.b).image U)).val) (
   ((z.rad l).hl l ((z.res s l).image U)).val):=by
 rw [←z.widen_res hs h,Hom.image_comp]
 exact z.hl_widen hs w h _
set_option synthInstance.maxSize 2048 in
def splitGain (s l r:Slot) (U:(z.X s).Sub):=
 (z.rad l).hl l ((z.res s l).image U)+
 (z.rad r).hl r ((z.res s r).image U)-(z.rad s).hl s U
variable (hs:z.Live s) (w:s.Warm g z.G) (p:s.Sisters l r)
include hs w p
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 850000 in
theorem splitGain_bounds (U:(z.X s).Sub):
   OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (g.v) ((0:(fixed ℝ))) ((z.splitGain s l r U).val)∧
   OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (g.v) ((z.splitGain s l r U).val) (
     (s.hrate z.G*((z.rad s l.b).image U).leak U).val):=by
 have al:=z.hl_res hs w p.left U
 have ar:=z.hl_res hs w p.right U
 rw [(z.sisters_slice hs p).1] at al
 rw [(z.sisters_slice hs p).2] at ar
 have t:=z.rad_sized hs
 have h:=t.hl_gain w.inRange (t.proj l.b) (fun _=>t.comm ..) U
 rw [w.inRange.hrate]
 have num:=B35.nonneg ((Slot.mi36 w.1 s.lt.le).mono w.2.le) (inv_pos.mpr s.b_pos).le
 have l0:=Scale.R.val_le.mpr ((mul_nonneg num (Sub.leak_nonneg ((z.rad s l.b).image U) U)).trans h.1)
 have u0:=Scale.R.val_le.mpr h.2
 simp only [Scale.R.val_zero,Scale.R.val_sub,Scale.R.val_add] at l0 u0
 simp only [splitGain,Scale.R.val_sub,Scale.R.val_add]
 constructor
 · exact B35.seq (B35.le l0) (B35.move (B35.plus (B35.left le_rfl al) (B35.left le_rfl ar))
    (by apply le_of_eq;abel))
 · exact B35.seq (B35.move (B35.plus (B35.right le_rfl al) (B35.right le_rfl ar))
    (by apply le_of_eq;abel)) (B35.le u0)
set_option synthInstance.maxSize 2048 in
theorem splitGain_zero_cut (t):
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (g.v) ((z.splitGain s l r ((0:(z.X s).Flag).cut t)).val) ((0:(fixed ℝ))):=by
 have e:=z.splitGain_bounds hs w p ((0:(z.X s).Flag).cut t)
 have:(((z.rad s l.b).image ((0:(z.X s).Flag).cut t)).leak ((0:(z.X s).Flag).cut t))=0:=by
  rw [Flag.cut_zero];split<;> simp
 rw [this,mul_zero,Scale.R.val_zero] at e
 exact B36.anti e.2 e.1
omit p w in
set_option synthInstance.maxSize 2048 in
private theorem weave_tr_density (X:(z.X s).Flag) (t):
  z.weftRate s*(((z.weave s X).cut t).dim-((0:(z.weft s).Flag).cut t).dim)=
   (z.rad s).hl s (X.cut t)-(z.rad s).hl s ((0:(z.X s).Flag).cut t):=by
 have e:(0:(z.weft s).Flag)=z.weave s 0:=(z.weaver s).map_zero.symm
 rw [e,z.cut_weave,z.cut_weave,mul_sub,z.weaver_dim hs,z.weaver_dim hs]
omit p w in
set_option synthInstance.maxSize 2048 in
private theorem res_zero (h:l≤ s) (t):
  ((0:(z.X l).Flag).cut t)=(z.res s l).image ((0:(z.X s).Flag).cut t):=by
 simp only [Flag.cut_zero]
 split<;> simp [(z.res_surj hs h).range]
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 850000 in
theorem weave_tr_sisters_signed (X:(z.X s).Flag) (x:X.Fits g) (c:z.G.R) (hc:c=1∨c= -1):
   OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (z.G.res g.v) (c*(z.weftRate l*(z.weave l (z.arcFlags s l X)).tr+
       z.weftRate r*(z.weave r (z.arcFlags s r X)).tr-
       z.weftRate s*(z.weave s X).tr)) (
        s.hrate z.G*X.leak (z.rad s l.b) X):=by
 simp only [Flag.tr_layer,Flag.leak_layer,←Piece.integral_smul,←Piece.integral_add,←Piece.integral_sub]
 with_reducible_and_instances apply Piece.Layer.both
 intro t
 simp only [Piece.Layer.Rule.Goal,Flag.density_val,Flag.leakDensity_val,Piece.smul_val,Piece.add_val,Piece.sub_val]
 rw [weave_tr_density z (hs.mono p.left.le),weave_tr_density z (hs.mono p.right.le),
     weave_tr_density z hs,z.cut_arcFlags hs p.left.le,z.cut_arcFlags hs p.right.le,
     res_zero z hs p.left.le,res_zero z hs p.right.le]
 by_cases m:g.Mod t
 · right;refine ⟨?_,C38.rise w.2.le m⟩
   have b:=z.splitGain_bounds hs w p (X.cut t)
   have n:=z.splitGain_zero_cut hs w p t
   rw [show ∀a b c d e f:z.G.R,a-b+(c-d)-(e-f)=a+c-e-(b+d-f) by intros;ring]
   rw [←splitGain, ←splitGain]
   apply (C38.pass w.2.le).mpr
   rcases hc with rfl|rfl
   · rw [one_mul,Scale.R.val_sub]
     exact B35.combine b.2 (B35.right le_rfl n) (by apply le_of_eq;abel)
   · rw [neg_one_mul,Scale.R.val_neg,Scale.R.val_sub]
     have a:=Scale.R.val_le.mpr (mul_nonneg (s.hrate_nonneg z.G)
      (Sub.leak_nonneg ((z.rad s l.b).image (X.cut t)) (X.cut t)))
     rw [Scale.R.val_zero] at a
     exact B35.seq (B35.combine b.1 (B35.left le_rfl n) (by apply le_of_eq;abel)) (B35.le a)
 left
 have e:=x.far m
 simp only [e,sub_self,add_zero,mul_zero]
 exact mul_nonneg (s.hrate_nonneg _) (Sub.leak_nonneg ..)
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 850000 in
theorem weave_tr_sisters {X:(z.X s).Flag} (x:(z.rad s).Pieced g X) (hx:X.Fits g):
   OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (g.v) ((z.weftRate l*(z.weave l (z.arcFlags s l X)).tr).val+
   (z.weftRate r*(z.weave r (z.arcFlags s r X)).tr).val) (
    (z.weftRate s*(z.weave s X).tr).val):=by
 have u:=z.weave_tr_sisters_signed hs w p X hx _ (.inl rfl)
 have v:=z.weave_tr_sisters_signed hs w p X hx _ (.inr rfl)
 rw [one_mul] at u;rw [neg_one_mul] at v
 have m:g.Mod (s.hrate z.G):=by rw [w.inRange.hrate];exact B35.resMod w.2.le w.1.2.1
 have n:=Scale.Tiny.mul_mod (x l.b) m
 have a:=(C38.pass w.2.le).mp u
 have b:=(C38.pass w.2.le).mp v
 simp only [Scale.R.val_neg,Scale.R.val_add,Scale.R.val_sub,Scale.R.val_mul] at a b
 rw [mul_comm] at n
 simp only [Scale.R.val_mul]
 apply B36.anti
 · exact B35.combine a (B35.bound n (by rw [sub_zero])) (by apply le_of_eq;abel)
 exact B35.combine b (B35.bound n (by rw [sub_zero])) (by apply le_of_eq;abel)
end Station
end OAI.NumberTheory.RankCircuits.Square
end
end
end
