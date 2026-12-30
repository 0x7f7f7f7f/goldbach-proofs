import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P086
/- SPDX-License-Identifier: Apache-2.0
Modified for this proof from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
CGandGameEngineLearner/goldbach-proofs@e1d01966a06688ad52742408695dc1c57c922722
and cadamcat/tate-shafarevich-finiteness-lean4@7f684fc5d47bc2c0db67b59a84d9485c237994bf.
https://www.apache.org/licenses/LICENSE-2.0 -/
noncomputable section
namespace OAI.NumberTheory.RFS
namespace Assembly
open OAI.NumberTheory.RankCircuits EC Conjectures.Bsd.SeedC03.HeckeWeil.AR Activation Terminal
variable [TapeTheory] [FlagTheory.{1}] [PriceTheory]
variable {E:Geo} {u:Param} {a:ActData E u} {n k:ℕ}
structure Leaf (a:ActData E u) (n k:ℕ) extends Experiment a n k where
 S:Model a.script
 menu:targetMenu<=S.menu
 T:TensorModel (here S)
 time:ℚ
namespace Leaf
variable (x:Leaf a n k)
abbrev scene:Scene a where
 S:=x.S
 menu:=x.menu
 q:=x.time
 M:=Word u n k
 α:=Tags u n k
 l:=x.l
 tag:=x.read
 balanced:=x.balanced
 entropy_lo:=x.entropy.1
 entropy_hi:=x.entropy.2
abbrev site:=here x.S
abbrev s:=scale x.time
lemma pos:0<x.s:=scale_pos _
lemma len_signal:len x.scene.signal=0 :=
 Assembly.len_signal x.site x.l
lemma cheap_signal:Lives x.S.cheapLattice x.scene.signal:=by
 apply Lives.dil
 exact x.S.cheap_read _
set_option maxRecDepth 4096 in
lemma near:Near x.site x.time (x.test x.site) x.scene.dose.Q x.scene.cash:=by
 have e (v):x.scene.target v=dil x.s (x.test x.site v):=by
  unfold Scene.target Scene.marker Meter.f Experiment.test testR multiplier Param.ratio
  rw [dil_dil (by (have:=u.P_pos;have:=u.L_pos;have:=(scale_pos x.scene.q);positivity)) (by positivity),dil_dil x.pos.le (by (have:=u.P_pos;have:=u.L_pos;have:=u.h_pos;positivity))]
  rw [show scale x.scene.q=x.s from rfl,div_eq_mul_inv, <- mul_assoc, <- mul_assoc]
  rfl
 apply Near.of_forall
 intro v
 rw [← e]
 refine (x.scene.near v).trans ?_
 rw [show x.scene.q=x.time from rfl]
 (have:=u.P_pos;have:=(scale_pos x.time);field_simp;nlinarith [u.ubP,u.P_pos,(scale_pos x.time)])
lemma signal_fee :
  -(x.s/1e50) <= ∑ v,v.weight*pair (x.scene.dose.Q v) x.scene.signal :=
 x.near.signal x.len_signal (size_signal x.site x.l)
  (orthogonal_testR x.balanced x.T)
lemma event_fixed (i:Step n k) (b:Bool) (w) :
  x.scene.dose.Fixed ((x.event i b).gate w):=by
 apply x.scene.fixed
 exact x.l.mark_shift _
end Leaf
end Assembly
end OAI.NumberTheory.RFS
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA
open Pin21
namespace OAI
namespace NumberTheory
namespace RankCircuits
namespace HX
open NSA
variable {G:Scale} {kx:Sig G} {C:HX G kx} {s:Obs G} {I J K:NSA.Obj.{0}}
namespace Little
open Scale Harp UnionObj
abbrev Arr (A B:Wire G):=G.MatZ B.ix A.ix
section
variable (A B:Wire G)
def id:Arr A A:=MatZ.id G _
private lemma leftLO {I J:NSA.Obj.{0}}:Legal (@left I J) :=
 (legal_fun λT _ h=>Transfer.Prog.plot_read _ _ _
  (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _
  (legal_auto Transfer.Prog.empty T) (legal_auto I T)) (legal_auto J T)) h))
def fst:Arr (prod A B) A:=MatZ.pick G left leftLO
private lemma rightLO {I J:NSA.Obj.{0}}:Legal (@right I J) :=
 (legal_fun λT _ h=>Transfer.Prog.plot_read _ _ _
  (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _
  (legal_auto Transfer.Prog.empty T) (legal_auto I T)) (legal_auto J T)) h))
def snd:Arr (prod A B) B:=MatZ.pick G right rightLO
variable {A B} {D:Wire G}
def pair (f:Arr D A) (g:Arr D B):Arr D (prod A B) :=
 ⟨fork f.entry g.entry,by exact λI=>plot_fork (legal_auto A.ix I) (legal_auto B.ix I) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (MatZ.legal_entry I) (legal_auto A.ix I)) (legal_auto D.ix I)) (plot_proof λi=>A.small)) (plot_proof λi=>D.small)) (legal_auto f I)) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (MatZ.legal_entry I) (legal_auto B.ix I)) (legal_auto D.ix I)) (plot_proof λi=>B.small)) (plot_proof λi=>D.small)) (legal_auto g I))⟩
@[simp] theorem pair_left (f:Arr D A) (g:Arr D B) (i j) :
  pair f g (left i) j=f i j :=
 congrFun (fork_left f.entry g.entry i) j
@[simp] theorem pair_right (f:Arr D A) (g:Arr D B) (i j) :
  pair f g (right i) j=g i j :=
 congrFun (fork_right f.entry g.entry i) j
variable (A B)
def inl:Arr A (prod A B):=pair (id _) 0
def inr:Arr B (prod A B):=pair 0 (id _)
lemma legal_id:Legal (@id G):=by unfold id;exact λI=>plot_fun λJ r x a=>Plot.app (Plot.app (MatZ.legal_id J) (Plot.app (Wire.legal_ix J) a)) (plot_proof λi=>(x i).small)
lemma legal_fst:Legal (@fst G)  := by
 refine legal_fun λP a ha=>plot_fun λT r b hb => ?_
 have i:=Wire.legal_ix.map (ha.reindex r)
 have j:=Wire.legal_ix.map hb
 have k:=Wire.legal_ix.map (((legal_prod T).app (ha.reindex r)).app hb)
 have hz:Plot (λq => @left (a (r q)).ix (b q).ix) :=
  plot_fun λU v _ h=>Transfer.Prog.plot_read _ _ _
    (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _
    (legal_auto Transfer.Prog.empty U) (i.reindex v)) (j.reindex v)) h)
 exact ((((((MatZ.legal_pick T).app i).app k).app
  (plot_proof λq=>(a (r q)).small)).app (plot_proof λq=>(prod (a (r q)) (b q)).small)).app
   hz).app (plot_proof λ _=>leftLO)
lemma legal_snd:Legal (@snd G)  := by
 refine legal_fun λP a ha=>plot_fun λT r b hb => ?_
 have i:=Wire.legal_ix.map (ha.reindex r)
 have j:=Wire.legal_ix.map hb
 have k:=Wire.legal_ix.map (((legal_prod T).app (ha.reindex r)).app hb)
 have hz:Plot (λq => @right (a (r q)).ix (b q).ix) :=
  plot_fun λU v _ h=>Transfer.Prog.plot_read _ _ _
    (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _
    (legal_auto Transfer.Prog.empty U) (i.reindex v)) (j.reindex v)) h)
 exact ((((((MatZ.legal_pick T).app j).app k).app
  (plot_proof λq=>(b q).small)).app (plot_proof λq=>(prod (a (r q)) (b q)).small)).app
   hz).app (plot_proof λ _=>rightLO)
lemma legal_pair:Legal (@pair G):=by unfold pair;exact λI=>plot_fun λJ r x a=>plot_fun λJ_1 r x_1 a_1=>plot_fun λJ_2 r_1 x_2 a_2=>plot_fun λJ_3 r_2 x_3 a_3=>plot_fun λJ_4 r_3 x_4 a_4=>Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (MatZ.legal_mk J_4) (Plot.app (Wire.legal_ix J_4) (Plot.app (Plot.app (legal_prod J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))))) (Plot.app (Wire.legal_ix J_4) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))) (plot_proof λi=>(λ{G:Scale} (A B:Wire G)=>(prod A B).small) (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 i))))) (x_1 (ieval r_1 (ieval r_2 (ieval r_3 i)))))) (plot_proof λi=>(x_2 (ieval r_2 (ieval r_3 i))).small)) (plot_fork (Plot.app (Wire.legal_ix J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (Plot.app (Wire.legal_ix J_4) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (MatZ.legal_entry J_4) (Plot.app (Wire.legal_ix J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))))) (Plot.app (Wire.legal_ix J_4) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))) (plot_proof λi=>(x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 i))))).small)) (plot_proof λi=>(x_2 (ieval r_2 (ieval r_3 i))).small)) (Plot.app (Plot.asLegal a_3 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (MatZ.legal_entry J_4) (Plot.app (Wire.legal_ix J_4) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (Plot.app (Wire.legal_ix J_4) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))) (plot_proof λi=>(x_1 (ieval r_1 (ieval r_2 (ieval r_3 i)))).small)) (plot_proof λi=>(x_2 (ieval r_2 (ieval r_3 i))).small)) a_4))) (plot_proof λi=>(λ{G:Scale} {A B D:Wire G} (f:Arr D A) (g:Arr D B) (I:Probe)=>plot_fork (legal_auto A.ix I) (legal_auto B.ix I) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (MatZ.legal_entry I) (legal_auto A.ix I)) (legal_auto D.ix I)) (plot_proof λi=>A.small)) (plot_proof λi=>D.small)) (legal_auto f I)) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (MatZ.legal_entry I) (legal_auto B.ix I)) (legal_auto D.ix I)) (plot_proof λi=>B.small)) (plot_proof λi=>D.small)) (legal_auto g I))) (x_3 (ieval r_3 i)) (x_4 i))
lemma legal_inl:Legal (@inl G):=by unfold inl;exact λI=>plot_fun λJ r x a=>plot_fun λJ_1 r x_1 a_1=>Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_pair J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) a_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) (Plot.app (legal_id J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))) (Plot.app (Plot.app (Plot.app (Plot.app (MatZ.legal_zero J_1) (Plot.app (Wire.legal_ix J_1) a_1)) (Plot.app (Wire.legal_ix J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))) (plot_proof λi=>(x_1 i).small)) (plot_proof λi=>(x (ieval r i)).small))
lemma legal_inr:Legal (@inr G):=by unfold inr;exact λI=>plot_fun λJ r x a=>plot_fun λJ_1 r x_1 a_1=>Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_pair J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) a_1) a_1) (Plot.app (Plot.app (Plot.app (Plot.app (MatZ.legal_zero J_1) (Plot.app (Wire.legal_ix J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))) (Plot.app (Wire.legal_ix J_1) a_1)) (plot_proof λi=>(x (ieval r i)).small)) (plot_proof λi=>(x_1 i).small))) (Plot.app (legal_id J_1) a_1)
variable {A B}
lemma fst_pair (f:Arr D A) (g:Arr D B):(fst _ _).comp (pair f g)=f:=by
 exact MatZ.eq_of_entries λi j=>(MatZ.pick_comp_entry left leftLO (pair f g) i j).trans (pair_left f g i j)
lemma snd_pair (f:Arr D A) (g:Arr D B):(snd _ _).comp (pair f g)=g:=by
 exact MatZ.eq_of_entries λi j=>(MatZ.pick_comp_entry right rightLO (pair f g) i j).trans (pair_right f g i j)
lemma sum_id (A B:Wire G) :
   (inl A B).comp (fst _ _)+(inr A B).comp (snd _ _)=id _:=by
 classical
 refine MatZ.eq_of_entries λz y => ?_
 rw [MatZ.add_entry,MatZ.comp_entry,MatZ.comp_entry]
 rcases UnionObj.cases z with ⟨i,rfl⟩|⟨i,rfl⟩
 · simp [inl,inr,id]
   rw [Integer.sum_eq_single i _ _ _]
   · rw [if_pos rfl];rfl
   · intro j h;rw [ite_eq_right (Ne.symm h)]
   · exact λI=>plot_fun λJ r x a=>plot_ite (Plot.app (Plot.app (Plot.app (legal_internal_eq J) (legal_auto A.ix J)) (legal_auto i J)) a) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (MatZ.legal_entry J) (legal_auto A.ix J)) (legal_auto (prod A B).ix J)) (plot_proof λi=>A.small)) (plot_proof λi=>(prod A B).small)) (legal_auto (fst A B) J)) a) (legal_auto y J)) (legal_auto 0 J)
 · simp [inl,inr,id]
   rw [Integer.sum_eq_single i _ _ _]
   · rw [if_pos rfl];rfl
   · intro j h;rw [ite_eq_right (Ne.symm h)]
   · exact λI=>plot_fun λJ r x a=>plot_ite (Plot.app (Plot.app (Plot.app (legal_internal_eq J) (legal_auto B.ix J)) (legal_auto i J)) a) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (MatZ.legal_entry J) (legal_auto B.ix J)) (legal_auto (prod A B).ix J)) (plot_proof λi=>B.small)) (plot_proof λi=>(prod A B).small)) (legal_auto (snd A B) J)) a) (legal_auto y J)) (legal_auto 0 J)
end
open Classical
lemma slotLO {I:NSA.Obj.{0}} [G.Small I] {W:I->Wire G}
  (h:Legal W) (i:I):Legal (slot W h i) :=
 λT=>(((((legal_slot T).app (legal_auto I T)).app
  (h T)).app (plot_proof λ _ => ‹G.Small I›)).app
   (plot_proof λ _=>h)).app (legal_auto i T)
private lemma tupleLO {I:NSA.Obj.{0}} [G.Small I] {W:I->Wire G} {A:Wire G}
  {f:∀ i,Arr A (W i)} (h:Legal W) (hf:Legal f) :
  Legal (λz=>f (splitSlot W h z).1 (splitSlot W h z).2):=by
 refine legal_fun λT z hz => ?_
 have hx:=(((((legal_splitSlot T).app (legal_auto I T)).app
  (h T)).app (plot_proof λ _ => ‹G.Small I›)).app (plot_proof λ _=>h)).app hz
 have hi:=plot_sigma_fst hx
 exact ((((((MatZ.legal_entry T).app (Wire.legal_ix.map (h.map hi))).app
  (legal_auto A.ix T)).app (plot_proof λq=>(W (splitSlot W h (z q)).1).small)).app
   (plot_proof λ _=>A.small)).app (hf.map hi)).app (plot_sigma_snd hx)
def eval (W:I->Wire G) (i:I):Arr (pi W) (W i) :=
 if h:G.Small I/\Legal W then
  haveI:=h.1;have:=h.2
  MatZ.pick G (slot W h.2 i) (slotLO h.2 i)
 else 0
def single (W:I->Wire G) (i:I):Arr (W i) (pi W) :=
 (eval W i).transpose
def tuple {A:Wire G} {W:I->Wire G} (f:∀ i,Arr A (W i)):Arr A (pi W) :=
 if h:G.Small I/\Legal W/\Legal f then
  haveI:=h.1;have:=h.2.1;have:=h.2.2
  ⟨λz=>f (splitSlot W h.2.1 z).1 (splitSlot W h.2.1 z).2,tupleLO h.2.1 h.2.2⟩
 else 0
def diag (I:NSA.Obj.{0}) (A:Wire G):Arr A (pi (λ _:I=>A)) :=
 tuple (λ _=>id A)
def subtotal (A:Wire G) (p:IPred I):Arr (pi (λ _:I=>A)) A :=
 (tuple (λi=>if i∈p then id A else 0)).transpose
lemma legal_eval:Legal (λI [G.Small I] => @eval G I):=by
 refine legal_fun λ _ bX0 bH0=>plot_fun λ _ bR1 bX1 bH1=>plot_fun λ _ bR2 bX2 bH2=>plot_fun λT bR3 i hi => ?_;let I:=λj=>bX0 (bR1 (bR2 (bR3 j)));have hI:Plot I:=(((bH0.reindex bR1).reindex bR2).reindex bR3);let m:=λj=>bX1 (bR2 (bR3 j));have hm:Plot m:=((bH1.reindex bR2).reindex bR3);let W:=λj=>bX2 (bR3 j);have hW:Plot W:=(bH2.reindex bR3)
 have:∀ j,G.Small (I j):=m
 have eq:(λj=>eval (W j) (i j)) =
   (λj=>MatZ.pick G (slot (W j) (hW.legal j) (i j)) (slotLO (hW.legal j) _)):=by
  funext j;rw [eval,dite_eq_left ⟨m j,hW.legal j⟩]
 change Plot (λj=>eval (W j) (i j))
 rw [eq]
 exact ((((((MatZ.legal_pick T).app (Wire.legal_ix.map (hW.app hi))).app
  (Wire.legal_ix.map ((((legal_pi T).app hI).app hm).app hW))).app
   (plot_proof λj=>(W j (i j)).small)).app (plot_proof λj=>(pi (W j)).small)).app
   (((((legal_slot T).app hI).app hW).app hm).app (plot_proof λj=>hW.legal j) |>.app hi)).app
  (plot_proof λj=>slotLO (hW.legal j) (i j))
lemma legal_tuple:Legal (λI [G.Small I] => @tuple G I):=by
 refine legal_fun λ _ bX0 bH0=>plot_fun λ _ bR1 bX1 bH1=>plot_fun λ _ bR2 bX2 bH2=>plot_fun λ _ bR3 bX3 bH3=>plot_fun λT bR4 f hf => ?_;let I:=λj=>bX0 (bR1 (bR2 (bR3 (bR4 j))));have hI:Plot I:=((((bH0.reindex bR1).reindex bR2).reindex bR3).reindex bR4);let m:=λj=>bX1 (bR2 (bR3 (bR4 j)));have hm:Plot m:=(((bH1.reindex bR2).reindex bR3).reindex bR4);let A:=λj=>bX2 (bR3 (bR4 j));have hA:Plot A:=((bH2.reindex bR3).reindex bR4);let W:=λj=>bX3 (bR4 j);have hW:Plot W:=(bH3.reindex bR4)
 have:∀ j,G.Small (I j):=m
 have eq:(λj=>tuple (f j)) =
   (λj=>(⟨λz=>f j (splitSlot (W j) (hW.legal j) z).1 (splitSlot (W j) (hW.legal j) z).2,
    tupleLO (hW.legal j) (hf.legal j)⟩:Arr (A j) (pi (W j)))):=by
  funext j;rw [tuple,dite_eq_left ⟨m j,hW.legal j,hf.legal j⟩]
 change Plot (λj=>tuple (f j))
 rw [eq]
 refine ((((((MatZ.legal_mk T).app (Wire.legal_ix.map ((((legal_pi T).app hI).app hm).app hW))).app
  (Wire.legal_ix.map hA)).app (plot_proof λj=>(pi (W j)).small)).app
  (plot_proof λj=>(A j).small)).app ?_).app
   (plot_proof λj=>tupleLO (hW.legal j) (hf.legal j))
 refine plot_fun λU r z hz => ?_
 have hx:=(((((legal_splitSlot T).app hI).app hW).app hm).app
  (plot_proof λj=>hW.legal j)).reindex r |>.app hz
 have hi:=plot_sigma_fst hx
 exact ((((((MatZ.legal_entry U).app (Wire.legal_ix.map ((hW.reindex r).app hi))).app
  (Wire.legal_ix.map (hA.reindex r))).app (plot_proof λq=>(W (r q) (splitSlot _ (hW.legal (r q)) (z q)).1).small)).app
   (plot_proof λq=>(A (r q)).small)).app ((hf.reindex r).app hi)).app (plot_sigma_snd hx)
lemma legal_single:Legal (λI [G.Small I] => @single G I):=by unfold single;exact λI=>plot_fun λJ r x a=>plot_fun λJ_1 r x_1 a_1=>plot_fun λJ_2 r_1 x_2 a_2=>plot_fun λJ_3 r_2 x_3 a_3=>Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (MatZ.legal_transpose J_3) (Plot.app (Wire.legal_ix J_3) (Plot.app (Plot.app (Plot.asLegal a_2 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))) a_3))) (Plot.app (Wire.legal_ix J_3) (Plot.app (Plot.app (Plot.app (legal_pi J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (plot_proof λi=>x_1 (ieval r_1 (ieval r_2 i)))) (Plot.app (Plot.asLegal a_2 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (plot_proof λi=>(λ{G:Scale} {I:Obj} (W:NSA.Obj.El I->Wire G) (i:NSA.Obj.El I)=>(W i).small) (x_2 (ieval r_2 i)) (x_3 i))) (plot_proof λi=>(λ{G:Scale} {I:Obj} (W:NSA.Obj.El I->Wire G)=>(pi W).small) (x_2 (ieval r_2 i)))) (Plot.app (Plot.app (Plot.app (Plot.app (legal_eval J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (plot_proof λi=>x_1 (ieval r_1 (ieval r_2 i)))) (Plot.app (Plot.asLegal a_2 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))) a_3)
lemma legal_diag:Legal (λI [G.Small I] => @diag G I):=by
 refine legal_fun λP I hI=>plot_fun λQ r m hm=>plot_fun λT t A hA => ?_
 have i:=(hI.reindex r).reindex t
 have w:Plot (λq=>λ _:I (r (t q))=>A q):=plot_fun λ _ x _ _=>hA.reindex x
 exact (((((legal_tuple T).app i).app (hm.reindex t)).app hA).app w).app
  (plot_fun λ _ x _ _=>legal_id.map (hA.reindex x))
lemma legal_subtotal:Legal (λI [G.Small I] => @subtotal G I):=by
 refine legal_fun λP I hI=>plot_fun λQ r m hm=>plot_fun λR v A hA =>
  plot_fun λT u p hp => ?_
 have a:=hA.reindex u
 have i:=((hI.reindex r).reindex v).reindex u
 have b:=(hm.reindex v).reindex u
 have w:Plot (λq=>λ _:I (r (v (u q)))=>A (u q)):=plot_fun λ _ x _ _=>a.reindex x
 have x:=Wire.legal_ix.map a
 have y:=Wire.legal_ix.map ((((legal_pi T).app i).app b).app w)
 exact (((((MatZ.legal_transpose T).app y).app x).app
  (plot_proof _)).app (plot_proof _)).app
  (((((legal_tuple T).app i).app b).app a).app w |>.app
   (plot_fun λU s t ht=>plot_ite
    (legal_truth.map ((((legal_ieval U).app (i.reindex s)).app (legal_auto (fixed Prop) U)).app
     (hp.reindex s) |>.app ht))
    (legal_id.map (a.reindex s))
    (((((MatZ.legal_zero U).app (x.reindex s)).app (x.reindex s)).app
     (plot_proof _)).app (plot_proof _))))
variable [G.Small I] {A B:Wire G} {W:I->Wire G}
lemma eval_eq_pick (h:Legal W) (i:I) :
  eval W i=MatZ.pick G (slot W h i) (slotLO h i):=by
 rw [eval,dite_eq_left ⟨inferInstance,h⟩]
lemma tuple_slot (h:Legal W) {f:∀ i,Arr A (W i)}
  (hf:Legal f) (i:I) (j k) :
  tuple f (slot W h i j) k=f i j k:=by
 rw [tuple,dite_eq_left ⟨inferInstance,h,hf⟩]
 exact congrArg (λx:Σ i,(W i).ix=>f x.1 x.2 k) (splitSlot_slot W h i j)
lemma eval_tuple {f:∀ i,Arr A (W i)} {i:I}
  (h:Legal W) (hf:Legal f) :
  (eval W i).comp (tuple f)=f i:=by
 refine MatZ.eq_of_entries λj k => ?_
 rw [eval_eq_pick h,MatZ.pick_comp_entry,tuple_slot h hf]
lemma eval_single_self (h:Legal W) (i:I) :
  (eval W i).comp (single W i)=id _:=by
 refine MatZ.eq_of_entries λj k => ?_
 simp [single,eval_eq_pick h,id]
lemma eval_single_ne (h:Legal W) {i j:I} (ne:j≠i) :
  (eval W j).comp (single W i)=0:=by
 refine MatZ.eq_of_entries λ _ _ => ?_
 simp [single,eval_eq_pick h,slot_ne _ _ ne]
abbrev copy (A:Wire G) (i:I):=slot (λ _=>A) (by exact λI_1=>plot_fun λJ r x a=>legal_auto A J) i
lemma subtotal_copy (p:IPred I) (j) (i:I) (k) :
  subtotal A p j (copy A i k)=if i∈p/\k=j then 1 else 0:=by
 rw [subtotal,MatZ.transpose_entry,copy,tuple_slot (W:=λ _:I=>A) (f:=λi=>if i∈p then id A else 0) (legalK _) (by exact λI_1=>plot_fun λJ r x a=>plot_ite (Plot.app (legal_truth J) (Plot.app (legal_ieval_const p J) a)) (legal_auto (id A) J) (legal_auto 0 J))]
 by_cases h:i∈p <;> simp [h,id]
lemma subtotal_empty :
  subtotal (I:=I) A IPred.emptyP=0:=by
 refine MatZ.eq_of_entries λj z => ?_
 obtain ⟨i,k,rfl⟩:=slot_cases _ (by exact λI_1=>plot_fun λJ r x a=>legal_auto A J) z
 rw [subtotal_copy];simp
lemma subtotal_plus (A:Wire G) {p:IPred I} {i:I} (hi:i∉p) :
   subtotal A (IPred.plus i p)=eval (λ _=>A) i+subtotal A p:=by
 refine MatZ.eq_of_entries λj z => ?_
 obtain ⟨i',k,rfl⟩:=slot_cases _ (by exact λI_1=>plot_fun λJ r x a=>legal_auto A J) z
 rw [MatZ.add_entry,subtotal_copy,subtotal_copy,eval_eq_pick (by exact λI_1=>plot_fun λJ r x a=>legal_auto A J),MatZ.pick_entry]
 by_cases h:i'=i
 · subst i';rw [slot_inj (λ _=>A) (legalK _)];simp [hi,eq_comm]
 · rw [ite_eq_right (slot_ne (λ _=>A) (legalK _) (Ne.symm h) _ _)]
   simp [h]
abbrev codiag (I:NSA.Obj.{0}) (A:Wire G):=subtotal (I:=I) A IPred.fullP
lemma codiag_copy (j) (i:I) (k) :
  codiag I A j (copy A i k)=if j=k then 1 else 0:=by
 rw [subtotal_copy];simp [eq_comm]
lemma codiag_single (A:Wire G) (i:I) :
  (codiag I A).comp (single (λ _=>A) i)=id _:=by
 refine MatZ.eq_of_entries λj k => ?_
 rw [single,eval_eq_pick (by exact λI_1=>plot_fun λJ r x a=>legal_auto A J),MatZ.comp_pick_transpose_entry,codiag_copy,id,MatZ.id_entry]
lemma block_copy (f:Arr A B) (i i':I) (j k) :
   tuple (W:=λ _=>B) (λi=>f.comp (eval (λ _=>A) i))
    (copy B i' j) (copy A i k)=if i'=i then f j k else 0:=by
 have hd:Legal (λi:I=>f.comp (eval (λ _=>A) i)):=by
   refine legal_fun λT t h => ?_
   have e:=((((legal_eval T).app (legal_auto I T)).app (plot_proof λ _ => ‹G.Small I›)).app
    (legalK (X:=I.El) A T)).app h
   exact ((((((((MatZ.legal_comp T).app (legal_auto B.ix T)).app
     (legal_auto A.ix T)).app (legal_auto (pi λ _:I=>A).ix T)).app
      (plot_proof λ _=>B.small)).app (plot_proof λ _=>A.small)).app
       (plot_proof λ _=>(pi λ _:I=>A).small)).app (legal_auto f T)).app e
 rw [tuple_slot (W:=λ _:I=>B) (f:=λi=>f.comp (eval (λ _=>A) i)) (legalK _) hd,
   eval_eq_pick (legalK _),MatZ.comp_entry,
   Integer.sum_eq_single k _ _ _]
 · rw [MatZ.pick_entry]
   by_cases h:i'=i
   · subst i';simp [copy,slot_inj (λ _=>A) (legalK _)]
   · rw [ite_eq_right (slot_ne (λ _=>A) (legalK _) h _ _),mul_zero,ite_eq_right h]
 · intro k' hk
   rw [MatZ.pick_entry,ite_eq_right,mul_zero]
   by_cases h:i'=i
   · subst i';exact mt (slot_inj ..).mp hk
   · exact slot_ne (λ _=>A) (legalK _) h _ _
 · refine legal_fun λT _ t => ?_
   exact ((Integer.legal_mul T).app (((f.legal T).app (legal_auto j T)).app t)).app
    ((((MatZ.pick G (slot (λ _=>A) (legalK _) i') (slotLO (legalK _) i')).legal T).app t).app
      (legal_auto (copy A i k) T))
lemma comp_codiag (f:Arr A B) :
   f.comp (codiag I A) =
     (codiag I B).comp (tuple (λi=>f.comp (eval (λ _=>A) i))):=by
 refine MatZ.eq_of_entries λj z => ?_
 obtain ⟨i,k,rfl⟩:=slot_cases _ (by exact λI_1=>plot_fun λJ r x a=>legal_auto A J) z
 trans f j k
 · rw [MatZ.comp_entry,Integer.sum_eq_single k _ _ _,codiag_copy,ite_eq_left rfl,mul_one]
   · intro k' h;rw [codiag_copy,ite_eq_right h,mul_zero]
   · exact λI_1=>plot_fun λJ r x a=>Plot.app (Plot.app (Integer.legal_mul J) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (MatZ.legal_entry J) (legal_auto B.ix J)) (legal_auto A.ix J)) (plot_proof λi=>B.small)) (plot_proof λi=>A.small)) (legal_auto f J)) (legal_auto j J)) a)) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (MatZ.legal_entry J) (legal_auto A.ix J)) (legal_auto (pi λx=>A).ix J)) (plot_proof λi=>A.small)) (plot_proof λi=>(pi λx=>A).small)) (legal_auto (codiag I A) J)) a) (legal_auto (slot (λx=>A) (λI_2=>plot_fun λJ r x a=>legal_auto A J) i k) J))
 · rw [MatZ.comp_entry,Integer.sum_eq_single (copy B i j) _ _ _,
     codiag_copy,ite_eq_left rfl,one_mul,block_copy,ite_eq_left rfl]
   · intro z h
     obtain ⟨i',j',rfl⟩:=slot_cases _ (by exact λI_1=>plot_fun λJ r x a=>legal_auto B J) z
     rw [codiag_copy,block_copy]
     by_cases e:i'=i
     · subst i';rw [ite_eq_right (by rintro rfl;exact h rfl),zero_mul]
     · rw [ite_eq_right e,mul_zero]
   · exact λI_1=>plot_fun λJ r x a=>Plot.app (Plot.app (Integer.legal_mul J) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (MatZ.legal_entry J) (legal_auto B.ix J)) (legal_auto (pi λx=>B).ix J)) (plot_proof λi=>B.small)) (plot_proof λi=>(pi λx=>B).small)) (legal_auto (codiag I B) J)) (legal_auto j J)) a)) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (MatZ.legal_entry J) (legal_auto (pi λx=>B).ix J)) (legal_auto (pi λx=>A).ix J)) (plot_proof λi=>(pi λx=>B).small)) (plot_proof λi=>(pi λx=>A).small)) (legal_auto (tuple λi=>MatZ.comp f (eval (λx=>A) i)) J)) a) (legal_auto (slot (λx=>A) (λI_2=>plot_fun λJ r x a=>legal_auto A J) i k) J))
end Little
end OAI.NumberTheory.RankCircuits.HX
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open OAI.NumberTheory.RankCircuits.NSA
namespace OAI.NumberTheory.RankCircuits.HX
open NSA
variable {G:Scale} {kx:Sig G} {C:HX G kx} {s:Obs G} {I J K:NSA.Obj.{0}}
open IPred
def before₀ (ι:Type) (i:ι) (j:ι):Prop :=
 letI:LinearOrder ι:=WellOrderingRel.isWellOrder.linearOrder
 j < i
def before (i:I):IPred I:=(by refine (imB1 (adB1 (adB1 start I) i) _).pick ?_;exact (λρ=>before₀ ρ.1.2 ρ.2))
@[simp] theorem not_before (i:I):i∉before i:=by
 (refine (askSt (adB1 (adB1 start I) i) _).use ?_;rintro ⟨⟨_,I⟩,i⟩)
 let:LinearOrder I:=WellOrderingRel.isWellOrder.linearOrder
 unfold before₀
 exact lt_irrefl _
variable [G.Small I]
lemma sum_before (f:IPred I->G.R) (hf:Legal f:=by assumption) :
    Scale.sum (λi=>f (before i) - f (plus i (before i))) =
     f emptyP - f fullP:=by
  have t:=sum_chain before not_before
    (by
     intro i j k
     (refine (askSt (adB1 (adB1 (adB1 (adB1 start I) i) j) k) _).use ?_
      rintro ⟨⟨⟨⟨_,I⟩,i⟩,j⟩,k⟩)
     let:LinearOrder I:=WellOrderingRel.isWellOrder.linearOrder
     unfold before₀
     exact lt_trans)
    (by
     intro i j
     (refine (askSt (adB1 (adB1 (adB1 start I) i) j) _).use ?_
      rintro ⟨⟨⟨_,I⟩,i⟩,j⟩)
     let:LinearOrder I:=WellOrderingRel.isWellOrder.linearOrder
     unfold before₀
     exact λa b=>le_antisymm (le_of_not_gt b) (le_of_not_gt a))
    (λp => -f p) (legal_fun λP _ h=>Transfer.Prog.plot_read _ _ _
     (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (legal_auto Transfer.Prog.empty P)
       (legal_auto I P)) h)) (legal_fun λ _ _ h=>Scale.legal_neg.map (hf.map h))
  simpa only [neg_sub_neg] using t
namespace Obj.Sub
variable {A:I->C.Obj} (T:((HX.Obj.pi (λi=>A i))).Sub)
open Classical in
def tail (p:IPred I):=T⊓pi (λi=>if i∈p then ⊥ else ⊤)
def fragment (i:I):(A i).Sub :=
 (Hom.eval _ i).image (T.tail (before i))
lemma legal_tail:Legal (@tail G kx C):=by
 classical
 refine legal_fun λP I hI=>plot_fun λQ r m hm=>plot_fun λR v A hA =>
  plot_fun λS u B hB=>plot_fun λT w p hp => ?_
 have i:=(((hI.reindex r).reindex v).reindex u).reindex w
 have m':=((hm.reindex v).reindex u).reindex w
 have a:=(hA.reindex u).reindex w
 have x:=(((Obj.legal_pi T).app i).app m').app a
 exact (((legal_inf T).app x).app (hB.reindex w)).app
  (((((legal_pi T).app i).app m').app a).app (plot_fun λU s _ h =>
   plot_ite (legal_truth.map (((((legal_ieval U).app (i.reindex s)).app
    (legal_auto (fixed Prop) U)).app (hp.reindex s)).app h))
   (legal_bot.map ((a.reindex s).app h)) (legal_top.map ((a.reindex s).app h))))
lemma legal_fragment:Legal (@fragment G kx C):=by
 refine legal_fun λP I hI=>plot_fun λQ r m hm=>plot_fun λR v A hA =>
  plot_fun λS u B hB=>plot_fun λT w j hj => ?_
 have i:=(((hI.reindex r).reindex v).reindex u).reindex w
 have m':=((hm.reindex v).reindex u).reindex w
 have a:=(hA.reindex u).reindex w
 have x:=(((Obj.legal_pi T).app i).app m').app a
 have e:=((((Hom.legal_eval T).app i).app m').app a).app hj
 have d:Plot (λq=>before (j q)):=Transfer.Prog.plot_read ((ρ:(_:PUnit.{1})×Type)×ρ.2) (λρ=>ρ.1.2->Prop) (λρ=>before₀ _ ρ.2)
  (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (legal_auto Transfer.Prog.empty T) i) hj)
 exact ((((Hom.legal_image T).app x).app (a.app hj)).app e).app
  (((((legal_tail T).app i).app m').app a).app (hB.reindex w) |>.app d)
lemma tail_fullP:T.tail fullP = ⊥ := by simp [tail]
lemma tail_emptyP (hA:Legal A:=by assumption):T.tail emptyP=T:=by
  simp [tail,pi_top hA]
lemma tail_le (p:IPred I):T.tail p<=T:=inf_le_left
lemma fragment_mono {T W:((HX.Obj.pi (λi=>A i))).Sub} (h:T<=W) (i:I) :
  T.fragment i<=W.fragment i :=
 (Hom.eval _ i).image_mono (inf_le_inf h le_rfl)
lemma mem_tail {p:IPred I} {x:((HX.Obj.pi (λi=>A i))).El ⊤} (hA:Legal A:=by assumption) :
    ((T.tail p).contains x)↔((T).contains x) /\ ∀ i∈p,x.eval i=0:=by
  classical
  have hU:Legal (λi=>if i∈p then (⊥ : (A i).Sub) else ⊤):=by
    refine legal_fun λP x h=>plot_ite ?_ ?_ ?_
    · exact legal_truth.map ((legal_ieval_const p).map h)
    · exact legal_bot.map (hA.map h)
    · exact legal_top.map (hA.map h)
  simp (disch:=assumption) [tail]
  congr! with i
  split <;> simp [*]
lemma tail_plus (i:I) (p:IPred I) (hA:Legal A:=by assumption) :
    T.tail (plus i p)=T.tail p⊓(Hom.eval _ i).ker:=by
  apply Obj.Sub.ext;intro x
  simp (disch:=assumption) [mem_tail,or_imp,forall_and]
  tauto
lemma inject_tail_pi (U:∀ i,(A i).Sub) (i:I)
  (hA:Legal A:=by assumption) (hU:Legal U:=by assumption) :
  (Hom.single A i).image (U i)<=(pi U).tail (before i):=by
 rw [Hom.image_le_iff]
 intro x hx
 exact (mem_tail _ hA).mpr ⟨(Hom.single_mem_pi hA hU).mpr hx,
  λj hj=>Hom.eval_single_of_ne (by rintro rfl;simp at hj) hA⟩
lemma fragment_pi (U:∀ i,(A i).Sub) (i:I)
   (hA:Legal A:=by assumption) (hU:Legal U:=by assumption) :
   (pi U).fragment i=U i:=by
 apply le_antisymm
 · exact le_trans ((Hom.eval _ i).image_mono (tail_le ..)) (Hom.image_eval_pi hA hU).le
 · have h:=(Hom.eval _ i).image_mono (inject_tail_pi U i hA hU)
   have e:(Hom.eval A i).comp (Hom.single A i)=Hom.id _:=by
    apply Hom.ext;intro x;simp (disch:=assumption)
   rwa [←Hom.image_comp,e,Hom.id_image] at h
end Sub
end Obj
end HX
end OAI.NumberTheory.RankCircuits
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA
open Pin21
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX
open ScaleSeq
lemma qJc {G:Scale} {kx:Sig G} {C:HX G kx} {X:C.Obj} (U:X.Sub) :
  (Hom.id X).image U=U:=by
 apply Obj.Sub.ext;intro;simp [Hom.mem_image]
namespace Sheets
variable {plain:Bool} (z:Sheets plain)
lemma zqe {U V} (h:U<=V) (x) :
  z.restrict U x<=z.restrict V x:=by
 rw [← Obj.Sub.zone_le]
 exact sup_le_sup (inf_le_inf h le_rfl) le_rfl
lemma mass_mono {U V} (h:U<=V):z.mass U<=z.mass V :=
 Obj.Sub.dim_mono (z.zqe h 1)
lemma mass_nonneg (U):0<=z.mass U:=Obj.Sub.dim_nonneg _
lemma zPp {U} (h:z.den<=U) (x) :
  (z.restrict U x).zone=U⊓z.v x :=
 sup_eq_left.mpr (le_inf h (z.V x).le)
lemma zPo (z:Sheets true) (U x) :
  (z.restrict U x).zone=U⊓z.v x :=
 z.zPp bot_le x
end Sheets
open OAI.NumberTheory.RankCircuits.HX.Obj
namespace Plates
variable {plain:Bool} (z:Plates plain)
lemma qPA:Legal (@onDouble plain z):=by unfold onDouble;exact λI=>plot_fun λJ r x a=>plot_fun λJ_1 r x_1 a=>plot_fun λJ_2 r_1 x_2 a=>Plot.app (Plot.app (legal_hull J_2) (Plot.app (Plot.app (Sheets.legal_V₂ z.toSheets J_2) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))))) (Plot.app (Plot.app (Plot.app (Chassis.legal_red₂ z.toChassis J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (legal_wire J_2) (Plot.app (Plot.app (Sheets.legal_V₂ z.toSheets J_2) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))))) (Plot.app (Plot.app (Sub.legal_zone J_2) (Plot.app (Sheets.legal_V z.toSheets J_2) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) ‹Plot x_2›))
lemma zPi {x} (p) (U:(z.V x).Sub) :
  (z.onDouble p U).zone=z.red₂ p U.zone:=by
 change _⊓z.red₂ p (z.v x)⊔z.den₂ p=_
 rw [inf_eq_left.mpr (z.Q.red_mono p U.hi), <- z.red_den,
  sup_eq_left.mpr (z.Q.red_mono p U.lo)]
lemma zan {x} (p) {U V:(z.V x).Sub} (h:U<=V) :
  z.onDouble p U<=z.onDouble p V:=by
 rw [← Sub.zone_le,z.zPi,z.zPi]
 exact z.Q.red_mono _ (Sub.zone_le.mpr h)
lemma qDi {p x} (hp:z.Has p) (U:(z.V x).Sub) :
  (z.onDouble p U).Free (2*z.B) U.dim:=by
 rw [← Sub.free_obj]
 let D:(z.onDouble p U).zone.obj.Sub:=⟨z.den₂ p,bot_le,(z.onDouble p U).lo⟩
 have d:D.obj.Free (2*z.B) z.den.dim:=by
  change (z.den₂ p).obj.Free _ _
  rw [← z.red_den]
  exact z.free_red₂ hp _
 have u:(z.onDouble p U).zone.obj.Free (2*z.B) U.zone.dim:=by
  rw [z.zPi]
  exact z.free_red₂ hp _
 exact (Sub.free_obj.mp d).quo u
lemma zaq {x} (p) {U V:(z.V x).Sub} (h:U<=V) :
  z.onMiddle p U<=z.onMiddle p V :=
 drip_mono (z.slice x p) (z.zan p h)
lemma zOy (x p):Wrap (z.slice x p) z.B:=wrap_crop z.B_pos.le _
lemma qDj {p x} (hp:z.Has p) (U:(z.V x).Sub) :
  (z.onMiddle p U).Free z.B U.dim :=
 (z.zOy x p).free_drip (z.free_V₂_dim hp _) (z.qDi hp _)
variable [SectionPage z]
lemma zap {x y A} (h:z.Pass x y A) {p} (hp:z.Has p)
  {U V} (e:(z.vx x y A).image U<=V) :
  (z.vy₂ p x y A).image (z.onDouble p U)<=z.onDouble p V:=by
 obtain ⟨i,xi⟩:=z.vx_desc h
 obtain ⟨j,yj⟩:=z.vy₂_desc hp h
 rw [← Sub.zone_le,xi,i.zone_image] at e
 rw [← Sub.zone_le,yj,j.zone_image]
 refine sup_le ?_ (z.onDouble p V).lo
 rw [z.zPi,z.zPi]
 exact z.Q.red_carries _ _ _ _ (le_sup_left.trans e)
lemma qXP {p} (hp:z.Has p) {x y A} (h:z.Pass x y A) :
  Mounts (z.vy₂ p x y A) (z.vy p x y A) (z.slice x p) (z.slice y p) :=
 z.slice_vy hp h
end Plates
namespace Plates
variable (z:Plates true)
def bind₂ (U:z.C.Zone z.w) (p) (x):=z.onDouble p (z.restrict U x)
def bind (U:z.C.Zone z.w) (p) (x):=z.onMiddle p (z.restrict U x)
lemma legal_bind₂:Legal z.bind₂:=by unfold bind₂;exact λI=>plot_fun λJ r x a=>plot_fun λJ_1 r x_1 a=>plot_fun λJ_2 r_1 x_2 a=>Plot.app (Plot.app (Plot.app (qPA z J_2) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) ‹Plot x_2›) (Plot.app (Plot.app (Sheets.legal_restrict z.toSheets J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) ‹Plot x_2›)
lemma bind₂_mono {U V} (h:U<=V) (p x) :
  z.bind₂ U p x<=z.bind₂ V p x :=
 z.zan p (z.zqe h x)
lemma qiR {U V} (h:U<=V) (p x) :
  z.bind U p x<=z.bind V p x :=
 z.zaq p (z.zqe h x)
end Plates
namespace Sync
variable {z:Plates true} {U} (u:Sync z U)
include u
variable {p:HPrime} {x y:(fixed ℝ)}
lemma free_bind₂ (hp:z.Has p) (hx:z.Width x) :
  (z.bind₂ U p x).Free (2*z.B) (z.mass U*z.G.res x):=by
 rw [← u.dim_restrict hx]
 exact z.qDi hp _
lemma qDc (hp:z.Has p) (hx:z.Width x) :
  (z.bind U p x).Free z.B (z.mass U*z.G.res x):=by
 rw [← u.dim_restrict hx]
 exact z.qDj hp _
variable [Rooted z]
lemma vx {A} (h:z.Pass x y A) :
  (z.vx x y A).image (z.restrict U x)<=z.restrict U y:=by
 rw [Hom.image_le]
 intro _ a ha
 obtain ⟨b,hb,_,rfl⟩:=Obj.mem_hull.mp ha
 rw [Hom.mem_preimage,z.vx_view h]
 exact Obj.mem_hull.mpr ⟨_,u.track A (Zone.act_mem_image _ hb),_,rfl⟩
lemma vy₂ (hp:z.Has p) {A} (h:z.Pass x y A) :
  (z.vy₂ p x y A).image (z.bind₂ U p x)<=z.bind₂ U p y :=
 z.zap h hp (u.vx h)
lemma vy (hp:z.Has p) {A} (h:z.Pass x y A) :
  (z.vy p x y A).image (z.bind U p x)<=z.bind U p y :=
 (z.qXP hp h).drip_le (u.vy₂ hp h)
lemma qyu {s} (hs:z.Live s) (hx:z.Width x) (h:(AlmostLE z.sharp.v s.mu x)) :
  (z.ev s x).image (z.restrict U x)=z.restrict U s.mu:=by
 apply le_antisymm (u.ev hs hx)
 have i:=(z.ev s x).image_mono (u.vx (hs.mu.pass hx h))
 rwa [← Hom.image_comp,z.ev_large hs hx h,qJc] at i
end Sync
end RankCircuits.Square
namespace RFS
open OAI.NumberTheory.RankCircuits NSA Growth ScaleSeq XTR
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
structure Pod where
 p:Concert
 hall:OAI.NumberTheory.RFS.Init.Hall
universe u
namespace Pod
variable (d:Pod)
abbrev Index:=d.hall.I
def gate:Gate →* (HPerm d.Index) where
 toFun g:=d.hall.move (std g)
 map_one':=d.hall.move_one
 map_mul':=d.hall.move_mul
abbrev Letter:NSA.Obj.{0}:=(ProdObj (Temp d.p.I) (((ProdObj (Lane d.p.I lanes) (fixed ℝ)))))
abbrev Input:NSA.Obj.{0}:=(Arr d.Index d.Letter)
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} {V:C.Obj}
abbrev sub (c:d.p.Book V) (a:d.Letter):V.Sub :=
 (c.flag (ifst a) (ifst (isnd a))).cut (isnd (isnd a))
lemma legal_sub (c:d.p.Book V):Legal (d.sub c):=by
 unfold sub;exact λI=>plot_fun λJ r x a=>Plot.app (Plot.app (Plot.app (HX.Obj.Flag.legal_cut J) (legal_auto V J)) (Plot.app (Plot.app (c.legal J) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto (Transfer.Prog.push ((_:PUnit.{1})×Type) (λρ=>Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (λρ=>Type) (GermKit.U.standard Type) Transfer.Prog.empty (Temp d.p.I)) (ProdObj (Lane d.p.I lanes) (fixed ℝ))) J) ‹Plot x›))) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto (Transfer.Prog.push ((_:PUnit.{1})×Type) (λρ=>Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (λρ=>Type) (GermKit.U.standard Type) Transfer.Prog.empty (Lane d.p.I lanes)) (fixed ℝ)) J) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto (Transfer.Prog.push ((_:PUnit.{1})×Type) (λρ=>Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (λρ=>Type) (GermKit.U.standard Type) Transfer.Prog.empty (Temp d.p.I)) (ProdObj (Lane d.p.I lanes) (fixed ℝ))) J) ‹Plot x›)))))) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto (Transfer.Prog.push ((_:PUnit.{1})×Type) (λρ=>Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (λρ=>Type) (GermKit.U.standard Type) Transfer.Prog.empty (Lane d.p.I lanes)) (fixed ℝ)) J) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto (Transfer.Prog.push ((_:PUnit.{1})×Type) (λρ=>Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (λρ=>Type) (GermKit.U.standard Type) Transfer.Prog.empty (Temp d.p.I)) (ProdObj (Lane d.p.I lanes) (fixed ℝ))) J) ‹Plot x›))))
structure Leaves (c:d.p.Book V) (L:Type*) [RankLat L] where
 dim_pos:0<V.dim
 action:GateAction L
 cheap:CompleteSublattice L
 leaf:d.Input->L
 mem:∀ a,leaf a∈cheap
 length (a b):len (leaf a⊓leaf b)=total L *
  sts ((ravg λi=>(d.sub c (a i)⊓d.sub c (b i)).dim)/V.dim)
 equivariant (g:Gate) (a b:d.Input):(∀ i,b (d.gate g i)=a i) →
  action g (leaf a)=leaf b
def Works:Prop:=∀
 {G:Scale} {κ:HX.Sig G} {C:HX G κ} {V:C.Obj} {c:d.p.Book V}
 {X:Type u} [Flags X] (s:d.Leaves c (Conjectures.Bsd.SeedC03.HeckeWeil.AR.Obj X)),
  ∃ m:Meter X,m.action=s.action /\ ∀ z t,cut (m.eval z) t∈s.cheap
end Pod
class PodTheory:Prop where
 exists_works:∃ d:Pod,d.Works.{u}
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS.Pod
open OAI.NumberTheory.RankCircuits NSA Growth ScaleSeq XTR
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
abbrev Window:=Finset ℕ
abbrev Perm (T:Window):=Equiv.Perm (T->Bool)
namespace Window
open Classical
variable (T:Window)
def render (g:Gate):Perm T :=
 if h:g.On T then (Reg.raw T).lower h else 1
lemma qfo {g:Gate} (hg:g.On T) (w:TapeBits) :
  T.render g (λi=>w i)=λ(i:T)=>g w i:=by
 rw [render,dite_eq_left hg];exact (Reg.raw T).lower_apply hg w
lemma zpg:T.render 1=1:=by
 ext x i
 obtain ⟨w,rfl⟩:=(Reg.raw T).surjective x
 exact congrFun (T.qfo (Gate.on_one _) w) i
lemma zpf {g h:Gate} (hg:g.On T) (hh:h.On T) :
  T.render (g*h)=T.render g*T.render h:=by
 ext x i
 obtain ⟨w,rfl⟩:=(Reg.raw T).surjective x
 rw [Reg.raw_apply,Equiv.Perm.mul_apply,T.qfo (hg.mul hh),
  T.qfo hh,T.qfo hg]
 rfl
def readout (a:Vec) (i:T):ℝ:=a i
lemma zLN (a b:Vec) (h:(a - b).support ⊆ T) :
  Real.log 2 * ∑' i,(T.readout a i - T.readout b i)^2=varianceBits (a - b):=by
 rw [varianceBits_eq h,tsum_fintype]
 exact congrArg (Real.log 2 * ·) (T.sum_attach (λi=>(a i - b i)^2))
def keys (neg:Bool) (A:Window):Set ℕ :=
 if neg then (A:Set ℕ)ᶜ else A
def qLN (neg:Bool) (A:Window):Finset T :=
 Finset.univ.filter (λi => ↑i∈keys neg A)
def qep (u:Finset T) (x y:T->Bool):Prop :=
 ∀ i∈u,x i=y i
def pad (x:T->Bool) (i:ℕ):Bool :=
 if h:i∈T then x ⟨_,h⟩ else false
lemma pad_eq (x:T->Bool) (i:T):T.pad x i=x i:=by
 simp [pad,i.2]
lemma qeo (neg:Bool) (A:Window) (x y) :
   Agree (keys neg A) (T.pad x) (T.pad y)↔T.qep (T.qLN neg A) x y:=by
 constructor
 · intro h i hi
   simpa only [T.pad_eq] using h i (Finset.mem_filter.mp hi).2
 · intro h i hi;unfold pad
   split
   · exact h _ (by simpa [qLN])
   · rfl
lemma zb1 {g:Gate} (hg:g.On T) (x) :
  g (T.pad x)=T.pad (T.render g x):=by
 ext i
 unfold pad;split
 · simpa [pad] using! (congrFun (T.qfo hg (T.pad x)) ⟨i,‹_›⟩).symm
 · rw [hg.out];simp_all;assumption
variable (u v:Finset T) (p:Perm T)
private lemma card_le
  (h:∀ x y,T.qep u x y->T.qep v (p x) (p y)) :
  v.card<=u.card:=by
 let f:(T->Bool)->u->Bool:=λx i=>x i
 let g:(T->Bool)->v->Bool:=λx i=>p x i
 obtain ⟨q,hq⟩:=(Function.factorsThrough_iff (f:=f) g).mp λx y hxy =>
  funext λi=>h _ _ (λi hi=>congrFun hxy ⟨i,hi⟩) i i.2
 have hs:Function.Surjective g:=λy=>by
  refine ⟨p.symm (λi=>if hi:i∈v then y ⟨_,hi⟩ else false), ?_⟩
  ext i;simp [g]
 rw [hq] at hs
 simpa [pow_le_pow_iff_right₀] using Fintype.card_le_of_surjective q hs.of_comp
lemma qy4 (h:∀ x y,T.qep u x y↔T.qep v (p x) (p y)) :
  ∃ b:Equiv.Perm T, ∀ i,i∈u↔b i∈v:=by
 have ca:=T.card_le v u p.symm (by intro x y;rw [h];simp)
 let e:{i // i∈u} ≃ {i // i∈v} :=
  Fintype.equivOfCardEq (by simpa using ca.antisymm (T.card_le u v p (h · · |>.mp)))
 exact ⟨e.extendSubtype,λi =>
  ⟨e.extendSubtype_mem i,not_imp_not.mp (e.extendSubtype_not_mem i)⟩⟩
def totalVec (neg:Bool) (A:Window):Vec:=if neg then -ones A else ones A
@[simp] lemma qVV (i:T) (A:Window) (neg) :
 i∈T.qLN neg A ↔ ↑i∈keys neg A:=by simp [qLN]
lemma zCI (neg) (A B:Window) {g:Gate} (hg:g.On T)
   (h:∀ x y,Agree (keys neg A) x y↔Agree (keys neg B) (g x) (g y)) :
   ∃ (b:Equiv.Perm T) (q:Perm T),
    T.render g=q*Equiv.arrowCongr b (Equiv.refl _) ∧
    (λi=>T.readout (totalVec neg A) (b.symm i))=T.readout (totalVec neg B) ∧
    (∀ x y,T.qep (T.qLN neg B) (q x) (q y)↔T.qep (T.qLN neg B) x y):=by
 have ht x y:T.qep (T.qLN neg A) x y ↔
    T.qep (T.qLN neg B) (T.render g x) (T.render g y):=by
   rw [← T.qeo,h,T.zb1 hg,T.zb1 hg,T.qeo]
 obtain ⟨b,hb⟩:=T.qy4 _ _ _ ht
 let π:Perm T:=Equiv.arrowCongr b (Equiv.refl _)
 refine ⟨b,T.render g*π⁻¹,(inv_mul_cancel_right _ π).symm, ?_, ?_⟩
 · ext i
   have k:=hb (b.symm i)
   cases neg <;> simp [keys,not_iff_not] at k <;> simp [readout,totalVec,ones_apply,k]
 · intro x y;rw [Equiv.Perm.mul_apply,Equiv.Perm.mul_apply, <- ht]
   change (∀ i∈T.qLN neg A,x (b i)=y (b i))↔_
   simp only [hb]
   symm;exact b.surjective.forall
end Window
end OAI.NumberTheory.RFS.Pod
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.NSA.Pin21
section
open OAI.NumberTheory.RankCircuits.Growth
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX
namespace Plates
variable {plain:Bool} (z:Plates plain) {o:Obs z.G}
lemma qVJ {s x y A} {a:z.C.Pin o (Knobs.prod z.w z.w)} :
   ((z.MM s x y A).contains a) ↔
    ∃ hx hy,z.br s A (z.ev s x ((z.V x).view a.fst hx)) =
     z.ev s y ((z.V y).view a.snd hy):=by
 unfold MM
 constructor
 · intro h
   have k:=(((z.ev s x).prod (z.ev s y)).preimage (z.br s A).graph).hi h
   rw [← Obj.Sub.view_mem (h:=k),Hom.mem_preimage,Hom.prod_apply,
    Hom.pair_mem_graph,Obj.El.view_fst,Obj.El.view_snd] at h
   exact ⟨_,_,h⟩
 · rintro ⟨hx,hy,e⟩
   rw [← Obj.Sub.view_mem (h:=Zone.mem_prod.mpr ⟨hx,hy⟩),Hom.mem_preimage,Hom.prod_apply,
    Hom.pair_mem_graph,Obj.El.view_fst,Obj.El.view_snd]
   exact e
lemma qVO {s x} {a:z.C.Pin o z.w} :
   (((z.ev s x).ker.zone).contains a) ↔ ∃ h,z.ev s x ((z.V x).view a h)=0:=by
 constructor
 · exact λh=>⟨(z.ev s x).ker.hi h,Hom.mem_ker.mp (Obj.Sub.view_mem.mpr h)⟩
 · rintro ⟨h,e⟩
   exact Obj.Sub.view_mem.mp (Hom.mem_ker.mpr e)
variable [Pages z]
lemma qbL {s} (hs:z.Live s) (x y) :
   z.MM s x y 0=(z.v x).prod (z.ev s y).ker.zone:=by
 apply Zone.ext;intro w
 rw [z.qVJ,z.br_zero hs,Zone.mem_prod,z.qVO]
 constructor
 · rintro ⟨hx,hy,h⟩
   rw [Hom.zero_apply] at h
   exact ⟨hx,hy,h.symm⟩
 · rintro ⟨hx,hy,h⟩
   exact ⟨hx,hy,(Hom.zero_apply _).trans h.symm⟩
lemma qIx {s} (hs:z.Live s) (x y) :
  z.height (z.MM s x y 0)=z.height (z.ev s y).ker.zone:=by
 rw [z.qbL hs,Chassis.height,z.Q.ht_prod]
 change z.height (z.v x)+_=_
 rw [z.ht_v,zero_add]
lemma qyy {s x y} (hs:z.Live s)
  (hx:z.Width x) (hy:z.Width y) {a:z.C.Pin o z.w} (u:((z.v x).contains a)) (v:((z.v y).contains a)) :
  z.ev s x ((z.V x).view a u)=z.ev s y ((z.V y).view a v):=by
 wlog h:x<=y generalizing x y
 · exact (this hy hx v u (le_of_not_ge h)).symm
 have p:=hx.pass hy (by (apply AlmostLE.of_le;linarith only [h,(Settings.on_r z.toSettings).right,z.gaps.right.left]))
 have k:z.vx x y 1 ((z.V x).view a u)=(z.V y).view a v:=by
  rw [z.vx_view p,Obj.view_eq,z.track_one,act_id,sub_self]
  exact Zone.zero_mem _
 rw [← k, <- Hom.comp_apply,z.ev_vx hs p,z.ver_one hs,Hom.id_comp]
lemma qbK {s x x' y y'} (hs:z.Live s)
  (hx:z.Width x) (hx':z.Width x') (hy:z.Width y) (hy':z.Width y')
  (h:(AlmostLE z.G.v x x')) (k:(AlmostLE z.G.v y y')) (A) :
  z.MM s x y A<=z.MM s x' y' A:=by
 intro _ _ ha
 obtain ⟨u,v,e⟩:=z.qVJ.mp ha
 refine z.qVJ.mpr ⟨z.v_mono hx hx' h u,z.v_mono hy hy' k v, ?_⟩
 rwa [z.qyy hs hx' hx _ u,z.qyy hs hy' hy _ v]
lemma qbJ {s x x' y y'} (hs:z.Live s)
   (hx:z.Width x) (hx':z.Width x') (hy:z.Width y) (hy':z.Width y')
   (h:(AlmostEq z.G.v x x')) (k:(AlmostEq z.G.v y y')) (A) :
   z.MM s x y A=z.MM s x' y' A :=
 le_antisymm (z.qbK hs hx hx' hy hy' (by (exact AlmostEq.le h)) (by (exact AlmostEq.le k)) A)
   (z.qbK hs hx' hx hy' hy (by (exact AlmostEq.le (AlmostEq.symm h))) (by (exact AlmostEq.le (AlmostEq.symm k))) A)
lemma qbI {s t x y A} (hs:z.Live s) (ht:t <= s)
  (hx:z.Width x) (hy:z.Width y)
  (h:(AlmostEq z.G.v s.mu t.mu)) (c:z.CheapB A) :
  z.MM s x y A=z.MM t x y A:=by
 letI:PrismAPI:=prismAPI
 have lt:=hs.mono ht
 have i:(z.res s t).Injective:=by
  refine ((z.res_surj hs ht).bijective ?_).1
  rw [z.dim_X_mass hs,z.dim_X_mass lt,show z.G.res s.mu=z.G.res t.mu from (Scale.res_eq_iff (hs.mu.2.mono z.dLeG) (lt.mu.2.mono z.dLeG)).mpr h]
 apply Zone.ext;intro a
 rw [z.qVJ,z.qVJ]
 apply exists_congr;intro u;apply exists_congr;intro v
 have g (u v:(z.X s).El ⊤):u=v↔z.res s t u=z.res s t v :=
  ⟨by rintro rfl;rfl,λe=>i e⟩
 rw [g, <- Hom.comp_apply,z.res_br hs ht c,Hom.comp_apply,
  <- Hom.comp_apply (z.res s t),z.res_ev hs ht hx,
  <- Hom.comp_apply (z.res s t),z.res_ev hs ht hy]
end Plates
end OAI.NumberTheory.RankCircuits.Square
end
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX
open HX.Obj
namespace Plates
variable {plain:Bool} (z:Plates plain)
def shadow (s p x y A) :=
 ((z.ey₂ s p x).prod (z.ey₂ s p y)).image
  (((HX.Obj.prod (z.V₂ x p) (z.V₂ y p))).hull (z.red₂ p (z.MM s x y A)))
variable [ColdPage z] [SectionPage z]
variable {s} (hs:z.Live s)
variable {x x' y y' P} (i:z.Pass x x' 1) (j:z.Pass y y' P)
variable {A} (ha:z.CheapB A)
include hs i j ha
lemma qbH :
  (z.MM s x y A).image ((z.track 1).prod (z.track P)) ≤
   z.MM s x' y' (z.vert P*A):=by
 intro _ _ h
 obtain ⟨a,k,rfl⟩:=Zone.mem_image.mp h
 obtain ⟨u,v,e⟩:=z.qVJ.mp k
 rw [act_prod,z.qVJ]
 simp only [Pin.fst_pair,Pin.snd_pair]
 refine ⟨(z.vx_descent i).num u,(z.vx_descent j).num v,?_⟩
 rw [← z.vx_view i u,← z.vx_view j v,← Hom.comp_apply (z.ev s x'),← Hom.comp_apply (z.ev s y'),
  z.ev_vx hs i,z.ev_vx hs j,z.ver_one hs,Hom.id_comp,
  z.br_mul hs ((z.cheapB_vert _).mpr j.cheap) ha,Hom.comp_apply,e]
 exact (Hom.comp_apply ..).symm
variable [TrayPage z]
lemma zxs {p} (hp:z.Has p) {o} {u v:(z.Y₂ s p).El o}
  (h:((z.shadow s p x y A).contains (u.pair v))) :
  ((z.shadow s p x' y' (z.vert P*A)).contains ((z.ver₂ s p 1 u).pair (z.ver₂ s p P v))):=by
 obtain ⟨w,k,e⟩:=Hom.mem_image.mp h
 obtain ⟨a,m,g,rfl⟩:=mem_hull.mp k
 rw [Hom.prod_apply,El.view_fst,El.view_snd,El.pair_inj] at e
 obtain ⟨rfl,rfl⟩:=e
 obtain ⟨l,r⟩:=Zone.mem_prod.mp g
 rw [← Hom.comp_apply,← Hom.comp_apply,
  <- z.ey₂_vy₂ hs hp i,← z.ey₂_vy₂ hs hp j,
  Hom.comp_apply,Hom.comp_apply,z.vy₂_view hp i l,z.vy₂_view hp j r]
 refine Hom.mem_image.mpr ⟨El.pair
  ((z.V₂ x' p).view _ ((z.vy₂_descent hp i).num l))
  ((z.V₂ y' p).view _ ((z.vy₂_descent hp j).num r)),?_,by simp⟩
 rw [El.pair_view]
 refine mem_hull.mpr ⟨_,?_,_,rfl⟩
 rw [← act_prod]
 exact z.Q.red_carries p _ _ _ (z.qbH hs i j ha) (Zone.mem_image.mpr ⟨_,m,rfl⟩)
end Plates
end Square
namespace Square
open NSA Growth HX
open ScaleSeq
namespace Arbor
open Classical
abbrev Card (l r:ℕ):=Σ d:Fin (l+1),Fin (r^d.val)
def table {X:Type} [AddCommGroup X] (r:ℕ) (a:ℕ->X) :
    ℕ->ℕ->ℕ->X
  | 0,_,i=>a i
  | d+1,c,i =>
    let x:=table r a d (c/r) (2*i)
    x+(c % r)•(table r a d (c/r) (2*i+1) - x)
variable {X:Type} [AddCommGroup X]
variable {W:Type} [Finite W] [Nonempty W]
lemma grow (ok:X->Prop) (minus:∀ x y,ok x -> ok y -> ok (x-y))
    (plus:∀ x y,ok x -> ok y -> ∀ n:ℕ,ok (x+n•y))
    (l r:ℕ) (h:Nat.card W<=2^l) (g:W->X) (a:∀ w,ok (g w)) :
    ∃ f:Card l r->W->X,(∃ i,f i=g) /\ ∀ i,
      (∃ x,ok x /\ ∀ w,f i w=x) ∨
      ∃ b m:W->X,(∀ w,ok (b w))/\(∀ w,ok (m w)) ∧
        (∀ w,f i w=b w\/f i w=b w+m w) ∧
        ∃ j:Fin r->Card l r, ∀ t,(j t).1.val=i.1.val+1 ∧
          ∀ w,f (j t) w=b w+t.val•m w:=by
  let lab:=Finite.equivFin W
  let ix w:=(lab w).val
  let root i:=g (Function.invFun ix i)
  let T:=table r root
  have good (d c i:ℕ):ok (T d c i):=by
    induction d generalizing c i with
    | zero=>exact a _
    | succ d ih =>
      unfold T;rw [table]
      exact plus _ _ (ih ..) (minus _ _ (ih ..) (ih ..)) _
  refine ⟨λi w=>T i.1.val i.2.val (ix w/2^i.1.val),⟨⟨0,⟨0,by simp⟩⟩,?_⟩, ?_⟩
  · have inj:Function.Injective ix:=Fin.val_injective.comp lab.injective
    funext w;simp [T,table,root,Function.leftInverse_invFun inj w]
  rintro ⟨⟨d,hd⟩,⟨c,hc⟩⟩
  change c<r^d at hc
  rcases Nat.lt_or_eq_of_le (show d<=l by omega) with step | last
  · let k w:=ix w/2^(d+1)
    right
    refine ⟨λw=>T d c (2*k w),
      λw=>T d c (2*k w+1) - T d c (2*k w),
      λ _=>good .., λ _=>minus _ _ (good ..) (good ..), ?_,
      (λt=>⟨⟨d+1,by omega⟩,⟨t.val+r*c, ?_⟩⟩), ?_⟩
    · intro w
      have num:ix w/2^d=2*k w\/ix w/2^d=2*k w+1:=by
        unfold k;rw [pow_succ, <- Nat.div_div_eq_div_mul];omega
      rcases num with e|e <;> simp [e]
    · change _<r^(d+1)
      rw [pow_succ']
      nlinarith [t.isLt]
    · intro t
      refine ⟨rfl,λw => ?_⟩
      change table r root (d+1) (t.val+r*c) (k w)=_
      rw [table,Nat.add_mul_div_left _ _ ((Nat.zero_le _).trans_lt t.isLt),
        Nat.div_eq_of_lt t.isLt,zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt t.isLt]
  · subst d
    left
    refine ⟨_,good l c 0,λw => ?_⟩
    change T l c (ix w/2^l)=_
    rw [Nat.div_eq_of_lt ((lab w).isLt.trans_le h)]
def Leaf (l r:(fixed ℕ)):NSA.Obj:=(obj (ad (ad start l) r) (λρ=>Card ρ.1.2 ρ.2))
def level {l r:(fixed ℕ)} (i:Leaf l r):(fixed ℝ):=(by refine (im (ad (ad (ad start l) r) i) _).pick ?_;exact (λρ=>Nat.cast ρ.2.fst.val))
instance finite_leaf (l r):HFinite (Leaf l r):=by (refine (askSt (adB1 (adB1 start l) r) _).use ?_;rintro ⟨⟨_,l⟩,r⟩);infer_instance
lemma zzu (l:(fixed ℕ)) {r:(fixed ℕ)} (hr:0<r) :
  (hcard (Leaf l r):(fixed ℝ))<=(l+1:(fixed ℝ))*((r^l:(fixed ℕ)):(fixed ℝ)):=by
 (revert hr;refine (askSt (adB1 (adB1 start r) l) _).use ?_;rintro ⟨⟨_,r⟩,l⟩ hr)
 norm_cast
 rw [Nat.card_eq_fintype_card,Fintype.card_sigma,show (l+1)*r^l = ∑ _i:Fin (l+1),r^l by simp]
 exact Finset.sum_le_sum λd _=>by
  rw [Fintype.card_fin]
  exact pow_le_pow_right₀ hr (Nat.le_of_lt_succ d.isLt)
end Arbor
namespace Params
open Arbor Classical
variable (z:Params)
def OKs {p} (a:z.localMat p):=∀ v,z.OkB (a v)
lemma OKs.okLocal {z:Params} {p} {a:z.localMat p} (h:z.OKs a):z.OkLocal a:=by
 (revert h;refine (askSt (adB1 (adB1 (adB1 (adB1 start z.k) p) z.L) a) _).use ?_;rintro ⟨⟨⟨⟨_,cap0⟩,p⟩,cap2⟩,a⟩ h)
 intro v σ i j
 exact finEmb_norm_le_one (v.comp σ.toRingEquiv.toRingHom) ⟨_,h v σ i j⟩
private abbrev qfw (k:StationField) (L:Type) (p:Nat.Primes) :=
 FinEmb k.K p->(k.K ≃ₐ[ℚ] k.K)->Matrix L L k.K
private def qfx (k:StationField) (L:Type) (p:Nat.Primes) (u b m:qfw k L p) :=
 ∀ w,u w=b w\/u w=b w+m w
private def qfy (k:StationField) (L:Type) (p:Nat.Primes) (u b m:qfw k L p) (n:ℕ) :=
 ∀ w,u w=b w+n•m w
private def zmw {p} (u b m:z.localMat p):Prop:=by
 refine pred (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 start z.k) z.L) p) u) b) m) ?_
 exact λρ=>qfx ρ.1.1.1.1.1.2 ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2
private def zmQ {p} (u b m:z.localMat p) (n:fixed ℕ):Prop:=by
 refine pred (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 start z.k) z.L) p) u) b) m) n) ?_
 exact λρ=>qfy ρ.1.1.1.1.1.1.2 ρ.1.1.1.1.1.2 ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2
open NSA.Tiny NSA.Transfer NSA.ShelfModel
set_option maxHeartbeats 360000 in
private lemma zmw.spec {z:Params} {p} {u b m:z.localMat p} (h:z.zmw u b m) :
  ∃ s,u=b+z.mask s*m:=by
 suffices H:∀ {j:NSA.ShelfModel.Stage} {K:Sample->StationField} {L:Sample->Type}
    {P:Sample->Nat.Primes} {U B M:∀ i,qfw (K i) (L i) (P i)},
    NSA.Rep j z.k K->NSA.Rep j z.L L->NSA.Rep j p P →
    NSA.Rep j u U->NSA.Rep j b B->NSA.Rep j m M->(∀ i,Finite (L i)) →
    ∃ s,u=b+z.mask s*m by
  let C:=hold (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 start z.k) z.L) p) u) b) m) z.finite.out
  obtain ⟨j,s,w⟩:=C.ok
  exact H w.1.1.1.1.1.2 w.1.1.1.1.2 w.1.1.1.2 w.1.1.2 w.1.2 w.2 (λi=>(s i).2)
 intro j K L P U B M hk hL hp hu hb hm hF
 letI fi (i:Sample):Finite (L i):=hF i
 letI ft (i:Sample):Fintype (L i):=Fintype.ofFinite (L i)
 have he:=NF.rep_fin hk hp
 have hg:=NF.rep_Gal hk
 have ht:Tr j (z.zmw u b m) (λi=>qfx (K i) (L i) (P i) (U i) (B i) (M i)):=by
  exact zq (zm (zm (zm (zm (zm (zm zk hk) hL) hp) hu) hb) hm)
 let W:=λi (v:FinEmb (K i).K (P i))=>U i v≠B i v
 obtain ⟨s,hs⟩:=(rep_arr he (rep_std j Prop)).exists_represented W
 refine ⟨s,?_⟩
 let D:∀ i,qfw (K i) (L i) (P i):=λi v => @ite _ (W i v) (Classical.propDecidable _) 1 0
 have hd:NSA.Rep j (z.mask s) D:=by
  unfold mask D
  refine zr (Γ:=((ρ:(_:(_:(_:PUnit.{1})×StationField)×Nat.Primes)×Type) ×       (FinEmb ρ.1.1.2.K ρ.1.2->Prop))) (s:=λi=>⟨⟨⟨⟨(),K i⟩,P i⟩,L i⟩,W i⟩) ?_
  exact zm (zm (zm (zm zk hk) hp) hL) hs
 have hm':NSA.Rep j (z.mask s*m) (λi=>D i*M i):=by
  refine zr (Γ:={ ρ:((ρ:((ρ:((_:((_:((_:((_:PUnit.{1})×(StationField)))×(Type 0)))×(Type 0)))×(Type 0)))×(ρ.1.1.2->ρ.1.2->Matrix ρ.2 ρ.2 ρ.1.1.1.2.K)))×(ρ.1.1.1.2->ρ.1.1.2->Matrix ρ.1.2 ρ.1.2 ρ.1.1.1.1.2.K)) // Finite ρ.1.1.2 }) (s:=λi=>⟨⟨⟨⟨⟨⟨⟨(),K i⟩,FinEmb (K i).K (P i)⟩,
    (K i).K ≃ₐ[ℚ] (K i).K⟩,L i⟩,D i⟩,M i⟩,hF i⟩) ?_
  exact zv (zm (zm (zm (zm (zm (zm zk hk) he) hg) hL) hd) hm)
 have hb':NSA.Rep j (b+z.mask s*m) (λi=>B i+D i*M i):=by
  exact zr (zm (zm (zm (zm (zm (zm zk hk) he) hg) hL) hb) hm')
 apply (hu.eq_iff hb').mpr
 refine (ht.mp h).mono λi hi => ?_
 funext w
 simp only [D,Pi.add_apply,Pi.mul_apply]
 split
 · rw [one_mul];exact (hi w).resolve_left ‹_›
 · rw [zero_mul,add_zero];exact not_not.mp ‹_›
set_option maxHeartbeats 400000 in
private lemma zmQ.spec {z:Params} {p} {u b m:z.localMat p} {n:fixed ℕ}
  (h:z.zmQ u b m n):u=b+z.vertical p (z.natMat n)*m:=by
 suffices H:∀ {j:NSA.ShelfModel.Stage} {K:Sample->StationField} {L:Sample->Type}
    {P:Sample->Nat.Primes} {U B M:∀ i,qfw (K i) (L i) (P i)} {N:Sample->ℕ},
    NSA.Rep j z.k K->NSA.Rep j z.L L->NSA.Rep j p P →
    NSA.Rep j u U->NSA.Rep j b B->NSA.Rep j m M->NSA.Rep j n N->(∀ i,Finite (L i)) →
    u=b+z.vertical p (z.natMat n)*m by
  let C:=hold (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 start z.k) z.L) p) u) b) m) n) z.finite.out
  obtain ⟨j,s,w⟩:=C.ok
  exact H w.1.1.1.1.1.1.2 w.1.1.1.1.1.2 w.1.1.1.1.2 w.1.1.1.2 w.1.1.2 w.1.2 w.2 (λi=>(s i).2)
 intro j K L P U B M N hk hL hp hu hb hm hn hF
 letI fi (i:Sample):Finite (L i):=hF i
 letI ft (i:Sample):Fintype (L i):=Fintype.ofFinite (L i)
 have he:=NF.rep_fin hk hp
 have hg:=NF.rep_Gal hk
 have ht:Tr j (z.zmQ u b m n) (λi=>qfy (K i) (L i) (P i) (U i) (B i) (M i) (N i)):=by
  exact zq (zm (zm (zm (zm (zm (zm (zm zk hk) hL) hp) hu) hb) hm) hn)
 let D:∀ i,qfw (K i) (L i) (P i):=λi _ _=>((N i):(K i).K)•1
 have h0:=NF.rep_matrixSMul hk hL hL (NF.rep_nn hk hn) (NF.rep_matrixOne hk hL)
 have hD:=rep_iconst hg (NF.rep_mat hk hL hL) h0
 have hd:NSA.Rep j (z.vertical p (z.natMat n)) D :=
  rep_iconst he (rep_arr hg (NF.rep_mat hk hL hL)) hD
 have hm':NSA.Rep j (z.vertical p (z.natMat n)*m) (λi=>D i*M i):=by
  refine zr (Γ:={ ρ:((ρ:((ρ:((_:((_:((_:((_:PUnit.{1})×(StationField)))×(Type 0)))×(Type 0)))×(Type 0)))×(ρ.1.1.2->ρ.1.2->Matrix ρ.2 ρ.2 ρ.1.1.1.2.K)))×(ρ.1.1.1.2->ρ.1.1.2->Matrix ρ.1.2 ρ.1.2 ρ.1.1.1.1.2.K)) // Finite ρ.1.1.2 }) (s:=λi=>⟨⟨⟨⟨⟨⟨⟨(),K i⟩,FinEmb (K i).K (P i)⟩,
    (K i).K ≃ₐ[ℚ] (K i).K⟩,L i⟩,D i⟩,M i⟩,hF i⟩) ?_
  exact zv (zm (zm (zm (zm (zm (zm zk hk) he) hg) hL) hd) hm)
 have hb':NSA.Rep j (b+z.vertical p (z.natMat n)*m) (λi=>B i+D i*M i):=by
  exact zr (zm (zm (zm (zm (zm (zm zk hk) he) hg) hL) hb) hm')
 apply (hu.eq_iff hb').mpr
 refine (ht.mp h).mono λi hi => ?_
 funext w σ
 rw [hi w]
 simp only [D,Pi.add_apply,Pi.mul_apply,Pi.smul_apply]
 rw [smul_mul_assoc,one_mul,Nat.cast_smul_eq_nsmul]
private def qfu (k:StationField) (L:Type) (b:(k.K ≃ₐ[ℚ] k.K)->Matrix L L k.K) :=
 ∀ σ i j,IsIntegral ℤ (b σ i j)
private def qfv (k:StationField) (L:Type) (p:Nat.Primes) (g:qfw k L p) (l r:ℕ) :=
 ∃ f:Card l r->qfw k L p,(∃ i,f i=g) /\ ∀ i,
  (∃ x,qfu k L x/\f i=λ _=>x) ∨
  ∃ b m:qfw k L p,(∀ v,qfu k L (b v))/\(∀ v,qfu k L (m v))/\qfx k L p (f i) b m ∧
   ∃ j:Fin r->Card l r, ∀ t,(((j t).1.val:ℝ)=(i.1.val:ℝ)+1) ∧
    qfy k L p (f (j t)) b m t.val
private lemma qfv.mk (fld:StationField) (L:Type) (p:Nat.Primes) (g:qfw fld L p)
    (l r:ℕ) (h:Nat.card (FinEmb fld.K p)<=2^l) (a:∀ v,qfu fld L (g v)):qfv fld L p g l r:=by
  unfold qfv
  let ok (b:(fld.K ≃ₐ[ℚ] fld.K)->Matrix L L fld.K) :=
    ∀ σ i j,IsIntegral ℤ (b σ i j)
  obtain ⟨f,e,k⟩:=Arbor.grow ok
    (λx y xx yy σ i j=>(xx σ i j).sub (yy σ i j))
    (λx y xx yy m σ i j=>(xx σ i j).add (by
      change IsIntegral ℤ (m•y σ i j)
      rw [nsmul_eq_mul]
      exact (isIntegral_natCast _).mul (yy σ i j))) l r h g a
  refine ⟨f,e,λi => ?_⟩
  rcases k i with ⟨x,hx,h⟩ | ⟨b,m,bm,mm,t,j,J⟩
  · exact .inl ⟨x,hx,funext h⟩
  right
  exact ⟨b,m,bm,mm,t,j,λu=>⟨by rw [(J u).1];simp,(J u).2⟩⟩
set_option maxHeartbeats 610000 in
lemma grow {p} (l r:(fixed ℕ)) (h:hcard (z.k.fin p)<=2^l)
   {g:z.localMat p} (a:z.OKs g) :
   ∃ f:(Arr (Leaf l r) (z.localMat p)),(∃ i,f i=g) /\ ∀ i,
    (∃ x,z.OkB x/\f i=z.atPrime p x) ∨
    ∃ (b m:z.localMat p) (s:IPred (z.k.fin p)),z.OKs b/\z.OKs m ∧
     f i=b+z.mask s*m ∧
     ∃ j:(Arr (HFin r) (Leaf l r)), ∀ t,level (j t)=level i+1 ∧
      f (j t)=b+z.vertical p (z.natMat (hval t))*m:=by
 suffices ex:∃ f:Arr (Leaf l r) (z.localMat p),(∃ i,f i=g) /\ ∀ i,
    (∃ x,z.OkB x/\f i=z.atPrime p x) ∨
    ∃ b m:z.localMat p,z.OKs b/\z.OKs m/\z.zmw (f i) b m ∧
     ∃ j:(Arr (HFin r) (Leaf l r)), ∀ t,level (j t)=level i+1 ∧
      z.zmQ (f (j t)) b m (hval t) by
   obtain ⟨f,e,k⟩:=ex
   refine ⟨f,e,λi => ?_⟩
   rcases k i with hh|⟨b,m,hb,hm,hx,j,hj⟩
   · exact .inl hh
   obtain ⟨s,hs⟩:=hx.spec
   exact .inr ⟨b,m,s,hb,hm,hs,j,λt=>⟨(hj t).1,(hj t).2.spec⟩⟩
 suffices H:∀ {j:NSA.ShelfModel.Stage} {K:Sample->StationField} {L:Sample->Type}
    {P:Sample->Nat.Primes} {G:∀ i,qfw (K i) (L i) (P i)} {A B:Sample->ℕ},
    NSA.Rep j z.k K->NSA.Rep j z.L L->NSA.Rep j p P →
    NSA.Rep j g G->NSA.Rep j l A->NSA.Rep j r B →
    (∃ f:Arr (Leaf l r) (z.localMat p),(∃ i,f i=g) /\ ∀ i,
    (∃ x,z.OkB x/\f i=z.atPrime p x) ∨
    ∃ b m:z.localMat p,z.OKs b/\z.OKs m/\z.zmw (f i) b m ∧
     ∃ j:(Arr (HFin r) (Leaf l r)), ∀ t,level (j t)=level i+1 ∧
      z.zmQ (f (j t)) b m (hval t)) by
   let C:=adB1 (adB1 (adB1 (adB1 (adB1 (adB1 start z.k) z.L) p) g) l) r
   obtain ⟨j,s,w⟩:=C.ok
   exact H w.1.1.1.1.1.2 w.1.1.1.1.2 w.1.1.1.2 w.1.1.2 w.1.2 w.2
 intro j K L P G A B hk hL hp hG hl hr
 have he:=NF.rep_fin hk hp
 have hg:=NF.rep_Gal hk
 have hm:=NF.rep_mat hk hL hL
 have hc:=rep_arr hg hm
 have hd:=rep_arr he hc
 have ha:NSA.Rep j (Leaf l r) (λi=>Card (A i) (B i)):=zt (zm (zm zk hl) hr)
 have hg':Tr j (z.OKs g) (λi=>∀ v,qfu (K i) (L i) (G i v)):=by
   refine zl (he) ?_
   intro _ r1 _ hv
   have hvb:=rep_ieval (he.reidx r1) (hc.reidx r1) (hG.reidx r1) hv
   exact zl (hg.reidx r1) (λ _ u _ h=>NF.rep_OK ((hk.reidx r1).reidx u) ((hL.reidx r1).reidx u) ((hL.reidx r1).reidx u) (rep_ieval ((hg.reidx r1).reidx u) ((hm.reidx r1).reidx u) (hvb.reidx u) h))
 have hh:Tr j (hcard (z.k.fin p)<=2^l) (λi=>Nat.card (FinEmb (K i).K (P i))<=2^(A i)) :=
   ple (rep_hcard he) (ppow (rep_std j (2:ℕ)) hl)
 suffices tt:Tr j (∃ f:Arr (Leaf l r) (z.localMat p),(∃ i,f i=g) /\ ∀ i,
    (∃ x,z.OkB x/\f i=z.atPrime p x) ∨
    ∃ b m:z.localMat p,z.OKs b/\z.OKs m/\z.zmw (f i) b m ∧
     ∃ j:(Arr (HFin r) (Leaf l r)), ∀ t,level (j t)=level i+1 ∧
      z.zmQ (f (j t)) b m (hval t)) (λi=>qfv (K i) (L i) (P i) (G i) (A i) (B i)) by
   exact tt.mpr (((hh.mp h).and (hg'.mp a)).mono λi u=>qfv.mk _ _ _ _ _ _ u.1 u.2)
 unfold qfv
 refine zw (rep_arr ha hd) ?_
 intro f r1 F hf
 refine za (zw (ha.reidx r1) ?_) (zl (ha.reidx r1) ?_)
 · intro i r2 I hi
   exact ze (rep_ieval ((ha.reidx r1).reidx r2) ((hd.reidx r1).reidx r2) (hf.reidx r2) hi)
    ((hG.reidx r1).reidx r2)
 intro i r2 I hi
 have ht:=rep_ieval ((ha.reidx r1).reidx r2) ((hd.reidx r1).reidx r2) (hf.reidx r2) hi
 refine zo (zw ((hc.reidx r1).reidx r2) ?_) (zw ((hd.reidx r1).reidx r2) ?_)
 · intro x r3 X hx
   refine za ?_ (ze (ht.reidx r3) (rep_iconst (((he.reidx r1).reidx r2).reidx r3) (((hc.reidx r1).reidx r2).reidx r3) hx))
   exact zl (((hg.reidx r1).reidx r2).reidx r3) (λ _ u _ h=>NF.rep_OK ((((hk.reidx r1).reidx r2).reidx r3).reidx u) ((((hL.reidx r1).reidx r2).reidx r3).reidx u) ((((hL.reidx r1).reidx r2).reidx r3).reidx u) (rep_ieval ((((hg.reidx r1).reidx r2).reidx r3).reidx u) ((((hm.reidx r1).reidx r2).reidx r3).reidx u) (hx.reidx u) h))
 intro b r3 U hb
 refine zw (((hd.reidx r1).reidx r2).reidx r3) ?_
 intro m r4 M hu
 refine za ?_ (za ?_ (za ?_ ?_))
 · refine zl ((((he.reidx r1).reidx r2).reidx r3).reidx r4) ?_
   intro _ r5 _ hv
   have hvb:=rep_ieval (((((he.reidx r1).reidx r2).reidx r3).reidx r4).reidx r5) (((((hc.reidx r1).reidx r2).reidx r3).reidx r4).reidx r5) ((hb.reidx r4).reidx r5) hv
   exact zl (((((hg.reidx r1).reidx r2).reidx r3).reidx r4).reidx r5) (λ _ u _ h=>NF.rep_OK ((((((hk.reidx r1).reidx r2).reidx r3).reidx r4).reidx r5).reidx u) ((((((hL.reidx r1).reidx r2).reidx r3).reidx r4).reidx r5).reidx u) ((((((hL.reidx r1).reidx r2).reidx r3).reidx r4).reidx r5).reidx u) (rep_ieval ((((((hg.reidx r1).reidx r2).reidx r3).reidx r4).reidx r5).reidx u) ((((((hm.reidx r1).reidx r2).reidx r3).reidx r4).reidx r5).reidx u) (hvb.reidx u) h))
 · refine zl ((((he.reidx r1).reidx r2).reidx r3).reidx r4) ?_
   intro _ r5 _ hv
   have hvb:=rep_ieval (((((he.reidx r1).reidx r2).reidx r3).reidx r4).reidx r5) (((((hc.reidx r1).reidx r2).reidx r3).reidx r4).reidx r5) (hu.reidx r5) hv
   exact zl (((((hg.reidx r1).reidx r2).reidx r3).reidx r4).reidx r5) (λ _ u _ h=>NF.rep_OK ((((((hk.reidx r1).reidx r2).reidx r3).reidx r4).reidx r5).reidx u) ((((((hL.reidx r1).reidx r2).reidx r3).reidx r4).reidx r5).reidx u) ((((((hL.reidx r1).reidx r2).reidx r3).reidx r4).reidx r5).reidx u) (rep_ieval ((((((hg.reidx r1).reidx r2).reidx r3).reidx r4).reidx r5).reidx u) ((((((hm.reidx r1).reidx r2).reidx r3).reidx r4).reidx r5).reidx u) (hvb.reidx u) h))
 · exact zq (zm (zm (zm (zm (zm (zm zk ((((hk.reidx r1).reidx r2).reidx r3).reidx r4)) ((((hL.reidx r1).reidx r2).reidx r3).reidx r4)) ((((hp.reidx r1).reidx r2).reidx r3).reidx r4)) ((ht.reidx r3).reidx r4)) (hb.reidx r4)) hu)
 refine zw (rep_arr (rep_hfin ((((hr.reidx r1).reidx r2).reidx r3).reidx r4)) ((((ha.reidx r1).reidx r2).reidx r3).reidx r4)) ?_
 intro t r5 T ht'
 refine zl (rep_hfin (((((hr.reidx r1).reidx r2).reidx r3).reidx r4).reidx r5)) ?_
 intro v r6 V hv
 have htv:=rep_ieval (rep_hfin ((((((hr.reidx r1).reidx r2).reidx r3).reidx r4).reidx r5).reidx r6)) ((((((ha.reidx r1).reidx r2).reidx r3).reidx r4).reidx r5).reidx r6) (ht'.reidx r6) hv
 have hfv:=rep_ieval ((((((ha.reidx r1).reidx r2).reidx r3).reidx r4).reidx r5).reidx r6) ((((((hd.reidx r1).reidx r2).reidx r3).reidx r4).reidx r5).reidx r6) (((((hf.reidx r2).reidx r3).reidx r4).reidx r5).reidx r6) htv
 have hv':=rep_hval ((((((hr.reidx r1).reidx r2).reidx r3).reidx r4).reidx r5).reidx r6) hv
 refine za ?_ ?_
 · exact ze (zr (zm (zm (zm zk ((((((hl.reidx r1).reidx r2).reidx r3).reidx r4).reidx r5).reidx r6)) ((((((hr.reidx r1).reidx r2).reidx r3).reidx r4).reidx r5).reidx r6)) htv)) (pa (zr (zm (zm (zm zk ((((((hl.reidx r1).reidx r2).reidx r3).reidx r4).reidx r5).reidx r6)) ((((((hr.reidx r1).reidx r2).reidx r3).reidx r4).reidx r5).reidx r6)) ((((hi.reidx r3).reidx r4).reidx r5).reidx r6))) (rep_std _ (1:ℝ)))
 exact zq (zm (zm (zm (zm (zm (zm (zm zk ((((((hk.reidx r1).reidx r2).reidx r3).reidx r4).reidx r5).reidx r6)) ((((((hL.reidx r1).reidx r2).reidx r3).reidx r4).reidx r5).reidx r6)) ((((((hp.reidx r1).reidx r2).reidx r3).reidx r4).reidx r5).reidx r6)) hfv) (((hb.reidx r4).reidx r5).reidx r6)) ((hu.reidx r5).reidx r6)) hv')
end Params
end OAI.NumberTheory.RankCircuits.Square
open OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.Tropic
open OAI.NumberTheory.RankCircuits.Tropic.Steps
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX
open ScaleSeq
lemma Params.zdQ (z:Params) {x y} (hx:z.Width x) (hy:z.Width y)
  {p} {e:(fixed ℕ)} (h:(AlmostLE z.sharp.v (x+z.fare p e) y)):z.Pass x y (z.powMat p e) :=
 ⟨hx,hy,z.ok_powMat p e,by (apply AlmostLE.balance h;linarith only [ht_powMat z p e])⟩
namespace Plates
variable {plain:Bool} (z:Plates plain) [SectionPage z]
variable {x y:(fixed ℝ)} {p:HPrime} {e:(fixed ℕ)}
lemma zMA (hx:z.Width x) (hy:z.Width y)
  (h:(AlmostLE z.sharp.v (x+z.fare p e) y)) :
  (z.vx x y (z.powMat p e)).Injective:=by
 rw [z.powMat_ofNat]
 refine z.vx_nat_inj hx hy ?_ (by rwa [z.logSize_power])
 (refine (askSt (adB1 (adB1 start p) e) _).use ?_;rintro ⟨⟨_,p⟩,e⟩)
 exact pow_pos p.property.pos _
lemma zMC (hp:z.Has p) (hx:z.Width x) (hy:z.Width y)
  (h:(AlmostLE z.sharp.v (x+z.fare p e) y)) :
  (z.vy p x y (z.powMat p e)).Injective :=
 z.vy_inj hp (z.zdQ hx hy h) (z.zMA hx hy h)
end Plates
open OAI.NumberTheory.RankCircuits.HX.Obj
namespace Sync
variable {z:Plates true} [Rooted z] {U} (u:Sync z U)
variable {p:HPrime} (hp:z.Has p)
include u hp
lemma qrA {x y w} (hx:z.Width x) (hy:z.Width y) (hw:z.Width w)
   (h:(AlmostEq z.sharp.v (x+y) w)) {e:(fixed ℕ)} (he:(AlmostEq z.sharp.v x (z.fare p e))) :
   (z.cut p w x).image (z.bind U p w)=z.bind U p x ∧
    z.bind U p w⊓(z.cut p w x).ker =
     (z.vy p y w (z.powMat p e)).image (z.bind U p y):=by
 letI:PrismAPI:=prismAPI
 have l:(AlmostLE z.sharp.v x w):=by (apply AlmostLE.balance (AlmostEq.le h);linarith only [hy.1])
 have r:(AlmostLE z.sharp.v (y+z.fare p e) w):=by (apply AlmostLE.absorb (AlmostEq.le h) (AlmostEq.le (AlmostEq.symm he));linarith only [])
 have j:=(z.cut p w x).image_mono (u.vy hp (hx.pass hw l))
 rw [← Hom.image_comp,z.cut_vy hp hx hw l,qJc] at j
 have k:(z.vy p y w (z.powMat p e)).image (z.bind U p y)<=z.bind U p w⊓(z.cut p w x).ker:=by
   apply le_inf (u.vy hp (z.zdQ hy hw r))
   rw [Hom.image_le]
   intro _ b _
   rw [Hom.mem_preimage,Hom.mem_ker,← Hom.comp_apply,z.cut_shift_zero hp hy hw r hx (by (exact AlmostEq.le he)),Hom.zero_apply]
 have eq :
    (z.bind U p w⊓(z.cut p w x).ker).dim+((z.cut p w x).image (z.bind U p w)).dim =
     ((z.vy p y w (z.powMat p e)).image (z.bind U p y)).dim+(z.bind U p x).dim:=by
   rw [Hom.dim_inf_ker_add_image,(z.zMC hp hy hw r).dim_image,
    (u.qDc hp hw).dim,(u.qDc hp hy).dim,(u.qDc hp hx).dim,
    show z.G.res w=z.G.res x+z.G.res y by
     have mx:=hx.2.mono z.dLeG
     have my:=hy.2.mono z.dLeG
     rw [← Scale.res_add mx my]
     exact (Scale.res_eq_iff (hw.2.mono z.dLeG) (mx.add my)).mpr
      (Scale.Tiny.mono h.symm z.sharp_ge)]
   ring
 exact ⟨(Sub.eq_of_le_of_dim_ge j (by linarith [Sub.dim_mono k])).symm,
   (Sub.eq_of_le_of_dim_ge k (by linarith [Sub.dim_mono j])).symm⟩
lemma cut {x y} (hx:z.Width x) (hy:z.Width y) (h:(AlmostLE z.sharp.v x y)) :
  (z.cut p y x).image (z.bind U p y)=z.bind U p x :=
 (u.qrA hp hx (show z.Width (max 0 (y-x)) from ⟨le_max_left _ _,z.d.mod_zero.max (hy.2.sub hx.2)⟩) hy (by
  rcases le_total x y with g|g
  · rw [max_eq_right (sub_nonneg.mpr g)]
    exact AlmostEq.fromEq (by ring)
  · rw [max_eq_left (sub_nonpos.mpr g),add_zero]
    exact AlmostLE.antisymm h (AlmostLE.of_le g))
  (e:=z.step p x) (z.step_sharp hp hx.1).symm).1
end Sync
end Square
namespace Square
open NSA Growth HX
open ScaleSeq
open VF
lemma zCd {G:Scale} {p:HPrime} (num:G.Mod p.num)
  {f:(fixed ℝ)->(fixed ℝ)->G.R} (lf:Legal f) {slope:G.R}
  (subadd:∀ a b c,SliceOK p a c->a<=b->b<=c->f a c<=f a b+f b c)
  (short:∀ a b,SliceOK p a b->b<=2*a →
   f a b <= slope*G.res (share p a b))
  {a b:(fixed ℝ)} (r:SliceOK p a b) :
  f a b <= slope*G.res (share p a b):=by
 have e {x y} (s:SliceOK p x y) :
   (AlmostLE G.v ((f x y).val) (slope.val*share p x y))↔f x y <= slope*G.res (share p x y):=by
  rw [← Scale.res_le_iff (f x y).mod (slope.mod.mul (s.share_mod G)),
   Scale.res_mul slope.mod (s.share_mod G),Scale.res_val,Scale.res_val]
 exact (e r).mp (spiral num le_rfl lf slope.mod subadd
  (λx y s h=>(e s).mpr (short x y s h)) r)
namespace Params
def Slim (z:Params) (x:(fixed ℝ)):=0<=x/\x<=z.ledge
end Params
namespace Plates
variable (z:Plates true) [Rooted z]
lemma qTx:z.d.Mod z.loft:=by
 rw [z.qrG (Rooted.roomy (z:=z))]
 exact Scale.le_def.mp (show z.basic.mid z.bigger<z.bigger from (Scale.mid_gap z.gaps_bigger.1).2).le
lemma qNk:z.ledge<=z.loft :=
 (B35.far (B35.selfMod (z.basic.mid (z.basic.mid z.bigger))) z.qNn.2.2.2 (zero_lt_one.trans z.qTw.1)).le
lemma qNi:z.d.Mod z.ledge :=
 z.qTx.of_between (zero_lt_one.trans z.qNn.1).le z.qNk
lemma zzS {x} (hx:z.Slim x):z.Width x :=
 ⟨hx.1,z.qNi.of_between hx.1 hx.2⟩
lemma zAl {p} (hp:z.Has p):z.G.Mod p.num :=
 by letI:PrismAPI:=prismAPI;exact (Rooted.prime_small hp).mono (z.gaps_d.1.le.trans z.dLeG)
lemma qNj:2*z.ledge^2<=z.loft:=by
 let D:=z.basic.mid (z.basic.mid z.bigger)
 have md:D.Mod z.ledge:=B35.selfMod D
 exact (B35.far ((B35.twoMod D).mul (md.pow 2)) z.qNn.2.2.2
  (zero_lt_one.trans z.qTw.1)).le
lemma recenter {p} (hp:z.Has p) {a b} (r:SliceOK p a b)
   (ab:a<b) (short:b<=2*a) {w:(fixed ℝ)} (hw:0<w) (w₂:w<=z.ledge^2) :
   ∃ (k:(fixed ℤ)) (s:Slot),
    s.a=a*p.num^k/\s.b=b*p.num^k/\s.b<=(2*z.bar)⁻¹ ∧
    z.Extra s/\w=s.t*p.log/\s.mu=w*share p a b:=by
 obtain ⟨k,pos,lo,hi⟩:=slide p r.pos (show 0<(2*z.bar)⁻¹ from inv_pos.mpr (mul_pos zero_lt_two z.gaps.2.2.1))
 obtain ⟨s,left,right,t⟩:=slot_exists (mul_pos r.1 pos)
   (mul_lt_mul_of_pos_right ab pos)
   (by rw [← mul_assoc];exact mul_le_mul_of_nonneg_right short pos.le)
   (div_pos hw p.log_pos)
 rw [← right] at lo hi
 have scale:share p s.a s.b=share p a b:=by
   rw [share,left,right,mul_div_mul_right _ _ pos.ne'];rfl
 have e:w=s.t*p.log:=by rw [t,div_mul_cancel₀ _ p.log_pos.ne']
 refine ⟨k,s,left,right,lo,?_,e,by rw [← scale,e,slot_share]⟩
 unfold Params.Extra
 have bar:=z.gaps.2.2.1
 have g:2<z.bar:=B35.far (B35.twoMod z.u) z.on_u.2 bar
 refine ⟨?_,?_,?_⟩
 · rw [t,div_le_iff₀ p.log_pos]
   linarith only [w₂,z.qNj,mul_le_mul_of_nonneg_left p.log_bounds.1
    (zero_lt_one.trans z.qTw.1).le]
 · have prime:2*2*p.num<=z.bar :=
    (B35.far (((B35.twoMod z.u).mul (B35.twoMod z.u)).mul (Rooted.prime_small hp)) z.on_u.2 bar).le
   rw [← one_div,div_le_iff₀ s.a_pos]
   rw [← one_div,div_le_iff₀ (mul_pos zero_lt_two bar)] at hi
   linarith only [hi,mul_le_mul_of_nonneg_left prime (mul_pos s.a_pos bar).le,
    mul_le_mul_of_nonneg_left s.b_le (mul_pos bar p.num_pos).le]
 · refine lo.trans (le_trans ?_ z.gaps_slotCap.1.le)
   rw [← one_div,div_le_iff₀ (mul_pos zero_lt_two bar)]
   linarith only [g]
end Plates
end Square
namespace Square
open NSA Growth HX
open ScaleSeq
open VF OAI.NumberTheory.RankCircuits.HX.Obj
section
variable {G:Scale} {kx:Sig G} {C:HX G kx} {X Y Z:C.Obj}
lemma qux (f g:(HX.Hom X Y)) (U:X.Sub) :
  ((f+g).image U).dim<=(f.image U).dim+(g.image U).dim:=by
 have h:(f+g).image U<=f.image U⊔g.image U:=by
  rw [Hom.image_le]
  intro _ x hx
  rw [Hom.mem_preimage,Hom.add_apply]
  exact Sub.mem_sup.mpr ⟨_,f.mem_image_of_mem hx,_,g.mem_image_of_mem hx,rfl⟩
 rw [← Sub.dim_inf_add_sup]
 exact le_add_of_nonneg_of_le (Sub.dim_nonneg _) (Sub.dim_mono h)
variable [C.Rolls]
lemma zKH {B h m:G.R} (h₀:0<h) (hB:h<=B)
  {D T:X.Sub} (dt:D<=T) (fd:D.Free B m)
  (k:T.roll B = ⊥)
  {f:(HX.Hom X Y)} (df:D<=f.ker)
  {g:(HX.Hom X Z)} (dg:g.image D<=Z.rollKer (B-h)) :
  (f.image T).dim/B+(g.image ((T⊓f.ker).roll (B-h))).dim/h ≤
   T.dim/B - m:=by
 have b:=h₀.trans_le hB
 let S:=T⊓f.ker
 have i:D.roll (B-h)<=S.roll (B-h)⊓g.ker:=by
  rw [Hom.image_le,Hom.preimage_rollKer, <- Sub.roll_le] at dg
  exact le_inf (Sub.roll_mono _ (le_inf dt df)) dg
 have l:S.roll B = ⊥ := bot_unique ((Sub.roll_mono B inf_le_left).trans k.le)
 have chord:(S.roll (B-h)).dim<=h*(S.dim/B):=by
  simpa using Sub.roll_chord l (mul_div_cancel₀ S.dim b.ne').symm
   (sub_nonneg.mpr hB) (show B-h<=B by linarith)
 have cost:=Sub.dim_mono i
 rw [fd.dim_roll,max_eq_left (sub_nonneg.mpr hB),sub_sub_cancel,max_eq_left h₀.le] at cost
 rw [← f.dim_inf_ker_add_image T]
 have e:(g.image (S.roll (B-h))).dim/h<=S.dim/B - m:=by
  rw [div_le_iff₀' h₀,mul_sub]
  linarith [g.dim_inf_ker_add_image (S.roll (B-h))]
 rw [add_div]
 unfold S at e
 linarith
end
namespace Plates
variable {plain:Bool} (z:Plates plain)
def heat (p:HPrime) (x:(fixed ℝ)) (U:(z.Vy x p).Sub) (a b:(fixed ℝ)) :=
 ((z.arc p x a b).image U).dim
lemma qO8:Legal z.heat:=by unfold heat;exact λI=>plot_fun λJ r x a=>plot_fun λJ_1 r x_1 a=>plot_fun λJ_2 r_1 x_2 a=>plot_fun λJ_3 r_2 x_3 a=>plot_fun λJ_4 r_3 x_4 a=>Plot.app (Plot.app (Sub.legal_dim J_4) (Plot.app (Plot.app (Sheets.legal_Vy z.toSheets J_4) (Plot.app (Plot.asLegal ‹Plot x_1› J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))) (Plot.app (Plot.asLegal ‹Plot x› J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))))) (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_image J_4) (Plot.app (Plot.app (Sheets.legal_Vy z.toSheets J_4) (Plot.app (Plot.asLegal ‹Plot x_1› J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))) (Plot.app (Plot.asLegal ‹Plot x› J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))))) (Plot.app (Plot.app (Sheets.legal_Vy z.toSheets J_4) (Plot.app (Plot.asLegal ‹Plot x_1› J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))) (Plot.app (Plot.asLegal ‹Plot x› J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))))) (Plot.app (Plot.app (Plot.app (Plot.app (legal_arc z J_4) (Plot.app (Plot.asLegal ‹Plot x› J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))) (Plot.app (Plot.asLegal ‹Plot x_3› J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))) ‹Plot x_4›)) (Plot.app (Plot.asLegal ‹Plot x_2› J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))
variable [DigitPage z] {p:HPrime} (hp:z.Has p)
include hp
variable {x:(fixed ℝ)} (hx:z.Width x)
include hx
lemma qHe (U:(z.Vy x p).Sub) {a b c} (r:SliceOK p a c) (l:a<=b) (w:b<=c) :
  z.heat p x U a c<=z.heat p x U a b+z.heat p x U b c:=by
 unfold heat
 rw [show z.arc p x a c=z.arc p x a b+z.arc p x b c by
  rw [← z.arc_step hp hx r.1 l w r.2.2,RadialView.slice];abel]
 exact qux ..
lemma heat_zero (U:(z.Vy x p).Sub) {a} (ha:0<a):z.heat p x U a a=0:=by
 rw [heat,(z.arc_on hp hx ha).left,Sub.dim_eq_zero]
 apply bot_unique
 rw [Hom.image_le]
 intro _ _ _
 simp
lemma qHg (U:(z.Vy x p).Sub) {a b} (r:SliceOK p a b) :
  U.dim<=z.heat p x U a b+z.heat p x U b (a*p.num):=by
 apply le_trans _ (z.qHe hp hx U (SliceOK.shell p r.1) r.2.1 r.2.2)
 rw [heat,(z.arc_on hp hx r.1).right,qJc]
end Plates
namespace Sync
variable {z:Plates true} [Rooted z] {U} (u:Sync z U)
include u
lemma capacity {p} (hp:z.Has p) {w s}
   (hs:z.Extra s) (e:w=s.t*p.log) (hw:z.Width w) (w₂:w<=z.loft^2) :
   ∃ (m:z.G.R) (D:(z.Vy w p).Sub),
    D<=z.bind U p w/\D.Free z.B m ∧
    z.mass U*z.G.res w - m<=z.mass U*z.G.res s.mu ∧
    ∀ x h,z.Width x->x<=w->0<=h->h<=z.bar →
     z.G.res (x+h*s.b)<z.G.res w →
     ((z.arc p x s.a s.b).comp (z.cut p w x)).image D<=(z.Vy x p).rollIm (z.G.res h):=by
 let E:=z.restrict U w⊓(z.ev s w).ker
 refine ⟨E.dim,z.onMiddle p E,z.zaq p inf_le_left,z.qDj hp E,?_,?_⟩
 · have v:=Sub.dim_mono (u.ev_extra hs hw.1 w₂)
   have mu:z.Width s.mu:=by
    exact ⟨s.mu_pos.le,(z.qTx.of_between s.t_pos.le hs.1).mul
     (z.d.mod_one.of_between s.ell_pos.le s.ell_lt.le)⟩
   rw [u.dim_restrict mu] at v
   rw [← u.dim_restrict hw, <- (z.ev s w).dim_inf_ker_add_image,add_sub_cancel_left]
   exact v
 · intro x h hx xw h₀ hb j
   obtain ⟨_,a⟩:=Rooted.has_air (z:=z)
   exact le_trans (Hom.image_mono _ (z.zaq p inf_le_right))
    (a.aux_spec hs hp e hx.1 h₀ hb j xw)
lemma zvo {p} (hp:z.Has p) {x w a}
  (hx:z.Width x) (hw:z.Width w) (h:x+1<=w)
  (ha:0<a) (b t) :
  let f y:=(z.arc p y a b).comp (z.cut p w y)
  z.heat p 1 ((z.bind U p 1).roll t) a b ≤
   ((f (x+1)).image ((z.bind U p w⊓(f x).ker).roll t)).dim:=by
 intro f
 let g:=z.cut p w (x+1)
 let S:=z.bind U p w⊓(f x).ker
 let v:=z.vy p 1 (x+1) (z.powMat p (z.step p x))
 have h₁:z.Width 1:=⟨zero_le_one,z.d.mod_one⟩
 have hy:z.Width (x+1):=⟨add_nonneg hx.1 zero_le_one,hx.2.add z.d.mod_one⟩
 have yw:(AlmostLE z.sharp.v (x+1) w):=by (apply AlmostLE.of_le;linarith only [h,(Settings.on_r z.toSettings).right,z.gaps.right.left])
 have e:(AlmostEq z.sharp.v (1+z.fare p (z.step p x)) (x+1)):=((AlmostEq.refl 1).add (z.step_sharp hp hx.1)).trans (AlmostEq.fromEq (add_comm _ _))
 have i:v.Injective:=z.zMC hp h₁ hy (by (exact AlmostEq.le e))
 have piece:v.image (z.bind U p 1)<=g.image S:=by
  unfold v
  rw [← (u.qrA hp hx h₁ hy (by (exact AlmostEq.fromEq (Eq.refl (x+1)))) (e:=z.step p x) (by (apply AlmostEq.balance (AlmostEq.symm e);linarith only [(Params.fare_step_trigger z.toParams p x).2.1]))).2]
  intro _ y my
  obtain ⟨ym,yk⟩:=Sub.mem_inf.mp my
  rw [← u.cut hp hy hw yw] at ym
  obtain ⟨d,md,rfl⟩:=Hom.mem_image.mp ym
  apply g.mem_image_of_mem
  refine Sub.mem_inf.mpr ⟨md,?_⟩
  rw [Hom.mem_ker,← Hom.comp_apply,z.cut_comp hp hx hy hw (by (apply AlmostLE.of_le;linarith only [(Settings.on_r z.toSettings).right,z.gaps.right.left])) yw] at yk
  rw [Hom.mem_ker,Hom.comp_apply,yk,Hom.apply_zero]
 rw [Plates.heat, <- i.dim_image, <- Hom.image_comp]
 unfold v
 rw [← z.arc_shift_vy hp h₁ hy e ha b,Hom.image_comp]
 unfold f
 rw [Hom.image_comp,Hom.image_roll,Hom.image_roll (z.cut p w (x+1))]
 exact Sub.dim_mono (Hom.image_mono _ (Sub.roll_mono _ piece))
end Sync
end Square
namespace Square
open NSA Growth HX
open ScaleSeq
namespace Params
variable (z:Params)
lemma qQk:Legal z.Slim:=by
 unfold Slim
 exact λI=>plot_fun λJ r x a=>((legal_and J).app
  (legal_truth.map (Lift.plot_map₂ (λu v:ℝ=>u<=v) (legal_auto (0:Hy ℝ) J) a))).app
  (legal_truth.map (Lift.plot_map₂ (λu v:ℝ=>u<=v) a (legal_auto z.ledge J)))
def Near (x y:(fixed ℝ)):=x<=y+(Ej 30)⁻¹
def qbl (x y:(fixed ℝ)) (A:z.mat) :=
 z.Slim x/\z.Slim y/\z.OK A/\Near (x+z.ht A) y
set_option maxHeartbeats 320000 in
lemma qO7:Legal z.qbl:=by
 unfold qbl
 exact λI=>plot_fun λJ r x px=>plot_fun λK t y py=>plot_fun λT u v pv =>
 (((legal_and T).app ((z.qQk T).app ((px.reindex t).reindex u))).app (((legal_and T).app ((z.qQk T).app (py.reindex u))).app (((legal_and T).app (Transfer.Prog.plot_readProp _ _ (Transfer.Prog.plot_push _ _ (legal_auto (Transfer.Prog.push ((_:(_:PUnit.{1})×StationField)×Type) (λρ=>Type) (fixed Type) (Transfer.Prog.push ((_:PUnit.{1})×StationField) (λρ=>Type) (fixed Type) (Transfer.Prog.push PUnit.{1} (λ _=>StationField) (fixed StationField) Transfer.Prog.empty z.k) z.L) z.L) T) pv))).app (legal_truth.map (Lift.plot_map₂ (λu v:ℝ=>u<=v) (Lift.plot_map₂ (λu v:ℝ=>u+v) ((px.reindex t).reindex u) (Lift.plot_map₂ (λu v:ℝ=>u/v) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto (Transfer.Prog.push ((_:(_:PUnit.{1})×StationField)×Type) (λρ=>Type) (fixed Type) (Transfer.Prog.push ((_:PUnit.{1})×StationField) (λρ=>Type) (fixed Type) (Transfer.Prog.push PUnit.{1} (λ _=>StationField) (fixed StationField) Transfer.Prog.empty z.k) z.L) z.L) T) pv)) (legal_auto (hnatCast z.n) T))) (Lift.plot_map₂ (λu v:ℝ=>u+v) (py.reindex u) (legal_auto ((Ej 30)⁻¹) T)))))))
def qbA (A:z.branch):=z.priceB A<=z.ledge
def Board (m:Mode) := |z.load m.shift| <= z.ledge
def Sit (q:(fixed ℕ)) := |z.load q| <= z.ledge
end Params
namespace Plates
variable (z:Plates true) [Rooted z]
lemma near {x y} (h:Params.Near x y):(AlmostLE z.sharp.v x y):=by
 rw [Rooted.sharp,Rooted.mid]
 unfold Params.Near at h
 exact B35.bound (g:=EjS 17) ((Ej_gap (i:=17) (j:=30) (by decide)).shrink
   (EjS_cmp 17).1).invTiny (by linarith only [h])
lemma qGW {x y A} (h:z.qbl x y A):z.Pass x y A :=
 ⟨z.zzS h.1,z.zzS h.2.1,h.2.2.1,z.near h.2.2.2⟩
lemma qSK {A} (h:z.qbA A):z.CheapB A:=z.qNi.of_between (z.priceB_nonneg _) h
lemma valid {m} (h:z.Board m):z.Valid m:=by
 unfold Params.Board at h
 exact Grow.trans (Grow.of_abs_le (h.trans (le_abs_self _))) z.qNi
lemma seat {q} (h:z.Sit q):z.Seat q:=by
 unfold Params.Sit at h
 exact Grow.trans (Grow.of_abs_le (h.trans (le_abs_self _))) z.qNi
end Plates
open HX.Obj
namespace Span
variable {z:Plates true} [Rooted z] (b:Span z)
lemma slim {x} (h:b.sheets.Width x):z.Slim x:=by
 change 0<=x/\z.basic.Mod x at h
 exact ⟨h.1,(B35.far h.2 z.qNn.2.2.1 (zero_lt_one.trans z.qNn.1)).le⟩
lemma width {x} (h:b.sheets.Width x):z.Width x:=z.zzS (b.slim h)
lemma wide {x} (h:b.sheets.Wide x):z.Wide x:=⟨b.width h.width,h.2⟩
lemma near {x y} (h:(AlmostLE b.sheets.sharp.v x y)):Params.Near x y:=by
 change (AlmostLE ((EjS 54).v) x y) at h
 have p:=zero_lt_two.trans_le (Ej_two_le 30)
 have le:Grow (EjS 54).v (Ej 30) 1 :=
  (Grow.of_nonneg_le p.le (((Ej_gap (i:=30) (j:=54) (by decide)).lt_of_mod
    (Grow.selfBound _) (zero_lt_two.trans_le (Ej_two_le 54)).le).le)).trans (EjS_cmp 54).2
 have ht:=(Much.mul_bounded h le).lt_bound zero_lt_one
 have v:max (x-y) 0<(Ej 30)⁻¹:=by rwa [← one_div,lt_div_iff₀ p]
 unfold Params.Near
 linarith only [v,le_max_left (x-y) 0]
lemma qYO {x y} (h:(AlmostLE b.sheets.sharp.v x y)):(AlmostLE z.sharp.v x y) :=
 z.near (b.near h)
lemma qYL {x y} (h:(AlmostEq b.sheets.sharp.v x y)):(AlmostEq z.sharp.v x y):=by
 exact AlmostLE.antisymm (b.qYO h.le) (b.qYO h.symm.le)
lemma qGV {x y A} (h:b.sheets.Pass x y A):z.qbl x y A :=
 ⟨b.slim h.left,b.slim h.right,h.ok,b.near h.covers⟩
lemma pass {x y A} (h:b.sheets.Pass x y A):z.Pass x y A :=
 z.qGW (b.qGV h)
lemma qSI {A} (h:b.sheets.CheapB A):z.qbA A:=by
 change z.basic.Mod (z.priceB A) at h
 exact (B35.far h z.qNn.2.2.1 (zero_lt_one.trans z.qNn.1)).le
lemma qnr {A} (h:b.sheets.CheapB A):z.CheapB A:=z.qSK (b.qSI h)
lemma board {m} (h:b.sheets.Valid m):z.Board m:=by
 change z.basic.Mod (z.load m.shift) at h
 exact (B35.far h.abs z.qNn.2.2.1 (zero_lt_one.trans z.qNn.1)).le
lemma valid {m} (h:b.sheets.Valid m):z.Valid m:=z.valid (b.board h)
lemma sit {q} (h:b.sheets.Seat q):z.Sit q:=by
 change z.basic.Mod (z.load q) at h
 exact (B35.far h.abs z.qNn.2.2.1 (zero_lt_one.trans z.qNn.1)).le
lemma seat {q} (h:b.sheets.Seat q):z.Seat q:=z.seat (b.sit h)
end Span
end OAI.NumberTheory.RankCircuits.Square
end
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX
open ScaleSeq
open HX.Obj
namespace Span
variable {z:Plates true} [Rooted z] (b:Span z)
def rx (x):Trace (z.V x) (b.sheets.V x) :=
 stitch (z.restrict b.U x) (b.sheets.den_le x)
def rf₂ (x p):Trace (z.V₂ x p) (b.sheets.V₂ x p) :=
 stitch (z.bind₂ b.U p x) (b.sheets.den₂_le p x)
def rf (x p):Trace (z.Vy x p) (b.sheets.Vy x p) :=
 ((b.rf₂ x p).on (z.film x p) (b.sheets.film x p)).off (z.slice x p) (b.sheets.slice x p)
lemma qP8:Legal b.rx:=by unfold rx;exact λI=>plot_fun λJ r x a=>Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_stitch J) (Plot.app (Sheets.legal_V z.toSheets J) ‹Plot x›)) (Plot.app (Sheets.legal_v (sheets b) J) ‹Plot x›)) (legal_auto (Sheets.den (sheets b)) J)) (Plot.app (Plot.app (Sheets.legal_restrict z.toSheets J) (legal_auto b.U J)) ‹Plot x›)) (plot_proof λi=>(b.sheets.den_le (x i)))
lemma legal_rf₂:Legal b.rf₂:=by unfold rf₂;exact λI=>plot_fun λJ r x a=>plot_fun λJ_1 r x_1 a=>Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_stitch J_1) (Plot.app (Plot.app (Sheets.legal_V₂ z.toSheets J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›)) (Plot.app (Plot.app (Plot.app (Chassis.legal_red₂ (sheets b).toChassis J_1) ‹Plot x_1›) (legal_auto (Chassis.w (sheets b).toChassis) J_1)) (Plot.app (Sheets.legal_v (sheets b) J_1) (Plot.reindex ‹Plot x› r)))) (Plot.app (Sheets.legal_den₂ (sheets b) J_1) ‹Plot x_1›)) (Plot.app (Plot.app (Plot.app (Plates.legal_bind₂ z J_1) (legal_auto b.U J_1)) ‹Plot x_1›) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))) (plot_proof λi=>(b.sheets.den₂_le (x_1 i) (x (ieval r i))))
private lemma zqp {G:Scale} {κ:Sig G} {C:HX G κ} {I:Probe}
  {X X' Y Y':I->C.Obj} {S:∀ i,(X i).Sub} {S':∀ i,(X' i).Sub}
  {T:∀ i,Trace (X i) (X' i)}
  {f:∀ i,HX.Hom (S i).obj (Y i)} {g:∀ i,HX.Hom (S' i).obj (Y' i)}
  (h:Plot X) (h':Plot X') (k:Plot Y) (k':Plot Y')
  (u:Plot S) (v:Plot S') (t:Plot T) (m:Plot f) (n:Plot g) :
  Plot (λi=>((T i).on (S i) (S' i)).off (f i) (g i)):=by
 have b:=(((((Trace.legal_on (C:=C) I).app h).app h').app t).app u).app v
 have l:=((Sub.legal_obj I).app h).app u
 have r:=((Sub.legal_obj I).app h').app v
 exact (((((((Trace.legal_off (C:=C) I).app l).app k).app r).app k').app b).app m).app n
lemma qP1:Legal b.rf:=by
 unfold rf
 exact λI=>plot_fun λJ r x a=>plot_fun λT u y hy =>
  zqp (C:=z.H) (I:=T)
   (X:=λi=>z.V₂ (x (u i)) (y i)) (X':=λi=>b.sheets.V₂ (x (u i)) (y i))
   (Y:=λi=>z.Vy (x (u i)) (y i)) (Y':=λi=>b.sheets.Vy (x (u i)) (y i))
   (S:=λi=>z.film (x (u i)) (y i)) (S':=λi=>b.sheets.film (x (u i)) (y i))
   (T:=λi=>b.rf₂ (x (u i)) (y i))
   (f:=λi=>z.slice (x (u i)) (y i)) (g:=λi=>b.sheets.slice (x (u i)) (y i))
   (((Sheets.legal_V₂ z.toSheets T).app (a.reindex u)).app hy)
   (((Sheets.legal_V₂ b.sheets T).app (a.reindex u)).app hy)
   (((Sheets.legal_Vy z.toSheets T).app (a.reindex u)).app hy)
   (((Sheets.legal_Vy b.sheets T).app (a.reindex u)).app hy)
   (((Sheets.legal_film z.toSheets T).app (a.reindex u)).app hy)
   (((Sheets.legal_film b.sheets T).app (a.reindex u)).app hy)
   (((b.legal_rf₂ T).app (a.reindex u)).app hy)
   (((Sheets.legal_slice z.toSheets T).app (a.reindex u)).app hy)
   (((Sheets.legal_slice b.sheets T).app (a.reindex u)).app hy)
variable {x} (hx:z.Slim x)
include hx
lemma ax:Anchor (b.rx x) (z.restrict b.L x) (z.restrict b.U x):=by
 apply Anchor.mk_stitch
 · rw [z.zPo,z.zPo]
   change _=_⊓b.L
   rw [inf_comm _ b.L,← inf_assoc,inf_eq_left.mpr b.le]
 · rw [z.zPo]
   change b.U⊓z.v (min z.ledge (max 0 x))⊔b.L=_⊔b.L
   rw [max_eq_right hx.1,min_eq_right hx.2]
lemma fx:Frames (b.rx x) (z.restrict b.L x) (z.restrict b.U x) :=
 (b.ax hx).frames
variable {p} (hp:z.Has p)
include hp
lemma af₂:Anchor (b.rf₂ x p) (z.bind₂ b.L p x) (z.bind₂ b.U p x):=by
 have a:=b.ax hx
 have u:z.height (z.restrict b.U x).zone=0:=by
   rw [z.zPo]
   exact z.Q.ht_zero_inf b.syncU.ht (z.ht_v _)
 apply Anchor.mk_stitch
 · rw [Plates.bind₂,Plates.bind₂,z.zPi,z.zPi,a.lo]
   exact z.Q.red_inf u b.syncL.ht hp
 · change z.red₂ p (b.sheets.v x)=_
   rw [Plates.bind₂,z.zPi,a.hi]
   exact z.Q.red_sup u b.syncL.ht hp
lemma ff₂:Frames (b.rf₂ x p) (z.bind₂ b.L p x) (z.bind₂ b.U p x) :=
 (b.af₂ hx hp).frames
lemma slice :
  Frames (b.rf x p) (z.bind b.L p x) (z.bind b.U p x) ∧
  Ported (b.rf₂ x p) (b.rf x p) (z.slice x p) (b.sheets.slice x p):=by
 have v:=z.free_V₂_dim hp x
 have u:=b.syncU.free_bind₂ hp (z.zzS hx)
 have h:=b.ff₂ hx hp
 exact h.drip_frames (z.zOy ..) (wrap_crop z.B_pos.le _) v u
  (h.roll_down (u.inf_rollIm v _))
lemma ff:Frames (b.rf x p) (z.bind b.L p x) (z.bind b.U p x) :=
 (b.slice hx hp).1
end Span
end OAI.NumberTheory.RankCircuits.Square
end
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA
open Pin21
open OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.Tropic
open OAI.NumberTheory.RankCircuits.Tropic.Steps
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX
open ScaleSeq
open VF OAI.NumberTheory.RankCircuits.HX.Obj
lemma zxA {p:HPrime} {a b} (r:SliceOK p a b) (G:Scale) :
  G.res (share p b (a*p.num))=1 - G.res (share p a b):=by
 rw [eq_sub_iff_add_eq',← Scale.res_add (r.share_mod _) (r.compl.share_mod _),
  (SliceOK.shell p r.1).add r.pos,SliceOK.share_shell p r.1,Scale.res_one]
namespace Sync
variable {z:Plates true} [Rooted z] {U} (u:Sync z U)
variable {p:HPrime} (hp:z.Has p) {x a b:(fixed ℝ)}
include u hp
set_option maxHeartbeats 400000 in
lemma zAj (hx:z.Slim x) (r:SliceOK p a b) (short:b<=2*a)
   {h} (h₀:0<h) (h₁:h<=1) (hh:0<z.G.res h) :
   z.heat p x (z.bind U p x) a b/z.B +
     z.heat p 1 ((z.bind U p 1).roll (z.B-z.G.res h)) a b/z.G.res h ≤
     (z.mass U*z.G.res (x+1+h))*z.G.res (share p a b):=by
 have hwx:=z.zzS hx
 have hy:z.Width (x+1):=⟨add_nonneg hwx.1 zero_le_one,hwx.2.add z.d.mod_one⟩
 have mh:=z.d.mod_one.of_between h₀.le h₁
 have mhg:=mh.mono (by letI:PrismAPI:=prismAPI;exact z.dLeG)
 have bar:=z.gaps.2.2.1
 have oneB:1<=z.bar:=(B35.far z.u.mod_one z.on_u.2 bar).le
 have big:=h₁.trans oneB
 have mb:=z.gaps.2.2.2.1.mono z.rG.le
 have hB:=(Scale.res_le_iff mhg mb).mpr (AlmostLE.of_le big)
 have one:z.Width 1:=⟨zero_le_one,z.d.mod_one⟩
 let w:=x+1+h
 have hw:z.Width w:=⟨add_nonneg hy.1 h₀.le,hy.2.add mh⟩
 have two:2<=z.ledge:=(z.basic.mid (z.basic.mid z.bigger)).two_le
 have ww:w<=z.ledge^2:=by
   unfold w
   linarith only [hx.2,two,h₁,mul_nonneg (sub_nonneg.mpr two) (sub_nonneg.mpr two)]
 have rw':z.G.res w=z.G.res (x+1)+z.G.res h :=
   Scale.res_add (hy.2.mono (by letI:PrismAPI:=prismAPI;exact z.dLeG)) mhg
 rcases r.2.1.eq_or_lt with rfl|lt
 · rw [z.heat_zero hp hwx _ r.1,z.heat_zero hp one _ r.1,zero_div,zero_div,add_zero]
   exact mul_nonneg (mul_nonneg (z.mass_nonneg U) (B35.nonneg (hw.2.mono (by letI:PrismAPI:=prismAPI;exact z.dLeG)) hw.1))
     (B35.nonneg (r.share_mod z.G) r.share_nonneg)
 obtain ⟨k,s,sa,sb,bnd,ex,e,mu⟩ :=
   z.recenter hp r lt short (w:=w) (by unfold w;(linarith only [hx.left,h₀])) ww
 obtain ⟨m,D,di,df,cap,d⟩ :=
   u.capacity hp ex e hw (ww.trans (pow_le_pow_left₀ (zero_lt_one.trans z.qNn.1).le z.qNk 2))
 let f y:=(z.arc p y a b).comp (z.cut p w y)
 have xw:x<=w:=by unfold w;linarith only [h₀]
 have yw:x+1<=w:=by unfold w;linarith only [h₀]
 have dx:D<=(f x).ker:=by
   have gap:z.bar*s.b<=1/2:=by
     have p₂:0<2*z.bar:=by (linarith only [z.gaps.right.right.left])
     rw [← one_div,le_div_iff₀ p₂] at bnd
     linarith only [bnd]
   have j:=d x z.bar hwx xw (by (exact le_of_lt z.gaps.right.right.left)) le_rfl (by
     have product:=z.d.mod_one.of_between (mul_pos bar s.b_pos).le (gap.trans (by norm_num))
     rw [rw']
     refine lt_of_le_of_lt ?_ (lt_add_of_pos_right _ hh)
     exact (Scale.res_le_iff ((hwx.2.add product).mono (by letI:PrismAPI:=prismAPI;exact z.dLeG)) (hy.2.mono (by letI:PrismAPI:=prismAPI;exact z.dLeG))).mpr
       (AlmostLE.of_le (by linarith only [gap])))
   rw [sa,sb,z.arc_shift hp hwx r.1,
     show z.G.res z.bar=z.B by rfl,
     (z.free_Vy_dim hp _).kill,Hom.image_le] at j
   exact j
 have dy:(f (x+1)).image D<=(z.Vy (x+1) p).rollKer (z.B-z.G.res h):=by
   have bg:s.b<=1/2:=by
     rw [← one_div,le_div_iff₀ (mul_pos zero_lt_two bar)] at bnd
     linarith only [bnd,mul_le_mul_of_nonneg_left oneB s.b_pos.le]
   have half:=mul_le_mul_of_nonneg_left bg h₀.le
   have j:=d (x+1) h hy yw h₀.le big (by
     have product:=mhg.of_between (mul_pos h₀ s.b_pos).le (by linarith only [half,h₀])
     rw [rw',Scale.res_add (hy.2.mono (by letI:PrismAPI:=prismAPI;exact z.dLeG)) product]
     have k:=(Scale.res_le_iff (product.add product) mhg).mpr (AlmostLE.of_le
       (by linarith only [half]:h*s.b+h*s.b<=h))
     rw [Scale.res_add product product] at k
     linarith only [k,hh])
   rwa [sa,sb,z.arc_shift hp hy r.1,(z.free_Vy_dim hp _).im] at j
 have bp:=z.B_pos
 have j:=zKH hh hB di df (u.qDc hp hw).kill dx dy
 rw [(u.qDc hp hw).dim,mul_div_cancel_left₀ _ bp.ne'] at j
 have l:=j.trans cap
 rw [mu,Scale.res_mul (hw.2.mono (by letI:PrismAPI:=prismAPI;exact z.dLeG)) (r.share_mod z.G), <- mul_assoc] at l
 refine le_trans (add_le_add ?_ ?_) l
 · unfold Plates.heat f
   rw [Hom.image_comp,u.cut hp hwx hw (by (apply AlmostLE.of_le;linarith only [xw,(Settings.on_G z.toSettings).2.2]))]
 exact div_le_div_of_nonneg_right (u.zvo hp hwx hw yw r.1 b _) hh.le
lemma zKI (hx:z.Slim x) (r:SliceOK p a b)
   {h:z.G.R} (h₀:0<h) (h₁:h<1) :
   z.heat p x (z.bind U p x) a b/z.B +
    z.heat p 1 ((z.bind U p 1).roll (z.B-h)) a b/h ≤
    (z.mass U*(z.G.res x+1+h))*z.G.res (share p a b):=by
 have hwx:=z.zzS hx
 have one:z.Width 1:=⟨zero_le_one,z.d.mod_one⟩
 let f a b:=z.heat p x (z.bind U p x) a b/z.B +
   z.heat p 1 ((z.bind U p 1).roll (z.B-h)) a b/h
 refine zCd (f:=f) (z.zAl hp) ?_ ?_ ?_ r
 · unfold f
   simp only [div_eq_mul_inv]
   exact λI=>plot_fun λJ r x_1 a=>plot_fun λJ_1 r x_2 a=>Plot.app (Plot.app (Scale.legal_add J_1) (Plot.app (Plot.app (Scale.legal_mul J_1) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plates.qO8 z J_1) (legal_auto p J_1)) (legal_auto x J_1)) (legal_auto (Plates.bind z U p x) J_1)) (Plot.app (Plot.asLegal ‹Plot x_1› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_2›)) (legal_auto (Params.B z.toParams)⁻¹ J_1))) (Plot.app (Plot.app (Scale.legal_mul J_1) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plates.qO8 z J_1) (legal_auto p J_1)) (legal_auto 1 J_1)) (legal_auto (Sub.roll (Plates.bind z U p 1) (Params.B z.toParams - h)) J_1)) (Plot.app (Plot.asLegal ‹Plot x_1› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_2›)) (legal_auto h⁻¹ J_1))
 · intro a b c r ab bc
   unfold f
   rw [add_add_add_comm _ _ (_/_) (_/_), <- add_div, <- add_div]
   exact add_le_add
    (div_le_div_of_nonneg_right (z.qHe hp hwx _ r ab bc) z.B_pos.le)
    (div_le_div_of_nonneg_right (z.qHe hp one _ r ab bc) h₀.le)
 · intro a b r s
   have j:=u.zAj hp hx r s (h:=h.val) (by (assumption)) (by (exact le_of_lt h₁)) (by rwa [Scale.res_val])
   rw [Scale.res_val,show z.G.res (x+1+h.val)=z.G.res x+1+h by
    rw [Scale.res_add ((hwx.2.mono (by letI:PrismAPI:=prismAPI;exact z.dLeG)).add z.G.mod_one) h.mod,
      Scale.res_add (hwx.2.mono (by letI:PrismAPI:=prismAPI;exact z.dLeG)) z.G.mod_one,Scale.res_val,Scale.res_one]] at j
   exact j
omit u hp in
private lemma strip {K:Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {a b m:K} (m₀:0 <= m) (h:∀ x:K,0<x->x<1->a<=b+x*m):a<=b:=by
 by_contra! ba
 obtain ⟨x,x₀,hx⟩:=exists_between (show (0:K) < min 1 ((a-b)/(m+1)) from
  lt_min zero_lt_one (div_pos (sub_pos.mpr ba) (by linarith)))
 rw [lt_min_iff,lt_div_iff₀ (by linarith:0 < m+1)] at hx
 linarith [h x x₀ hx.1]
lemma qHf (hx:z.Slim x) (r:SliceOK p a b) :
  z.heat p x (z.bind U p x) a b ≤
   z.B*(z.mass U*z.G.res x)*z.G.res (share p a b):=by
 rw [mul_assoc,← div_le_iff₀' z.B_pos]
 apply strip (z.mass_nonneg U)
 intro h h₀ h₁
 let c:=a*p.num
 let T:=(z.bind U p 1).roll (z.B-h)
 have hb:h<=z.B:=h₁.le.trans (by
  have h0:=(B35.far z.u.mod_one z.on_u.2 z.gaps.2.2.1).le
  simpa only [Scale.res_one] using (Scale.res_le_iff z.G.mod_one
   (z.gaps.2.2.2.1.mono z.rG.le)).mpr (AlmostLE.of_le h0))
 have one:z.Width 1:=⟨zero_le_one,z.d.mod_one⟩
 have d:T.dim/h=z.mass U:=by
  unfold T
  rw [(u.qDc hp one).dim_roll,max_eq_left (sub_nonneg.mpr hb),
   sub_sub_cancel,max_eq_left h₀.le,Scale.res_one,mul_one,mul_div_cancel_left₀ _ h₀.ne']
 have both:z.mass U<=z.heat p 1 T a b/h+z.heat p 1 T b c/h:=by
  rw [← d,← add_div]
  exact div_le_div_of_nonneg_right (z.qHg hp one T r) h₀.le
 have base:=u.zKI hp (show z.Slim 0 from ⟨le_rfl,(zero_lt_one.trans z.qNn.1).le⟩) r.compl h₀ h₁
 rw [Scale.res_zero,zxA r] at base
 have nn:0<=z.heat p 0 (z.bind U p 0) b c/z.B :=
  div_nonneg (Sub.dim_nonneg _) z.B_pos.le
 unfold T c at *
 linarith [u.zKI hp hx r h₀ h₁]
lemma qHh (hx:z.Slim x) (r:SliceOK p a b) :
  z.heat p x (z.bind U p x) a b =
   z.B*(z.mass U*z.G.res x)*z.G.res (share p a b):=by
 apply le_antisymm (u.qHf hp hx r)
 have l:=u.qHf hp hx r.compl
 rw [zxA r] at l
 have w:=z.zzS hx
 have e:=z.qHg hp w (z.bind U p x) r
 rw [(u.qDc hp w).dim] at e
 linarith
lemma arc (hx:z.Slim x) (ha:0<a) (b) :
   (z.arc p x a b).image (z.bind U p x)<=z.bind U p x:=by
 have w:=z.zzS hx
 have f:=z.arc_on hp w ha
 rcases le_total b a with ba|ab
 · rw [f.of_le ba,Hom.image_le]
   intro _ _ _
   simp
 rcases le_total (a*p.num) b with cb|bc
 · rw [f.of_ge cb,qJc]
 have r:SliceOK p a b:=⟨ha,ab,bc⟩
 rw [← Sub.leak_eq_zero,(f.proj b).leak, <- f.right,
   <- RadialView.slice,z.arc_step hp w ha ab bc le_rfl,
   <- Plates.heat, <- Plates.heat,u.qHh hp hx r,u.qHh hp hx r.compl,
   zxA r,(u.qDc hp w).dim]
 ring
end Sync
end OAI.NumberTheory.RankCircuits.Square
end
section
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.NSA.Pin21
section
open OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.Tropic
open OAI.NumberTheory.RankCircuits.Tropic.Steps
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX
open ScaleSeq
open VF
namespace Params
variable (z:Params)
lemma zOQ:z.Seat 0:=by
 rw [Seat,show ((0:(fixed ℕ)):(fixed ℤ))=0 by (refine (askSt start _).use ?_;intro _);rfl]
 rw [load_zero]
 (exact Scale.mod_std _ _)
lemma zLi (p m):z.unwind p 0 m=m:=by
 rw [unwind,show ((0:(fixed ℕ)):(fixed ℤ))=0 by (refine (askSt start _).use ?_;intro _);rfl]
 simp
lemma zNP:z.Wide z.floorWide:=by
 have g:z.u.mid z.basic<z.d:=z.gaps_floorWide.2.2
 exact ⟨⟨(zero_lt_one.trans z.gaps_floorWide.1).le,Scale.le_def.mp g.le⟩,le_rfl⟩
lemma qzV {s p} (hs:z.Live s) (hp:z.Has p) :
  s.t*p.log<=z.floorWide:=by
 let g:=z.u.mid (z.u.mid z.basic)
 have m:g.Mod s.t:=(B35.selfMod g).of_between s.t_pos.le hs.2.2
 have v:z.u<g:=z.gaps_slotCap.2.1
 exact (B35.far (m.mul ((z.log_mod p hp).mono v.le)) z.gaps_slotCap.2.2
  (zero_lt_one.trans z.gaps_floorWide.1)).le
lemma qzZ {s p} (hs:z.Live s) (hp:z.Has p):z.Slim (s.t*p.log):=by
 have w:z.u.mid z.basic<z.basic:=z.qNn.2.1
 have y:z.basic.Mod z.floorWide:=Scale.le_def.mp w.le
 exact ⟨(mul_pos s.t_pos p.log_pos).le,(z.qzV hs hp).trans
  (B35.far y z.qNn.2.2.1 (zero_lt_one.trans z.qNn.1)).le⟩
end Params
namespace Plates
section
variable {plain:Bool} (z:Plates plain)
variable [Pages z]
variable {s p} (hs:z.Live s) (hp:z.Has p)
include hs hp
lemma qvI:z.ver₂ s p 1=Hom.id _:=by
 have hw:=z.zNP
 have e:=z.ey₂_vy₂ hs hp hw.1.diag
 rw [z.vy₂_one hp hw.1,Hom.comp_id] at e
 apply Hom.ext;intro y
 obtain ⟨x,rfl⟩:=(z.ey₂_wide hs hp hw).1 y
 simpa using (Hom.congr e x).symm
lemma zOx {q} (hq:z.Seat q) (m):Wrap (z.pour s p q m) z.B :=
 ⟨z.pour_surj hs hp hq m,z.roll_le_tray hs hp hq m,z.pour_ker hs hp hq m⟩
lemma zJU:z.tray s p 0 .canon=(z.Y₂ s p).rollIm (z.B/2):=by
 simpa only [Params.zLi] using z.tray_unwind hs hp z.zOQ
lemma qXJ {x} (hx:z.Width x) :
   Mounts (z.ey₂ s p x) (z.ey s p x) (z.slice x p) (z.pour s p 0 .canon):=by
 have h:=z.pour_ey hs hp z.zOQ hx
 rwa [show ((0:(fixed ℕ)):(fixed ℤ))=0 by (refine (askSt start _).use ?_;intro _);rfl,z.powMat_zero,
   z.qvI hs hp,Hom.id_comp] at h
lemma dim_eye_arc {x} (hx:z.Width x) (e:s.t*p.log=x)
  {T} (t:T<=(z.arc p x s.a s.b).range) :
  ((z.ey s p x).image T).dim=T.dim:=by
 have i:=((z.ey_arc_surj hs hp hx e).range)
 rw [Hom.range,Hom.image_comp,Hom.image_top] at i
 have d:=(z.ey s p x).dim_inf_ker_add_image (z.arc p x s.a s.b).range
 have f:=z.arc_free_mass hp hx s.a_pos s.lt.le (slot_slice p s).2.2
 rw [show x*(hlog (s.b/s.a)/p.log)=s.mu from e ▸ slot_share p s] at f
 rw [i,f.dim,Obj.Sub.dim_top,(z.free_Y_mass hs hp z.valid_canon).dim] at d
 apply sub_eq_zero.mp
 linarith [Obj.Sub.dim_mono (inf_le_inf t (le_refl (z.ey s p x).ker)),
  (T⊓(z.ey s p x).ker).dim_nonneg,(z.ey s p x).dim_inf_ker_add_image T]
end
variable (z:Plates true)
def knot₂ (U:z.C.Zone z.w) (s p) :=
 (z.ey₂ s p z.floorWide).image (z.bind₂ U p z.floorWide)
def knot (U:z.C.Zone z.w) (s p m) :=
 drip (z.pour s p 0 m) (z.knot₂ U s p)
lemma legal_knot₂:Legal z.knot₂:=by unfold knot₂;exact λI=>plot_fun λJ r x a=>plot_fun λJ_1 r x_1 a=>plot_fun λJ_2 r_1 x_2 a=>Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_image J_2) (Plot.app (Plot.app (Sheets.legal_V₂ z.toSheets J_2) (legal_auto (Params.floorWide z.toParams) J_2)) ‹Plot x_2›)) (Plot.app (Plot.app (legal_Y₂ z J_2) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) ‹Plot x_2›)) (Plot.app (Plot.app (Plot.app (legal_ey₂ z J_2) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) ‹Plot x_2›) (legal_auto (Params.floorWide z.toParams) J_2))) (Plot.app (Plot.app (Plot.app (legal_bind₂ z J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) ‹Plot x_2›) (legal_auto (Params.floorWide z.toParams) J_2))
lemma qPk:Legal z.knot:=by unfold knot;exact λI=>plot_fun λJ r x a=>plot_fun λJ_1 r x_1 a=>plot_fun λJ_2 r_1 x_2 a=>plot_fun λJ_3 r_2 x_3 a=>Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_drip J_3) (Plot.app (Plot.app (legal_Y₂ z J_3) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.app (Plot.app (legal_Y z J_3) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))) ‹Plot x_3›)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_tray z J_3) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))) (legal_auto 0 J_3)) ‹Plot x_3›)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_pour z J_3) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))) (legal_auto 0 J_3)) ‹Plot x_3›)) (Plot.app (Plot.app (Plot.app (legal_knot₂ z J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))
lemma knot₂_mono {U V} (h:U<=V) (s p) :
  z.knot₂ U s p<=z.knot₂ V s p :=
 Hom.image_mono _ (z.bind₂_mono h ..)
lemma knot_mono {U V} (h:U<=V) (s p m) :
  z.knot U s p m<=z.knot V s p m :=
 drip_mono _ (z.knot₂_mono h ..)
end Plates
open OAI.NumberTheory.RankCircuits.HX.Obj
namespace Sync
variable {z:Plates true} [Rooted z] {U} (u:Sync z U)
variable {s p} (hs:z.Live s) (hp:z.Has p)
include u hs hp
lemma qus {x} (hx:z.Width x) :
  ((z.ey s p x).image (z.bind U p x)).dim =
   (((z.ey₂ s p x).image (z.bind₂ U p x)).roll z.B).dim :=
 dim_crop (z.qXJ hs hp hx) (z.zOx hs hp z.zOQ _)
  (z.free_V₂_dim hp _) (z.free_Y₂_mass hs hp)
  (half_pos z.B_pos).le (half_lt_self z.B_pos).le rfl
  (z.zJU hs hp) (u.free_bind₂ hp hx)
lemma dim_eye_arc {x} (e:s.t*p.log=x) :
  ((z.ey s p x).image ((z.arc p x s.a s.b).image (z.bind U p x))).dim =
   z.B*(z.mass U*z.G.res s.mu):=by
 have slim:z.Slim x:=e ▸ z.qzZ hs hp
 have hx:=z.zzS slim
 rw [z.dim_eye_arc hs hp hx e (Hom.image_le_range ..), <- Plates.heat,
  u.qHh hp slim (slot_slice p s)]
 rw [← slot_share p s,e,Scale.res_mul (hx.2.mono (by letI:PrismAPI:=prismAPI;exact z.dLeG)) ((slot_slice p s).share_mod _)]
 ring
lemma ey₂_mono {x y} (hx:z.Width x) (hy:z.Width y) (h:(AlmostLE z.sharp.v x y)) :
  (z.ey₂ s p x).image (z.bind₂ U p x)<=(z.ey₂ s p y).image (z.bind₂ U p y):=by
 have i:=(z.ey₂ s p y).image_mono (u.vy₂ hp (hx.pass hy h))
 rwa [← Hom.image_comp,z.ey₂_vy₂ hs hp (hx.pass hy h),z.qvI hs hp,Hom.id_comp] at i
lemma qLJ {x} (hx:z.Wide x) :
  z.bind₂ U p x⊓(z.ey₂ s p x).ker =
   z.onDouble p (z.restrict U x⊓(z.ev s x).ker) ∧
  ((z.ey₂ s p x).image (z.bind₂ U p x)).Free (2*z.B) (z.mass U*z.G.res s.mu):=by
 let J:=(z.ey₂ s p x).image (z.bind₂ U p x)
 have b:=z.B_pos
 have lower:2*z.B*(z.mass U*z.G.res s.mu)<=J.dim:=by
  have slim:z.Slim (s.t*p.log):=z.qzZ hs hp
  have hw:=z.zzS slim
  have i:z.B*(z.mass U*z.G.res s.mu)<=(J.roll z.B).dim:=by
   rw [← u.dim_eye_arc hs hp rfl]
   apply le_trans (Sub.dim_mono (Hom.image_mono _ (u.arc hp slim s.a_pos s.b)))
   rw [u.qus hs hp hw]
   exact Sub.dim_mono (Sub.roll_mono _ (u.ey₂_mono hs hp hw hx.width (AlmostLE.of_le ((z.qzV hs hp).trans hx.2))))
  have k:J.roll (2*z.B) = ⊥ :=
   bot_unique ((Sub.roll_le_rollIm ..).trans (z.free_Y₂_mass hs hp).kill.le)
  have pos:0<2*z.B:=by linarith
  have c:=Sub.roll_chord k (mul_div_cancel₀ J.dim pos.ne').symm b.le (by linarith)
  rw [show 2*z.B-z.B=z.B by ring, <- mul_div_assoc,le_div_iff₀ pos] at c
  apply le_of_mul_le_mul_left _ b
  linarith [mul_le_mul_of_nonneg_right i pos.le]
 have incl:z.onDouble p (z.restrict U x⊓(z.ev s x).ker) ≤
   z.bind₂ U p x⊓(z.ey₂ s p x).ker:=by
  apply le_inf (z.zan p inf_le_left)
  rw [← Sub.zone_le,z.zPi,(z.ey₂_wide hs hp hx).2]
  exact z.Q.red_mono _ (Sub.zone_le.mpr inf_le_right)
 have d:=(z.ev s x).dim_inf_ker_add_image (z.restrict U x)
 rw [u.qyu hs hx.width (AlmostLE.of_le (hs.lt.le.trans hx.2)),u.dim_restrict hx.width,u.dim_restrict hs.mu] at d
 have eq:=(Sub.eq_of_le_of_dim_ge incl (by
  rw [(z.qDi hp _).dim]
  have w:=(z.ey₂ s p x).dim_inf_ker_add_image (z.bind₂ U p x)
  rw [(u.free_bind₂ hp hx.width).dim, <- d,mul_add] at w
  unfold J at lower
  linarith only [w,lower])).symm
 refine ⟨eq,?_⟩
 have k:=z.qDi hp (z.restrict U x⊓(z.ev s x).ker)
 rw [← eq] at k
 have j:=(u.free_bind₂ hp hx.width).image _ k
 rwa [← d,add_sub_cancel_left] at j
lemma free_knot₂ :
  (z.knot₂ U s p).Free (2*z.B) (z.mass U*z.G.res s.mu) :=
 (u.qLJ hs hp z.zNP).2
lemma qDg (m) :
  (z.knot U s p m).Free z.B (z.mass U*z.G.res s.mu) :=
 (z.zOx hs hp z.zOQ m).free_drip (z.free_Y₂_mass hs hp) (u.free_knot₂ hs hp)
lemma ey₂_eq {x} (hx:z.Wide x) :
  (z.ey₂ s p x).image (z.bind₂ U p x)=z.knot₂ U s p:=by
 symm
 apply Sub.eq_of_le_of_dim_ge (u.ey₂_mono hs hp z.zNP.width hx.width (by (apply AlmostLE.of_le;linarith only [hx.right,(Settings.on_r z.toSettings).right,z.gaps.right.left])))
 rw [(u.qLJ hs hp hx).2.dim,(u.qLJ hs hp z.zNP).2.dim]
lemma ey₂ {x} (hx:z.Width x) :
  (z.ey₂ s p x).image (z.bind₂ U p x)<=z.knot₂ U s p:=by
 rcases le_total x z.floorWide with h|h
 · exact u.ey₂_mono hs hp hx z.zNP.width (by (apply AlmostLE.of_le;linarith only [h,(Settings.on_r z.toSettings).right,z.gaps.right.left]))
 exact (u.ey₂_eq hs hp ⟨hx,h⟩).le
lemma ey {x} (hx:z.Width x) :
  (z.ey s p x).image (z.bind U p x)<=z.knot U s p .canon :=
 (z.qXJ hs hp hx).drip_le (u.ey₂ hs hp hx)
lemma qzC {x} (e:s.t*p.log=x) :
  (z.ey s p x).image ((z.arc p x s.a s.b).image (z.bind U p x)) =
   z.knot U s p .canon:=by
 apply Sub.eq_of_le_of_dim_ge ((Hom.image_mono _
  (u.arc hp (e ▸ z.qzZ hs hp) s.a_pos s.b)).trans (u.ey hs hp (e ▸ z.zzS (z.qzZ hs hp))))
 rw [u.dim_eye_arc hs hp e,(u.qDg hs hp _).dim]
lemma qzD {x} (hx:z.Width x) (h:(AlmostLE z.sharp.v (s.t*p.log) x)) :
  (z.ey s p x).image (z.bind U p x)=z.knot U s p .canon:=by
 apply Sub.eq_of_le_of_dim_ge (u.ey hs hp hx)
 have hw:z.Width (s.t*p.log):=z.zzS (z.qzZ hs hp)
 rw [← u.qzC hs hp rfl]
 apply le_trans (Sub.dim_mono (Hom.image_mono _ (u.arc hp (z.qzZ hs hp) s.a_pos s.b)))
 rw [u.qus hs hp hx,u.qus hs hp hw]
 exact Sub.dim_mono (Sub.roll_mono _ (u.ey₂_mono hs hp hw hx h))
lemma res₂ {t} (ht:t <= s) :
  (z.res₂ s t p).image (z.knot₂ U s p)=z.knot₂ U t p:=by
 unfold Plates.knot₂
 rw [← Hom.image_comp,z.res₂_ey₂ hs ht hp z.zNP.width]
lemma resY {t m} (ht:t <= s) (hm:z.Valid m) :
  (z.resY s t p m).image (z.knot U s p m)<=z.knot U t p m :=
 (z.pour_res hs ht hp z.zOQ hm).drip_le (u.res₂ hs hp ht).le
lemma ver₂_short {A} (ha:z.OK A) (small:z.d.Mod (z.ht A)) :
  (z.ver₂ s p A).image (z.knot₂ U s p)<=z.knot₂ U s p:=by
 have hy:z.Width (z.floorWide+z.ht A) :=
  ⟨add_nonneg z.zNP.width.1 (z.ht_nonneg _),z.zNP.width.2.add small⟩
 have i:z.Pass z.floorWide _ A:=⟨z.zNP.width,hy,ha,by (apply AlmostLE.of_le;linarith only [(Settings.on_r z.toSettings).right,z.gaps.right.left])⟩
 unfold Plates.knot₂
 rw [← Hom.image_comp, <- z.ey₂_vy₂ hs hp i,Hom.image_comp]
 exact (Hom.image_mono _ (u.vy₂ hp i)).trans (u.ey₂ hs hp hy)
lemma qv4 {q m} (hq:z.Seat q) (hm:z.Valid m) :
   drip (z.pour s p q m) (z.knot₂ U s p)=z.knot U s p m:=by
 symm
 apply Sub.eq_of_le_of_dim_ge
 · have e:=z.pour_more hs hp z.zOQ hq hm (by (refine (askSt (adB1 start q) _).use ?_;rintro ⟨_,q⟩);exact Nat.zero_le _)
   rw [show ((0:(fixed ℕ)):(fixed ℤ))=0 by (refine (askSt start _).use ?_;intro _);rfl,sub_zero] at e
   rw [← qJc (z.knot U s p m)]
   exact e.drip_le (u.ver₂_short hs hp (z.ok_powMat z.q q) ((z.fare29 (p:=z.q) z.q_mem hq).of_between (z.ht_nonneg _) (z.ht_powMat _ _)))
 · rw [((z.zOx hs hp hq m).free_drip (z.free_Y₂_mass hs hp) (u.free_knot₂ hs hp)).dim,
    (u.qDg hs hp m).dim]
end Sync
end OAI.NumberTheory.RankCircuits.Square
end
end
section
open OAI.NumberTheory.RankCircuits.Growth
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX
open ScaleSeq
open HX.Obj
namespace Sync
variable {z:Plates true} [Rooted z] {U} (u:Sync z U)
variable {s p} (hs:z.Live s) (hp:z.Has p)
include u hs hp
lemma ziG {b h} {e:(fixed ℕ)} (hb:z.Width b)
   (he:(AlmostEq z.sharp.v b (z.fare p e))) (hh:z.G.Mod h)
   (g:(AlmostLE z.sharp.v (b+h*s.b) (s.t*p.log))) :
   let K:=z.knot U s p .canon
   let D:=(z.powY s p .canon e).range
   let E:=(z.Y s p .canon).rollIm (z.G.res h)
   K⊓(D⊔E)<=K⊓D⊔K⊓E:=by
 rcases le_total h 0 with neg|pos
 · have t:(z.Y s p .canon).rollIm (z.G.res h) = ⊤ :=
     top_unique (le_trans (rollIm_zero).ge (rollIm_anti _ (by simpa only [Scale.res_zero] using (Scale.res_le_iff hh z.G.mod_zero).mpr (AlmostLE.of_le neg))))
   rw [t]
   simp
 let x:=s.t*p.log
 have slim:z.Slim x:=z.qzZ hs hp
 have hx:=z.zzS slim
 have bx:(AlmostLE z.sharp.v b x):=(AlmostLE.of_le (le_add_of_nonneg_right (mul_nonneg pos s.b_pos.le))).trans g
 let y:=max 0 (x-b)
 have hy:z.Width y:=⟨le_max_left _ _,z.d.mod_zero.max (hx.2.sub hb.2)⟩
 have add:(AlmostEq z.sharp.v (b+y) x):=by
   unfold y
   rcases le_total b x with k|k
   · rw [max_eq_right (sub_nonneg.mpr k)]
     exact AlmostEq.fromEq (by ring)
   · rw [max_eq_left (sub_nonpos.mpr k),add_zero]
     exact bx.antisymm (AlmostLE.of_le k)
 obtain ⟨cut,spl⟩:=u.qrA hp hb hy hx add he
 intro K D E o c inboth
 obtain ⟨k,d⟩:=Sub.mem_inf.mp inboth
 obtain ⟨v,vArc,rfl⟩:=Hom.mem_image.mp ((u.qzC hs hp (x:=x) rfl).ge k)
 have vu:=u.arc hp slim s.a_pos s.b vArc
 have pv:(((z.ey s p x).preimage (D⊔E)).contains v):=Hom.mem_preimage.mpr d
 unfold D E at pv
 rw [z.ey_prefix_eq hs hp hx hb bx he hh g,Hom.mem_preimage,
   <- z.cut_arc hp hb hx bx s.a_pos,Hom.comp_apply,
   ((z.arc_on hp hx s.a_pos).proj s.b).fixed vArc] at pv
 let w:=z.vy p b x 1 (z.cut p x b v)
 have wu:=u.vy hp (hb.pass hx bx)
   (Hom.mem_image_of_mem _ (cut.le (Hom.mem_image_of_mem _ vu)))
 have diff:=(z.bind U p x).sub_mem vu wu
 refine Sub.mem_sup.mpr ⟨_,Sub.mem_inf.mpr ⟨u.ey hs hp hx (Hom.mem_image_of_mem _ diff), ?_⟩,
   _,Sub.mem_inf.mpr ⟨u.ey hs hp hx (Hom.mem_image_of_mem _ wu),
     Hom.apply_mem_rollIm _ (Hom.apply_mem_rollIm _ pv)⟩,by simp⟩
 have n:(((z.cut p x b).ker).contains (v - w)):=by
   unfold w
   rw [Hom.mem_ker,Hom.apply_sub, <- Hom.comp_apply,z.cut_vy hp hb hx bx]
   simp
 obtain ⟨r,_,eq⟩:=Hom.mem_image.mp (spl.le (Sub.mem_inf.mpr ⟨diff,n⟩))
 rw [← eq, <- Hom.comp_apply,z.ey_vy hs hp (z.zdQ hy hx (by (apply AlmostLE.absorb (AlmostEq.le add) (AlmostEq.le (AlmostEq.symm he));linarith only []))),Hom.comp_apply]
 exact Hom.mem_range.mpr ⟨_,rfl⟩
end Sync
end OAI.NumberTheory.RankCircuits.Square
end
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX
open ScaleSeq
section
variable {G:Scale} {kx:Sig G} {C:HX G kx} {X Y Z:C.Obj}
variable (f:(HX.Hom Z Z)) (x:(HX.Hom X Z)) (y:(HX.Hom Y Z))
lemma qoV (x:(HX.Hom X Z)) (U:X.Sub) :
  U.zone.dim - (U⊓x.ker).zone.dim=(x.image U).dim:=by
 have h:=x.dim_inf_ker_add_image U
 unfold Obj.Sub.dim at *
 linarith
def toll:(HX.Hom ((HX.Obj.prod X Y)) Z):=(-f.comp x).copair y
lemma zIZ:(toll f x y).ker=(x.prod y).preimage f.graph:=by
 apply HX.Obj.Sub.ext;intro v;simp [toll]
 rw [add_comm,← sub_eq_add_neg,sub_eq_zero,eq_comm]
lemma zIX (U:X.Sub) (V:Y.Sub) :
   (toll f x y).image (U.prod V)=f.image (x.image U)⊔y.image V:=by
 rw [← Hom.image_comp]
 apply HX.Obj.Sub.ext
 intro v
 rw [Hom.mem_image,Obj.Sub.mem_sup]
 constructor
 · rintro ⟨a,m,rfl⟩
   obtain ⟨u,v⟩:=Obj.Sub.mem_prod.mp m
   exact ⟨_,(f.comp x).mem_image_of_mem (U.neg_mem u),_,y.mem_image_of_mem v,by simp [toll]⟩
 · rintro ⟨a,m,b,n,rfl⟩
   obtain ⟨u,um,rfl⟩:=Hom.mem_image.mp m
   obtain ⟨v,vm,rfl⟩:=Hom.mem_image.mp n
   exact ⟨Obj.El.pair (-u) v,by simp [um,vm],by simp [toll]⟩
end
namespace Plates
section
variable {plain:Bool} (z:Plates plain)
def row (s x y A):=toll (z.br s A) (z.ev s x) (z.ev s y)
lemma zsh (s x y A):(z.row s x y A).ker.zone=z.MM s x y A:=by
 rw [row,zIZ]
 rfl
end
variable (z:Plates true) [Rooted z]
def air:Air z:=(Rooted.has_air (z:=z)).choose
lemma qkn:AirPage z.air:=(Rooted.has_air (z:=z)).choose_spec
def row₂ (s p x y A):=toll (z.air.fly₂ s p (z.atPrime p A)) (z.ey₂ s p x) (z.ey₂ s p y)
end Plates
open OAI.NumberTheory.RankCircuits.HX.Obj
namespace Sync
variable {z:Plates true} [Rooted z] {U} (u:Sync z U)
variable {s p} (hs:z.Live s) (hp:z.Has p)
include u hs
lemma row {x y A} (hx:z.Width x) (hy:z.Wide y) (ha:z.CheapB A) :
  (z.row s x y A).image ((z.restrict U x).prod (z.restrict U y))=z.restrict U s.mu:=by
 rw [Plates.row,zIX,u.qyu hs hy.width (AlmostLE.of_le (hs.lt.le.trans hy.2))]
 exact sup_eq_right.mpr ((Hom.image_mono _ (u.ev hs hx)).trans (u.br hs ha))
include hp
lemma zsl {x y A} (hx:z.Wide x) (hy:z.Wide y) (ha:z.CheapB A)
  (f:z.FliesB s p .canon .canon A) :
  let T:=(z.restrict U x).prod (z.restrict U y)
  let T₂:=(z.bind₂ U p x).prod (z.bind₂ U p y)
  z.red₂ p (T⊓(z.row s x y A).ker).zone=(T₂⊓(z.row₂ s p x y A).ker).zone ∧
   (z.air.fly₂ s p (z.atPrime p A)).image (z.knot₂ U s p)<=z.knot₂ U s p:=by
 intro T T₂
 let D:=(T⊓(z.row s x y A).ker).zone
 let R:=z.row₂ s p x y A
 have e:z.red₂ p T.zone=T₂.zone:=by
  change z.Q.red p ((z.restrict U x).zone.prod (z.restrict U y).zone) =
   (z.onDouble p (z.restrict U x)).zone.prod (z.onDouble p (z.restrict U y)).zone
  rw [z.Q.red_prod,z.zPi,z.zPi]
 have i:z.red₂ p D<=(T₂⊓R.ker).zone:=by
  have k:z.red₂ p D<=T₂.zone:=e ▸ z.Q.red_mono p inf_le_left
  refine le_inf k ?_
  have j:=Hom.image_le.mp (z.qkn.emit₂_MM hs hp hx hy ha f)
  rw [← zIZ] at j
  have l:z.red₂ p D<=z.red₂ p (z.MM s x y A):=by
   rw [← z.zsh]
   exact z.Q.red_mono p inf_le_right
  intro _ a h
  rw [← Sub.view_mem (h:=T₂.hi (k h))]
  exact j (Obj.mem_hull.mpr ⟨_,l h,_,rfl⟩)
 have im:R.image T₂ =
   (z.air.fly₂ s p (z.atPrime p A)).image (z.knot₂ U s p)⊔z.knot₂ U s p:=by
  unfold R T₂ Plates.row₂
  rw [zIX,u.ey₂_eq hs hp hx,u.ey₂_eq hs hp hy]
 have j:z.knot₂ U s p<=R.image T₂:=im ▸ le_sup_right
 have d₂:=qoV R T₂
 have d:T₂.zone.dim - (z.red₂ p D).dim=(z.knot₂ U s p).dim:=by
  rw [← e,Chassis.red₂,Chassis.red₂,z.Q.dim_red_pos hp,z.Q.dim_red_pos hp,← mul_sub]
  unfold D T
  rw [qoV,u.row hs hx.width hy ha,u.dim_restrict hs.mu,(u.free_knot₂ hs hp).dim]
 refine ⟨Zone.eq_of_le_of_dim_ge i ?_, ?_⟩
 · linarith [Sub.dim_mono j]
 apply sup_eq_right.mp
 rw [← im]
 exact (Sub.eq_of_le_of_dim_ge j (by linarith [Zone.dim_mono i])).symm
lemma fly₂_branch {A} (ha:z.CheapB A) (f:z.FliesB s p .canon .canon A) :
  (z.air.fly₂ s p (z.atPrime p A)).image (z.knot₂ U s p)<=z.knot₂ U s p :=
 (u.zsl hs hp z.zNP z.zNP ha f).2
end Sync
end OAI.NumberTheory.RankCircuits.Square
end
end
section
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.NSA.Pin21
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX
open ScaleSeq
open Real NumberField Module
private lemma zKc {K:Type} [Field K] [NumberField K] (k:Kit K)
   (p:Nat.Primes) (n d:ℕ) {x:K} (hx:IsIntegral ℤ x) :
   ∃ a b:K,IsIntegral ℤ a/\IsIntegral ℤ b ∧
    house a<=log (finrank ℚ K)+k.cost+((n:ℝ)+d)*log p.val ∧
    a+(p.val:K)^n*((p.val:K)^d*b)=x:=by
 classical
 let N:=p.val^(n+d)
 have hN:0<N:=pow_pos p.property.pos _
 let u:𝓞 K:=⟨x,hx⟩
 let f:=k.b.equivFun
 let y:=f.symm λj=>f u j/(N:ℤ)
 refine ⟨_,y,(u - N•y).2,y.2,?_,?_⟩
 · have hd:(1:ℝ)<=finrank ℚ K:=by exact_mod_cast Module.finrank_pos
   have hn:(1:ℝ)<=N:=by exact_mod_cast hN
   rw [show ((n:ℝ)+d)*log p.val=log N by unfold N;rw [Nat.cast_pow,log_pow,Nat.cast_add]]
   refine house_le.mpr ⟨add_nonneg (add_nonneg (log_nonneg hd) k.nonneg) (log_nonneg hn),λσ => ?_⟩
   rw [exp_add,exp_add,exp_log (by linarith),exp_log (by linarith),mul_assoc]
   refine k.arch_size (x:=u - N•y) (B:=N) ?_ σ
   intro j
   have e:f (u - N•y) j=f u j % N:=by
    rw [map_sub,map_nsmul,Pi.sub_apply,Pi.smul_apply,nsmul_eq_mul,
     LinearEquiv.apply_symm_apply]
    exact (sub_eq_iff_eq_add.mpr (Int.emod_add_mul_ediv ..).symm)
   have m:(0:ℤ)<N:=by exact_mod_cast hN
   rw [← k.b.equivFun_apply,e]
   exact_mod_cast (abs_of_nonneg (Int.emod_nonneg _ m.ne')).le.trans (Int.emod_lt_of_pos _ m).le
 · rw [nsmul_eq_mul]
   change (x - ((N:𝓞 K):K)*(y:K))+_=x
   rw [show ((N:𝓞 K):K)=(N:K) from map_natCast (algebraMap (𝓞 K) K) N]
   simp [N,pow_add,mul_assoc]
namespace Params
variable (z:Params)
def qAu:=hlog z.k.dg+z.k.kitCost z.kit
def zeK (p:HPrime) (d:(fixed ℕ)) :=
 (hlog (hcard z.L)+(z.qAu+((z.n:(fixed ℝ))+d)*p.log))/z.n
abbrev qRF (p:HPrime) (e:(fixed ℕ)) (A:z.branch) :=
 z.vert (z.powMat p e)*A
private lemma qRG (p d) (A:z.branch) :
  z.qRF p d A=z.k.primePow p d•A:=by
 refine (inspectHeld (hold (adB1 (adB1 (adB1 (adB1 (adB1 start z.k) z.L) p) d) A)
  z.finite.out) _).use ?_
 rintro ⟨⟨⟨⟨⟨⟨_,fld⟩,L⟩,p⟩,d⟩,A⟩,hf⟩
 letI:=hf
 letI:=Fintype.ofFinite L
 funext σ
 simp [Matrix.smul_mul]
def qcd (p:HPrime) (d:(fixed ℕ)) (A B:z.branch) :=
 (∃ F,z.OkB F/\B=z.qRF p d F) ∧
 ∃ C,z.OkB C/\z.htB C<=z.zeK p d/\A=C+z.qRF p z.n B
private lemma chain {X:Type} {ok:X->Prop} {p:X->X->Prop}
  (step:∀ x,ok x -> ∃ y,p x y/\ok y)
  {x} (h:ok x):∃ f:ℕ->X,f 0=x /\ ∀ i,p (f i) (f (i+1)):=by
 choose g e v using λx:{x // ok x}=>step x x.2
 let f:ℕ -> {x // ok x}:=Nat.rec ⟨x,h⟩ λ _ y=>⟨g y,v y⟩
 exact ⟨λi=>(f i).val,rfl,λi=>e (f i)⟩
open NSA.Tiny NSA.Transfer NSA.ShelfModel
private abbrev qau (k:StationField) (L:Type) :=
 (k.K ≃ₐ[ℚ] k.K)->Matrix L L k.K
private def okAt {k:StationField} {L:Type} (a:qau k L) :=
 ∀ σ i j,IsIntegral ℤ (a σ i j)
private def zeJ (k:StationField) (t:Kit k.K) (L:Type) (n:ℕ) (p:Nat.Primes) (d:ℕ) :=
 (log (Nat.card L)+(log (finrank ℚ k.K)+t.cost+((n:ℝ)+d)*log p.val))/(n:ℝ)
private def mulAt (k:StationField) (p:Nat.Primes) (d:ℕ):=(p.val:k.K)^(d:ℤ)
private def zeV (k:StationField) (L:Type) (n:ℕ) (p:Nat.Primes) (d:ℕ)
  (cost:ℝ) (a b:qau k L) :=
 (∃ f,okAt (k:=k) (L:=L) f/\b=mulAt k p d•f) ∧
 ∃ c,okAt (k:=k) (L:=L) c/\(⨆ σ,rowHt (c σ))/(n:ℝ)<=cost ∧
  a=c+mulAt k p n•b
private lemma zeV.step (k:StationField) (t:Kit k.K) (L:Type) [Finite L] [Nonempty L]
   (n:ℕ) (hn:0<n) (p:Nat.Primes) (d:ℕ) (A:qau k L)
   (h:okAt (k:=k) A) :
   ∃ B,zeV k L n p d (zeJ k t L n p d) A B/\okAt (k:=k) B:=by
 classical
 letI:=Fintype.ofFinite L
 let C:=log (finrank ℚ k.K)+t.cost+((n:ℝ)+d)*log p.val
 choose a b ia ib small e using λσ i j=>zKc t p n d (h σ i j)
 let Y:qau k L:=λσ=>Matrix.of (b σ)
 refine ⟨mulAt k p d•Y,⟨⟨Y,ib,rfl⟩,λσ=>Matrix.of (a σ),ia,?_,?_⟩,?_⟩
 · unfold zeJ
   apply div_le_div_of_nonneg_right _ (by positivity)
   refine ciSup_le (λσ => ?_)
   have c₀:0<=C :=
    (house_nonneg _).trans (small σ (Classical.arbitrary L) (Classical.arbitrary L))
   have pos:(1:ℝ)<=Nat.card L:=by exact_mod_cast Nat.card_pos
   refine rowHt_le.mpr ⟨add_nonneg (log_nonneg pos) c₀, ?_⟩
   intro τ i
   rw [exp_add,exp_log (by linarith),Nat.card_eq_fintype_card]
   apply le_trans (Finset.sum_le_sum (λj _=>(house_le.mp (small σ i j)).2 τ))
   simp
 · funext σ
   ext i j
   simpa [mulAt,Y] using (e σ i j).symm
 · intro σ i j
   change IsIntegral ℤ (mulAt k p d*b σ i j)
   simp only [mulAt,zpow_natCast]
   exact ((isIntegral_natCast _).pow d).mul (ib σ i j)
section
variable {z:Params} {j:NSA.ShelfModel.Stage} {K:Sample->StationField} {L:Sample->Type}
 {P:Sample->Nat.Primes} {D N:Sample->ℕ}
 {A B:∀ i,qau (K i) (L i)} {a b:z.branch} {p:HPrime} {d:fixed ℕ}
private lemma zom (hk:NSA.Rep j z.k K) (hL:NSA.Rep j z.L L)
  (ha:NSA.Rep j a A):Tr j (z.OkB a) (λi=>okAt (k:=K i) (A i)):=by
 have hg:=NF.rep_Gal hk
 have hm:=NF.rep_mat hk hL hL
 exact zl hg (λ _ r _ h=>NF.rep_OK (hk.reidx r) (hL.reidx r) (hL.reidx r)
  (rep_ieval (hg.reidx r) (hm.reidx r) (ha.reidx r) h))
private lemma zol (hk:NSA.Rep j z.k K) (hL:NSA.Rep j z.L L)
  (hp:NSA.Rep j p P) (hd:NSA.Rep j d D) (ha:NSA.Rep j a A) :
  NSA.Rep j (z.qRF p d a) (λi=>mulAt (K i) (P i) (D i)•A i):=by
 rw [qRG]
 have hw:NSA.Rep j (z.k.primePow p d) (λi=>mulAt (K i) (P i) (D i)) :=
  zr (zm (zm (zm zk hk) hp) (phnat (α:=ℤ) hd))
 exact zr (zm (zm (zm (zm (zm zk hk) (NF.rep_Gal hk)) hL) hw) ha)
private lemma zok (hk:NSA.Rep j z.k K) (hL:NSA.Rep j z.L L)
  {T:∀ i,Kit (K i).K} (ht:NSA.Rep j z.kit T) (hn:NSA.Rep j z.n N)
  (hp:NSA.Rep j p P) (hd:NSA.Rep j d D) :
  NSA.Rep j (z.zeK p d) (λi=>zeJ (K i) (T i) (L i) (N i) (P i) (D i)):=by
 exact pd (pa (Lift.rep_map log (phnat (rep_hcard hL)))
  (pa (pa (Lift.rep_map log (Lift.rep_map (λk:StationField=>(finrank ℚ k.K:ℝ)) hk))
   (NF.rep_kitCost hk ht)) (pm (pa (phnat hn) (phnat hd))
    (Lift.rep_map log (phnat (Lift.rep_map (λq:Nat.Primes=>q.val) hp)))))) (phnat hn)
private lemma zon (hk:NSA.Rep j z.k K) (hL:NSA.Rep j z.L L)
   (hn:NSA.Rep j z.n N) (hp:NSA.Rep j p P) (hd:NSA.Rep j d D)
   {cost:Sample->ℝ} (hw:NSA.Rep j (z.zeK p d) cost)
   (ha:NSA.Rep j a A) (hb:NSA.Rep j b B) :
   Tr j (z.qcd p d a b) (λi=>zeV (K i) (L i) (N i) (P i) (D i) (cost i) (A i) (B i)):=by
 have hc:=rep_arr (NF.rep_Gal hk) (NF.rep_mat hk hL hL)
 refine za (zw hc ?_) (zw hc ?_)
 · intro f r F hf
   exact za (zom (hk.reidx r) (hL.reidx r) hf) (ze (hb.reidx r)
    (zol (hk.reidx r) (hL.reidx r) (hp.reidx r) (hd.reidx r) hf))
 intro c r C hC
 have hf:=zol (hk.reidx r) (hL.reidx r) (hp.reidx r) (hn.reidx r) (hb.reidx r)
 exact za (zom (hk.reidx r) (hL.reidx r) hC)
   (za (ple (pd (NF.rep_heightAll (hk.reidx r) (hL.reidx r) hC) (phnat (hn.reidx r))) (hw.reidx r))
    (ze (ha.reidx r) (zr (zm (zm (zm (zm (zm zk (hk.reidx r)) ((NF.rep_Gal hk).reidx r))
     (hL.reidx r)) hC) hf))))
end
set_option maxHeartbeats 420000 in
lemma peel_chain (p d) {A} (h:z.OkB A) :
  ∃ f:(Arr (fixed ℕ) z.branch),f 0=A /\ ∀ i,z.qcd p d (f i) (f (i+1)):=by
 suffices H:∀ {j:NSA.ShelfModel.Stage} {K:Sample->StationField} {L:Sample->Type}
   {T:∀ i,Kit (K i).K} {N:Sample->ℕ} {P:Sample->Nat.Primes} {D:Sample->ℕ}
   {X:∀ i,qau (K i) (L i)},
   NSA.Rep j z.k K->NSA.Rep j z.L L->NSA.Rep j z.kit T->NSA.Rep j z.n N →
   NSA.Rep j p P->NSA.Rep j d D->NSA.Rep j A X →
   (∃ f:(Arr (fixed ℕ) z.branch),f 0=A /\ ∀ i,z.qcd p d (f i) (f (i+1))) by
  let C:=adB1 (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 start z.k) z.L) z.kit) z.n) p) d) A
  obtain ⟨j,s,w⟩:=C.ok
  exact H w.1.1.1.1.1.1.2 w.1.1.1.1.1.2 w.1.1.1.1.2 w.1.1.1.2 w.1.1.2 w.1.2 w.2
 intro j K L T N P D X hk hL ht hn hp hd hx
 have hw:=zok hk hL ht hn hp hd
 have hc:=rep_arr (NF.rep_Gal hk) (NF.rep_mat hk hL hL)
 suffices tt:Tr j (∃ f:(Arr (fixed ℕ) z.branch),f 0=A /\ ∀ i,z.qcd p d (f i) (f (i+1)))
   (λi=>∃ f:ℕ->qau (K i) (L i),f 0=X i /\ ∀ l,
    zeV (K i) (L i) (N i) (P i) (D i) (zeJ (K i) (T i) (L i) (N i) (P i) (D i))
     (f l) (f (l+1))) by
  have hf:=(rep_finite hL).mp z.finite.out
  have he:=(tr_nonempty _ _ hL).mp z.nonempty
  have hpos:=(plt (pz j) hn).mp z.n_pos
  have hx':=(zom hk hL hx).mp h
  refine tt.mpr ((hf.and (he.and (hpos.and hx'))).mono λi t => ?_)
  letI:=t.1
  letI:=t.2.1
  exact chain (zeV.step (K i) (T i) (L i) (N i) t.2.2.1 (P i) (D i)) t.2.2.2
 have hh:=rep_std j ℕ
 refine zw (rep_arr hh hc) ?_
 intro f r F hf
 have eq:=rep_ieval (hh.reidx r) (hc.reidx r) hf (pz r.stage)
 refine za (ze eq (hx.reidx r)) (zl (hh.reidx r) ?_)
 intro i t I hi
 have ht:=((hh.reidx r).reidx t)
 have hX:=((hc.reidx r).reidx t)
 exact zon ((hk.reidx r).reidx t) ((hL.reidx r).reidx t) ((hn.reidx r).reidx t)
  ((hp.reidx r).reidx t) ((hd.reidx r).reidx t) ((hw.reidx r).reidx t)
  (rep_ieval ht hX (hf.reidx t) hi)
  (rep_ieval ht hX (hf.reidx t) (pa hi (rep_std t.stage (1:ℕ))))
end Params
lemma Plates.qnu (z:Plates true) [Rooted z] {p d} (hp:z.Has p)
  (hd:z.d.Mod (z.load (d:(fixed ℕ)))) {A} (a:z.OkB A)
  (h:z.htB A<=z.zeK p d):z.CheapB A:=by
 letI:PrismAPI:=prismAPI
 unfold Params.zeK Params.qAu at h
 rw [Params.load,hintCast_hnatCast] at hd
 have dl:=z.dLeG.trans (Rooted.sharper (z:=z))
 have hn:=z.on_n.1
 have cost:z.d.Mod (hlog (hcard z.L)/(z.n:Hy ℝ)):=by
  have t:=(Rooted.lanes (z:=z)).mul_cancel_right (inv_ne_zero hn.ne')
  rw [← div_eq_mul_inv,mul_inv_cancel₀ hn.ne'] at t
  exact (Scale.Tiny.mono (G:=EjS 54) t dl).mod
 have fld:=(z.fits.log_dg.add z.fits.kit).mono z.gaps_d.1.le
 have df:=(z.d.mod_one.add hd).mul (z.log29 hp)
 have mg:z.d.Mod ((hlog z.k.dg+z.k.kitCost z.kit)/z.n):=by
  rw [div_eq_mul_inv]
  exact fld.mul (by simpa only [one_div] using z.n29)
 refine Scale.Mod.of_between ?_ (z.priceB_nonneg A) ((z.priceB_le a).trans h)
 convert cost.add (mg.add df) using 1
 field_simp
 <;> ring
end OAI.NumberTheory.RankCircuits.Square
end
end
