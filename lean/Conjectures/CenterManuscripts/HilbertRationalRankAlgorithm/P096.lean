import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P092
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P093
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P094
/- SPDX-License-Identifier: Apache-2.0
Modified for this proof from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
CGandGameEngineLearner/goldbach-proofs@e1d01966a06688ad52742408695dc1c57c922722
and cadamcat/tate-shafarevich-finiteness-lean4@7f684fc5d47bc2c0db67b59a84d9485c237994bf.
https://www.apache.org/licenses/LICENSE-2.0 -/
noncomputable section
namespace OAI.NumberTheory.RFS
namespace Tape
open Stage Stage.Obj Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter Topology
variable {D:Script} {S:Square D}
namespace Builder
def scale:ScoreScale ℕ :=
 { ScoreScale.seq (Ultrafilter.of atTop) with
  wt:=λn=>(n+1:ℝ)⁻¹
  pos:=λ _=>by positivity }
lemma free:scale.Free:=Ultrafilter.of_le _
lemma reads {x:ℕ->ℝ} {r}
  (h:Tendsto (λn=>x n/(n+1:ℝ)) atTop (𝓝 r)):scale.Reads x r :=
 (h.mono_left free).congr λ _=>by
  simp [scale,ScoreScale.seq,ScoreScale.total,div_eq_inv_mul]
abbrev rolls (S:Square D):ObFam (λ _:ℕ=>S.W.C) :=
 λn=>(S.slot (S.long n)).obj
lemma unit (S:Square D):scale.Reads (λn=>(rolls S n).vol) 1 :=
 reads (tendsto_const_nhds.congr λn=>by
  rw [S.slot_vol,S.long_width,div_self (by positivity)])
lemma register [StagePortalTheory] (A:S.Patch) :
  ∃ t:Tape S,t.patch=A/\t.Register/\t.Low:=by
 obtain ⟨C,_,_,hC,⟨P⟩⟩:=StagePortalTheory.create scale (λ _=>S.W.C)
 obtain ⟨R,⟨l⟩⟩:=P.has (X:=rolls S) (unit S).bound
 have:=hC free
 let op (f:D.R) n:=(S.slot (S.long n)).vert f
 let t:Tape S:=⟨C,R,l.cut,λf=>l.map l (op f),A.vert,A.put,S.low,S.lowAct⟩
 refine ⟨t,rfl,?_,⟨rfl,rfl⟩⟩
 refine {
  total_cut:=l.reads_vol.unique (unit S)
  act_one:=(congrArg (l.map l) (funext λ _=>BAction.vert_one _)).trans l.map_id
  act_add:=λh k=>(congrArg (l.map l)
   (funext λ _=>BAction.vert_add _ h k)).trans (l.map_add l _ _)
  act_mul:=λh k=>(congrArg (l.map l)
   (funext λ _=>BAction.vert_mul _ h k)).trans (l.map_comp l l _ _)
  len_act_range := ?_
  take_bot:=l.cut_bot
  take_top:=l.cut_top
  take_inf:=l.cut_inf
  take_sup:=l.cut_sup
  len_take:=λX _ h=>(l.reads_len X).unique (reads h)
  take_act:=λ _ _=>l.cut_map l _ _ }
 intro f hf hp
 change len (l.map l (op f)).range=_
 rw [← l.cut_range]
 apply (l.reads_len _).unique
 simpa only [one_mul] using ((unit S).mul_const f.rank).congr λn =>
  ((S.full (S.long n)).rank_vert hp hf).symm
end Builder
end OAI.NumberTheory.RFS.Tape
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open OAI.NumberTheory.RankCircuits.NSA
namespace OAI.NumberTheory.EllipticRank.Low
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
local instance rinstab854e65:rankInstanceType (@topSmall) := @topSmall
variable {r:Reel} {h:Hall r} {a b c:r.sig.Wire}
open Obj Cable
namespace Film
def showFrames (Z:h.J->h.B.Zone (core a)) (l:Legal Z)
  (lo:∀ j,h.d.get a j<=Z j) (hi:∀ j,Z j<=h.n.get a j) :
  Film h a :=
 ⟨λj=>⟨Z j,lo j,hi j⟩,by exact λI=>plot_fun λJ r_1 x a_1=>Plot.app (Plot.app (Plot.app (Plot.app (Sub.legal_mk J) (Plot.app (Plot.app (Hall.legal_room h J) (legal_auto a J)) a_1)) (Plot.app (l J) a_1)) (plot_proof λi=>lo (x i))) (plot_proof λi=>hi (x i))⟩
variable {I:NSA.Obj.{0}} [r.L.Small I] {A:I -> r.sig.Wire}
open Classical in
set_option synthInstance.maxSize 2048 in
def pi (U:∀ i,Film h (A i)):Film h (Knobs.pi A) :=
 if k:Legal A/\Legal U then
  showFrames (λj=>Zone.pi (λi=>(U i).frame j))
   (by rcases k with ⟨_,_⟩;exact λI_1=>plot_fun λJ r_1 x a=>Plot.app (Plot.app (Plot.app (Plot.app (Zone.legal_pi J) (legal_auto I J)) (plot_proof λi=>reelSmall)) (plot_fun λJ_1 r_2 x a=>Plot.app (legal_w J_1) (Plot.app (‹Legal A› J_1) a))) (plot_fun λJ_1 r_2 x_1 a_1=>Plot.app (Plot.app (Plot.app (legal_frame J_1) (Plot.app (‹Legal A› J_1) a_1)) (Plot.app (‹Legal U› J_1) a_1)) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r_2 J_1) (plot_id J_1)))))
   (by
    rcases k with ⟨hA,hU⟩
    intro j;rw [h.d.pi j hA]
    exact Zone.pi_mono (hW:=by exact λI_1=>plot_fun λJ r_1 x a=>Plot.app (legal_core J) (Plot.app (hA J) a)) (hV:=by exact λI_1=>plot_fun λJ r_1 x a=>Plot.app (Plot.app (Plot.app (legal_frame J) (Plot.app (hA J) a)) (Plot.app (hU J) a)) (legal_auto j J)) λi=>(U i).lo j)
   (by
    rcases k with ⟨hA,hU⟩
    intro j;rw [h.n.pi j hA]
    exact Zone.pi_mono (hW:=by exact λI_1=>plot_fun λJ r_1 x a=>Plot.app (legal_w J) (Plot.app (hA J) a)) (hV:=by exact λI_1=>plot_fun λJ r_1 x a=>Plot.app (Plot.app (h.n.legal_get J) (Plot.app (hA J) a)) (legal_auto j J)) λi=>(U i).hi j)
 else ⊥
lemma legal_pi:Legal (@pi r h):=by
 refine legal_fun λ _ bX0 bH0=>plot_fun λ _ bR1 bX1 bH1=>plot_fun λ _ bR2 bX2 bH2=>plot_fun λP bR3 U hU => ?_;let I:=λj=>bX0 (bR1 (bR2 (bR3 j)));have hI:Plot I:=(((bH0.reindex bR1).reindex bR2).reindex bR3);let hsm:=λj=>bX1 (bR2 (bR3 j));have _hsm:Plot hsm:=((bH1.reindex bR2).reindex bR3);let A:=λj=>bX2 (bR3 j);have hA:Plot A:=(bH2.reindex bR3)
 have ga:∀ j,Legal (bX2 (bR3 j)):=λj=>hA.legal j
 have gu:∀ j,Legal (U j):=λj=>hU.legal j
 simp only [pi,ga,gu,and_self, ↓reduceDIte]
 refine plot_fun λ _ t _ j => ?_
 refine (((Zone.legal_pi.map (hI.reindex t)).app
   (plot_proof λj => @reelSmall r _ (hsm (t j)))).app ?_).app ?_
 · exact plot_fun λ _ u _ i=>legal_w.map (((hA.reindex t).reindex u).app i)
 · exact plot_fun λ _ u _ i=>((legal_frame.map (((hA.reindex t).reindex u).app i)).app
    (((hU.reindex t).reindex u).app i)).app (j.reindex u)
variable {U:∀ i,Film h (A i)}
lemma frame_pi (hA:Legal A) (hU:Legal U) (j) :
  (pi U).frame j=Zone.pi (λi=>(U i).frame j):=by
 rw [pi,dite_eq_left ⟨hA,hU⟩]
 rfl
lemma pi_bot (hA:Legal A) :
  pi (λi=>(⊥ : Film h (A i))) = ⊥ := by
 apply byFrame
 intro j
 rw [frame_pi hA (by exact λI_1=>plot_fun λJ r_1 x a=>Plot.app (legal_bot J) (Plot.app (hA J) a)),frame_bot]
 exact (h.d.pi j hA).symm
lemma still_pi_mem (hA:Legal A) (hU:Legal U) (j) (x:(h.room (Knobs.pi A) j).El ⊤) :
    (((pi U).still j).contains x) ↔ ∀ i,(((U i).still j).contains (h.step (Knobs.eval A i) j x)):=by
  induction x using El.ind with | view p hp =>
  simp only [Hall.step_view,Sub.view_mem,up_eval hA]
  change (((pi U).frame j).contains p) ↔
    ∀ i,(((U i).frame j).contains (h.B.act (Knobs.eval (λk=>core (A k)) i) p))
  rw [frame_pi hA hU]
  exact Zone.mem_pi (by exact λI_1=>plot_fun λJ r_1 x a=>Plot.app (legal_core J) (Plot.app (hA J) a)) (by exact λI_1=>plot_fun λJ r_1 x a=>Plot.app (Plot.app (Plot.app (legal_frame J) (Plot.app (hA J) a)) (Plot.app (hU J) a)) (legal_auto j J))
private lemma meetLeg (hA:Legal A) (hU:Legal U) :
  Legal (λi=>(h.shift (Knobs.eval A i)).preimage (U i).montage):=by
 refine legal_fun λP _ t => ?_
 have i:=hA.map t
 have e:=(((Knobs.Coherent.legal_eval.map (legal_auto I P)).app
  (plot_proof λ _=>arLow)).app (hA P)).app t
 have s:=((h.legal_shift.map (legal_auto (Knobs.pi A) P)).app i).app e
 exact (((Hom.legal_preimage.map (legal_auto (h.box (Knobs.pi A)) P)).app
  (h.legal_box.map i)).app s).app ((legal_montage.map i).app (hU.map t))
lemma montage_pi (hA:Legal A) (hU:Legal U) :
  (pi U).montage =
   (HX.Obj.Sub.meet (λi=>(h.shift (Knobs.eval A i)).preimage (U i).montage)):=by
 apply Sub.ext;intro x
 rw [Sub.mem_meet (meetLeg hA hU)]
 simp only [mem_montage,still_pi_mem hA hU,Hom.mem_preimage,Hall.eval_shift]
 exact forall_comm
end Film
namespace Hall
variable (h:Hall r) {s:Obs r.G} {I:NSA.Obj.{0}}
 [r.L.Small I] [s.q.Small I] {A:I -> r.sig.Wire}
lemma mem_pi {U:∀ i,Film h (A i)} (hA:Legal A) (hU:Legal U)
  (x:(h.box (Knobs.pi A)).El s) :
  (((Film.pi U).montage).contains x) ↔ ∀ i,(((U i).montage).contains (h.shift (Knobs.eval A i) x)):=by
 rw [Film.montage_pi hA hU,Sub.mem_meet (Film.meetLeg hA hU)]
 simp only [Hom.mem_preimage]
lemma joint (hA:Legal A) (x y:(h.box (Knobs.pi A)).El s)
  (e:∀ i,h.shift (Knobs.eval A i) x=h.shift (Knobs.eval A i) y) :
  x=y:=by
 have:(((Film.pi (λi=>(⊥ : Film h (A i)))).montage).contains (x - y)) :=
  (h.mem_pi hA (by exact λI_1=>plot_fun λJ r_1 x a=>Plot.app (Film.legal_bot J) (Plot.app (hA J) a)) _).mpr λi=>by simp [e]
 simpa [Film.pi_bot hA,sub_eq_zero] using this
def tuple (x:∀ i,(h.box (A i)).El s):(h.box (Knobs.pi A)).El s :=
 El.sum λi=>h.shift (Knobs.single A i) (x i)
lemma legal_tuple :
  Legal (λI [r.L.Small I] [s.q.Small I] =>
   @tuple r h s I inferInstance):=by
 refine legal_fun λ _ _ i=>plot_fun λ _ t e _=>plot_fun λ _ u z _ =>
  plot_fun λ _ v _ a=>plot_fun λ _ w _ x => ?_
 have I:=(((i.reindex t).reindex u).reindex v).reindex w
 have A:=a.reindex w
 let hsm:=λj=>e (u (v (w j)))
 have B:=(((Knobs.Coherent.legal_pi (K:=r.knobs)).map I).app (plot_proof λj => @arLow r _ (hsm j))).app A
 refine (((El.legal_sum.map (h.legal_box.map B)).app I).app (plot_proof λj=>z (v (w j)))).app ?_
 refine plot_fun λ _ k _ j => ?_
 have aj:=(A.reindex k).app j
 have F:=(((Knobs.Coherent.legal_single.map (I.reindex k)).app
  (plot_proof λj => @arLow r _ (hsm (k j)))).app (A.reindex k)).app j
 have g:=((h.legal_shift.map aj).app (B.reindex k)).app F
 exact (((Hom.legal_apply.map (h.legal_box.map aj)).app (h.legal_box.map (B.reindex k))).app
  g).app ((x.reindex k).app j)
lemma tuple_get (hA:Legal A) {x:∀ i,(h.box (A i)).El s} (hx:Legal x) (i:I) :
   h.shift (Knobs.eval A i) (h.tuple x)=x i:=by
 rw [tuple,Hom.apply_sum (hx:=by exact λI_1=>plot_fun λJ r_1 x_1 a=>Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_apply J) (Plot.app (legal_box h J) (Plot.app (hA J) a))) (legal_auto (box h (Knobs.pi A)) J)) (Plot.app (Plot.app (Plot.app (legal_shift h J) (Plot.app (hA J) a)) (legal_auto (Knobs.pi A) J)) (Plot.app (Plot.app (Plot.app (Plot.app (Knobs.Coherent.legal_single J) (legal_auto I J)) (plot_proof λi=>arLow)) (hA J)) a))) (Plot.app (hx J) a)) (h.shift (Knobs.eval A i)),El.sum_eq_single i]
 · rw [← Hom.comp_apply, <- shift_comp,Knobs.Coherent.eval_single_self hA]
   simp
 · intro j ne
   rw [← Hom.comp_apply, <- shift_comp,
    Knobs.Coherent.eval_single_of_ne (Ne.symm ne) hA]
   simp
end Hall
end Low
end EllipticRank
end NumberTheory
end OAI
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open OAI.NumberTheory.RankCircuits.NSA
namespace OAI.NumberTheory.RankCircuits.HX
open NSA
variable {G:Scale} {kx:Sig G} {C:HX G kx} {s:Obs G} {I J K:NSA.Obj.{0}}
namespace Little
variable {D:Scale} (h:D<=G) (X:C.Obj)
lemma Wire.bigger [e:Fact (D<=G)] (A:Wire D):G.Small A.ix :=
 A.small.mono e.out
abbrev on (A:Wire D):C.Obj :=
 haveI:=A.small.mono h;X.pow A.ix
def run {A B:Wire D} (f:Arr A B):(HX.Hom (on h X A) (on h X B)) :=
 haveI:=A.small.mono h;haveI:=B.small.mono h
 Hom.actZ h X f
lemma legal_on:Legal (@on G kx C D):=by unfold on;exact λI=>plot_fun λJ r x a=>plot_fun λJ_1 r x_1 a=>plot_fun λJ_2 r_1 x_2 a_1=>Plot.app (Plot.app (Plot.app (Obj.legal_pow J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) (Plot.app (Wire.legal_ix J_2) a_1)) (plot_proof λi=>(λ{G D:Scale} (h:D<=G) (A:Wire D)=>Scale.Small.mono A.small h) (x (ieval r (ieval r_1 i))) (x_2 i))
lemma legal_run:Legal (@run G kx C D):=by unfold run;exact λI=>plot_fun λJ r x a=>plot_fun λJ_1 r x_1 a=>plot_fun λJ_2 r_1 x_2 a_1=>plot_fun λJ_3 r_2 x_3 a_2=>plot_fun λJ_4 r_3 x_4 a_3=>Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_actZ J_4) (Plot.app (Wire.legal_ix J_4) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))) (Plot.app (Wire.legal_ix J_4) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))) (plot_proof λi=>x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 i)))))) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))) (plot_proof λi=>(λ{G D:Scale} (h:D<=G) (A:Wire D)=>Scale.Small.mono A.small h) (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 i))))) (x_3 (ieval r_3 i)))) (plot_proof λi=>(λ{G D:Scale} (h:D<=G) (A:Wire D)=>Scale.Small.mono A.small h) (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 i))))) (x_2 (ieval r_2 (ieval r_3 i))))) (plot_proof λi=>(x_3 (ieval r_3 i)).small)) (plot_proof λi=>(x_2 (ieval r_2 (ieval r_3 i))).small)) a_3
variable {A B F:Wire D}
local instance rinstb5af66be:rankInstanceType (@Wire.bigger) := @Wire.bigger
@[simp] theorem run_zero:run h X (0:Arr A B)=0:=by simp [run]
@[simp] theorem run_id:run h X (id A)=Hom.id _:=by simp [run,id]
@[simp] theorem run_comp (g:Arr B F) (f:Arr A B) :
  run h X (g.comp f)=(run h X g).comp (run h X f):=by
 have:Fact (D<=G):=⟨h⟩
 exact Hom.actZ_comp ..
@[simp] theorem run_add (f g:Arr A B) :
 run h X (f+g)=run h X f+run h X g:=by simp [run]
@[simp] theorem run_neg (f:Arr A B) :
 run h X (-f) = -(run h X f):=by simp [run]
@[simp] theorem run_sub (f g:Arr A B) :
 run h X (f-g)=run h X f - run h X g:=by simp [run]
def onProd (A B:Wire D) :
  (HX.Obj.Iso (on h X (prod A B)) (((HX.Obj.prod (on h X A) (on h X B))))) :=
 haveI:Fact (D<=G):=⟨h⟩
 X.powSum A.ix B.ix
@[simp] theorem run_fst (x:(on h X (prod A B)).El s) :
  run h X (fst A B) x=((onProd h X A B) x).fst:=by
 have:Fact (D<=G):=⟨h⟩
 have eqn:run h X (fst A B)=(Hom.fst _ _).comp (onProd h X A B).hom:=by
  apply Hom.ext;intro y;apply Obj.El.pi_ext;intro i
  rw [Hom.comp_apply,Hom.fst_apply]
  exact (Hom.eval_actZ_pick h X Harp.UnionObj.left (legal_fun λT _ hi=>Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (legal_auto Transfer.Prog.empty T) (legal_auto _ T)) (legal_auto _ T)) hi)) y i).trans (Obj.powSum_left y i).symm
 simp only [eqn,Hom.comp_apply,Hom.fst_apply]
@[simp] theorem run_snd (x:(on h X (prod A B)).El s) :
  run h X (snd A B) x=((onProd h X A B) x).snd:=by
 have:Fact (D<=G):=⟨h⟩
 have eqn:run h X (snd A B)=(Hom.snd _ _).comp (onProd h X A B).hom:=by
  apply Hom.ext;intro y;apply Obj.El.pi_ext;intro i
  rw [Hom.comp_apply,Hom.snd_apply]
  exact (Hom.eval_actZ_pick h X Harp.UnionObj.right (legal_fun λT _ hi=>Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (legal_auto Transfer.Prog.empty T) (legal_auto _ T)) (legal_auto _ T)) hi)) y i).trans (Obj.powSum_right y i).symm
 simp only [eqn,Hom.comp_apply,Hom.snd_apply]
variable [D.Small I] [G.Small I] (W:I->Wire D)
def readOut (hw:Legal W) (z:(pi W).ix):(HX.Hom (((HX.Obj.pi (λi=>on h X (W i))))) X) :=
 haveI:Fact (D<=G):=⟨h⟩
 let r:=splitSlot W hw z
 (Hom.eval (λ _=>X) r.2).comp (Hom.eval _ r.1)
private lemma legal_readOutAt (hw:Legal W):Legal (readOut h X W hw):=by
 have:Fact (D<=G):=⟨h⟩
 refine legal_fun λT z hz => ?_
 have hs:=(((((legal_splitSlot T).app (legal_auto I T)).app (hw T)).app
  (plot_proof λ _ => ‹D.Small I›)).app (plot_proof λ _=>hw)).app hz
 have hi:=plot_sigma_fst hs
 have k:=hw.map hi
 have a:=((legal_on.map (plot_proof (λ _:T=>h))).app (legal_auto X T)).app k
 have y:Legal (λt=>on h X (W t)):=legal_fun λP _ e =>
  (((legal_on P).app (plot_proof λ _=>h)).app (legal_auto X P)).app (hw.map e)
 exact (((((Hom.legal_comp T).app (legal_auto (Obj.pi λt=>on h X (W t)) T)).app a).app
  (legal_auto X T)).app
  (((((Hom.legal_eval T).app (Wire.legal_ix.map k)).app
   (plot_proof λt=>(W (splitSlot W hw (z t)).1).small.mono h)).app
   (plot_fun λP _ _ _=>legal_auto X P)).app (plot_sigma_snd hs))).app
  (((((Hom.legal_eval T).app (legal_auto I T)).app (plot_proof λ _ => ‹G.Small I›)).app
   (y T)).app hi)
private lemma legal_onAt (hw:Legal W):Legal (λt=>on h X (W t)) :=
 legal_fun λP _ e=>(((legal_on P).app (plot_proof λ _=>h)).app (legal_auto X P)).app (hw.map e)
private lemma legal_runAt (hw:Legal W):Legal (λt=>run h X (eval W t)) :=
 legal_fun λP _ e =>
  (((((legal_run P).app (plot_proof λ _=>h)).app (legal_auto X P)).app (legal_auto (pi W) P)).app
   (hw.map e) |>.app (((((legal_eval P).app (legal_auto I P)).app
    (plot_proof λ _ => ‹D.Small I›)).app (hw P)).app e))
lemma readOut_slot [Fact (D<=G)] (hw:Legal W) (i:I) (j) (y:((HX.Obj.pi (λi=>on h X (W i)))).El s) :
  readOut h X W hw (slot W hw i j) y=(y.eval i).eval j:=by
 simpa only [readOut,Hom.comp_apply,Hom.eval_apply] using
  congrArg (λu:Σ i,(W i).ix=>(y.eval u.1).eval u.2) (splitSlot_slot W hw i j)
def onPi (hw:Legal W) :
    (HX.Obj.Iso (on h X (pi W)) (((HX.Obj.pi (λi=>on h X (W i)))))) where
  hom:=Hom.pi (λi=>run h X (eval W i))
  bijective:=by
    have:Fact (D<=G):=⟨h⟩
    apply Hom.bijective_of_inverse (Hom.pi (readOut h X W hw))
    · intro x;apply Obj.El.pi_ext;intro z
      obtain ⟨i,j,rfl⟩:=slot_cases W hw z
      rw [Hom.eval_pi (legalK _) (legal_readOutAt h X W hw),readOut_slot,Hom.eval_pi (legal_onAt h X W hw) (legal_runAt h X W hw)]
      simp [run,eval_eq_pick hw]
    · intro y;apply Obj.El.pi_ext;intro i;apply Obj.El.pi_ext;intro j
      rw [Hom.eval_pi (legal_onAt h X W hw) (legal_runAt h X W hw)]
      simp (disch:=(first | assumption | exact legalK _ | exact legal_readOutAt h X W hw)) [run,eval_eq_pick hw,readOut_slot]
set_option synthInstance.maxSize 2048 in
lemma legal_onPi:Legal (λI => @onPi G kx C I D):=by
 refine legal_fun λP I hI=>plot_fun λQ r q hq=>plot_fun λR s Y hY =>
  plot_fun λS t m hm=>plot_fun λU u n hn=>plot_fun λV v W hW =>
  plot_fun λT w b hb => ?_
 have i:=(((((hI.reindex r).reindex s).reindex t).reindex u).reindex v).reindex w
 have g:=((((hq.reindex s).reindex t).reindex u).reindex v).reindex w
 have x:=(((hY.reindex t).reindex u).reindex v).reindex w
 have d:=((hm.reindex u).reindex v).reindex w
 have j:=(hn.reindex v).reindex w
 have k:=hW.reindex w
 have p:=(((legal_pi T).app i).app d).app k
 have l:=((legal_on T).app g).app x
 have a:=l.app p
 exact (((((Hom.legal_pi T).app i).app j).app a).app
  (plot_fun λP e _ h=>(l.reindex e).app ((k.reindex e).app h))).app
  (plot_fun λP e _ h=>((((((legal_run T).app g).app x).reindex e).app
   (p.reindex e)).app ((k.reindex e).app h)).app
    (((((legal_eval T).app i).app d).app k).reindex e |>.app h))
lemma run_eval (hw:Legal W) (x:(on h X (pi W)).El s) (i:I) :
    run h X (eval W i) x=(onPi h X W hw x).eval i:=by
  simp (disch:=(first | assumption | exact legal_onAt h X W hw | exact legal_runAt h X W hw)) [onPi]
end Little
end OAI.NumberTheory.RankCircuits.HX
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA
open Pin21
namespace OAI.NumberTheory.RankCircuits.HX
open NSA
variable {G:Scale} {kx:Sig G} {C:HX G kx} {s:Obs G} {I J K:NSA.Obj.{0}}
namespace Obj.Sector
variable {V W:C.Obj}
def envelope (x:V.Sector):=x.lo.prod x.hi
def openAt (U:((HX.Obj.prod V V)).Sub):V.Sector :=
 ⟨(Hom.fst _ _).image U,(Hom.fst _ _).image U⊔(Hom.snd _ _).image U,le_sup_left⟩
lemma legal_envelope:Legal (@envelope G kx C):=by unfold envelope;exact λI=>plot_fun λJ r x a=>plot_fun λJ_1 r x_1 a=>Plot.app (Plot.app (Plot.app (Plot.app (Sub.legal_prod J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) (Plot.app (Plot.app (legal_lo J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›)) (Plot.app (Plot.app (legal_hi J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›)
lemma legal_openAt:Legal (@openAt G kx C):=by unfold openAt;exact λI=>plot_fun λJ r x a=>plot_fun λJ_1 r x_1 a=>Plot.app (Plot.app (Plot.app (Plot.app (legal_mk J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_image J_1) (Plot.app (Plot.app (legal_prod J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) (Plot.app (Plot.app (Hom.legal_fst J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))) ‹Plot x_1›)) (Plot.app (Plot.app (Plot.app (Sub.legal_sup J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_image J_1) (Plot.app (Plot.app (legal_prod J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) (Plot.app (Plot.app (Hom.legal_fst J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))) ‹Plot x_1›)) (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_image J_1) (Plot.app (Plot.app (legal_prod J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) (Plot.app (Plot.app (Hom.legal_snd J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))) ‹Plot x_1›))) (plot_proof λi=>(λ{G} {kx} {C} {V} U=>le_sup_left) (x_1 i))
lemma openAt_mono:Monotone (openAt (V:=V)) :=
 λ _ _ h=>⟨Hom.image_mono _ h,sup_le_sup (Hom.image_mono _ h) (Hom.image_mono _ h)⟩
lemma sub_envelope (U:((HX.Obj.prod V V)).Sub):U<=(openAt U).envelope:=by
 intro s z hz
 simp only [envelope,openAt,Sub.mem_prod]
 exact ⟨Hom.mem_image.mpr ⟨z,hz,by simp⟩,Sub.mem_sup.mpr
   ⟨0,Sub.zero_mem _,_,Hom.mem_image.mpr ⟨z,hz,by simp⟩,zero_add _⟩⟩
@[simp] theorem open_envelope (x:V.Sector):openAt x.envelope=x:=by
 have a:(Hom.fst _ _).image x.envelope=x.lo:=by
  apply Obj.Sub.ext;intro v;simp [envelope,Hom.mem_image,El.exists_pair]
 have b:(Hom.snd _ _).image x.envelope=x.hi:=by
  apply Obj.Sub.ext;intro v;simp [envelope,Hom.mem_image,El.exists_pair]
 unfold openAt
 exact Sector.ext a (show _⊔_=_ by rw [a,b,sup_eq_right.mpr x.le])
lemma envelope_le_iff {x y:V.Sector} :
   x.envelope<=y.envelope↔x<=y:=by
 constructor
 · intro h;simpa using openAt_mono h
 · rintro ⟨a,b⟩ s z hz
   simp only [envelope,Sub.mem_prod] at *
   exact ⟨a hz.1,b hz.2⟩
lemma le_envelope {U:((HX.Obj.prod V V)).Sub} {x:V.Sector} :
   U<=x.envelope↔openAt U<=x :=
 ⟨λh=>by simpa using openAt_mono h,
   λh=>(sub_envelope U).trans (envelope_le_iff.mpr h)⟩
lemma envelope_inf (x y:V.Sector) :
  (x⊓y).envelope=x.envelope⊓y.envelope:=by
 apply eq_of_forall_le_iff;simp [le_envelope]
lemma envelope_sup (x y:V.Sector) :
   (x⊔y).envelope=x.envelope⊔y.envelope:=by
 refine le_antisymm ?_ (sup_le (envelope_le_iff.mpr le_sup_left) (envelope_le_iff.mpr le_sup_right))
 intro s z hz
 rw [envelope,Sub.mem_prod,lo_sup,hi_sup,Sub.mem_sup,Sub.mem_sup] at hz
 obtain ⟨⟨a,ha,b,hb,e⟩,⟨c,hc,d,hd,f⟩⟩:=hz
 exact Sub.mem_sup.mpr ⟨a.pair c,by simp [envelope,ha,hc],b.pair d,by simp [envelope,hb,hd],
   by apply El.ext <;> simp [e,f]⟩
lemma envelope_preimage (y:W.Sector) (f:(HX.Hom V W)) :
  (y.preimage f).envelope=(f.prod f).preimage y.envelope:=by
 apply Obj.Sub.ext;intro z;simp [envelope]
lemma envelope_image (x:V.Sector) (f:(HX.Hom V W)) :
   (x.image f).envelope=(f.prod f).image x.envelope:=by
 apply Obj.Sub.ext;intro z
 simp only [envelope,Sub.mem_prod,lo_image,hi_image,Hom.mem_image,Hom.prod_apply]
 constructor
 · rintro ⟨⟨a,ha,e⟩,⟨b,hb,d⟩⟩
   exact ⟨a.pair b,by simp [ha,hb],by simp [e,d]⟩
 · rintro ⟨y,⟨a,b⟩,rfl⟩
   exact ⟨⟨_,a,by simp⟩,⟨_,b,by simp⟩⟩
lemma envelope_pow [G.Small I] (x:V.Sector) :
  (V.prodPow V I).hom.image (x.envelope.pow I)=(x.pow I).envelope:=by
 apply Obj.Sub.ext;intro z
 rw [Iso.mem_image,Sub.mem_pi (hA:=legalK _) (hU:=legalK _)]
 unfold envelope
 rw [Sub.mem_prod,lo_pow,hi_pow,Sub.mem_pi (hA:=legalK _) (hU:=legalK _),Sub.mem_pi (hA:=legalK _) (hU:=legalK _)]
 simp [forall_and]
end Sector
end Obj
end HX
end RankCircuits
end NumberTheory
end OAI
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open OAI.NumberTheory.RankCircuits.Growth
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
variable {I:NSA.Obj.{0}}
def bucket (x:(fixed ℝ)):(fixed ℤ) :=
 (by refine (im (ad (ad start (QN 503500000)) x) _).pick ?_;exact (λρ=>min (Nat.cast ρ.1.2*Nat.cast ρ.1.2) (max (-(Nat.cast ρ.1.2*Nat.cast ρ.1.2)) ⌊Int.cast (Nat.cast ρ.1.2)*ρ.2⌋)))
def quant (v:Temp I):IV I :=
 (by refine (im (ad (ad (ad start I) (QN 503500000)) v) _).pick ?_;exact (λρ i=>min (Nat.cast ρ.1.2*Nat.cast ρ.1.2) (max (-(Nat.cast ρ.1.2*Nat.cast ρ.1.2)) ⌊Int.cast (Nat.cast ρ.1.2)*ρ.2 i⌋)))
def point (v:IV I):Temp I :=
 (by refine (im (ad (ad (ad start I) v) (Q 503500000)) _).pick ?_;exact (λρ i=>Int.cast (ρ.1.2 i)/ρ.2))
def changeBy (v w:IV I):IV I :=
 (by refine (im (ad (ad (ad start I) v) w) _).pick ?_;exact (λρ i=>ρ.1.2 i - ρ.2 i))
@[simp] theorem quant_apply (v:Temp I) (i):quant v i=bucket (v i):=by (refine (ask (ad (ad (ad (ad start I) (QN 503500000)) v) i) _).use ?_;rintro ⟨⟨⟨⟨_,I⟩,cap1⟩,v⟩,i⟩);rfl
@[simp] theorem point_apply (v:IV I) (i):point v i=v i/δ:=by (refine (ask (ad (ad (ad (ad start I) v) (Q 503500000)) i) _).use ?_;rintro ⟨⟨⟨⟨_,I⟩,v⟩,cap2⟩,i⟩);rfl
@[simp] theorem change_apply (v w:IV I) (i):changeBy v w i=v i - w i:=by (refine (ask (ad (ad (ad (ad start I) v) w) i) _).use ?_;rintro ⟨⟨⟨⟨_,I⟩,v⟩,w⟩,i⟩);rfl
lemma bucket_formula (x) :
  bucket x=min (δz*δz) (max (-(δz*δz)) (hfloor (δ*x))):=by
 rw [show δ=(δz:(fixed ℝ)) by rw [δz,hintCast_hnatCast,QN_cast]]
 (refine (ask (ad (ad start (QN 503500000)) x) _).use ?_;rintro ⟨⟨_,cap0⟩,x⟩);rfl
lemma bucket_bound (x) : |bucket x| <= δz*δz:=by rw [bucket_formula];(grind)
lemma bucket_close {x} (m:accuracy.Mod x) :
  (AlmostEq accuracy.v x (bucket x/δ)):=by
 have b : |x| <= δ:=sgTiny m (gapQ (by decide:503000000<503500000)) (Q_pos _)
 refine Much.of_abs_bound (gapQ (by decide:503000000<503500000)).invTiny ?_
 change |x - (bucket x:fixed ℝ)/δ| <= δ⁻¹
 rw [bucket_formula]
 have t:δ=(δz:fixed ℝ):=by rw [δz,hintCast_hnatCast,QN_cast]
 have p:0<δ:=Q_pos _
 rw [t] at b p ⊢
 generalize δz=d at b p ⊢
 (revert b p;refine (ask (ad (ad start x) d) _).use ?_;rintro ⟨⟨_,x⟩,d⟩ b p)
 have u : -(d*d) <= ⌊(d:ℝ)*x⌋ := Int.le_floor.mpr (by push_cast;nlinarith [(abs_le.mp b).1])
 have v : ⌊(d:ℝ)*x⌋ <= d*d:=by
  have l:(⌊(d:ℝ)*x⌋:ℝ)<=(d:ℝ)*d :=
   (Int.floor_le _).trans (mul_le_mul_of_nonneg_left (abs_le.mp b).2 p.le)
  exact_mod_cast l
 rw [max_eq_right u,min_eq_right v]
 change |x - (⌊(d:ℝ)*x⌋:ℝ)/d| <= (d:ℝ)⁻¹
 rw [abs_le,← one_div]
 constructor <;> field_simp <;>
  linarith [Int.floor_le ((d:ℝ)*x),Int.lt_floor_add_one ((d:ℝ)*x),
   Int.floor_le (x*(d:ℝ)),Int.lt_floor_add_one (x*(d:ℝ))]
@[simp] theorem bucket_zero:bucket 0=0:=by
 (refine (ask (ad start (QN 503500000)) _).use ?_;rintro ⟨_,d⟩)
 simp [max_eq_right (show -(↑d * ↑d:ℤ)<=0 from neg_nonpos.mpr (by positivity)),
   min_eq_right (show (0:ℤ) <= ↑d * ↑d by positivity)]
@[simp] theorem bucket_one:bucket 1=δz:=by
 (refine (ask (ad start (QN 503500000)) _).use ?_;rintro ⟨_,d⟩)
 simp only [mul_one,Int.floor_intCast];have h:(↑d:ℤ) <= ↑d*↑d:=by exact_mod_cast (Nat.le_mul_self d)
 rw [max_eq_right (by nlinarith [sq_nonneg (d:ℤ)]),min_eq_right h]
@[simp] theorem bucket_neg:bucket (-1) = -δz:=by
 (refine (ask (ad start (QN 503500000)) _).use ?_;rintro ⟨_,d⟩)
 simp only [mul_neg,mul_one,Int.floor_neg,Int.ceil_intCast];have h:(↑d:ℤ) <= ↑d*↑d:=by exact_mod_cast (Nat.le_mul_self d)
 rw [max_eq_right (by linarith),min_eq_right (by nlinarith [sq_nonneg (d:ℤ)])]
lemma bucketRoom:δz*δz+δz*δz<=(cap:fixed ℤ):=by
 apply (hintCast_le (α:=ℝ)).mp
 rw [hintCast_add,hintCast_mul,δz,hintCast_hnatCast,hintCast_hnatCast,QN_cast,cap,QN_cast]
 have q:=(QS_cmp 503500000).2
 exact ((gapQ (by decide:503500000<503600000)).lt_of_mod
   (Grow.add (q.mulOne q) (q.mulOne q)) (Q_pos _).le).le
lemma capNonneg:0<=(cap:fixed ℤ):=by
 simpa using (hnatCast_le (α:=ℤ)).mpr (QN_pos 503600000).le
lemma point_near {v:Temp I} (m:∀ i,accuracy.Mod (v i)) (i) :
  (AlmostEq accuracy.v (v i) (point (quant v) i)):=by
 rw [point_apply,quant_apply];exact bucket_close (m i)
variable (e:Seats I)
lemma stamp_valid (v:Temp I):Valid (stamp e (quant v)):=by
 intro b
 rcases bank_cases e b with ⟨_,i,rfl⟩|k
 · simp only [stamp_hit,isnd_ipair,quant_apply];linarith only [bucket_bound (v i),abs_nonneg (bucket (v i)),bucketRoom]
 · rw [stamp_miss e _ _ k,abs_zero];exact capNonneg
lemma stamp_change_valid (v w:Temp I) :
   Valid (stamp e (changeBy (quant v) (quant w))):=by
 intro b
 rcases bank_cases e b with ⟨_,i,rfl⟩|k
 · simp only [stamp_hit,isnd_ipair,change_apply,quant_apply]
   exact (abs_sub ..).trans ((add_le_add (bucket_bound _) (bucket_bound _)).trans bucketRoom)
 · rw [stamp_miss e _ _ k,abs_zero];exact capNonneg
lemma stamp_change (v w:IV I) (b) :
  stamp e v b=stamp e w b+stamp e (changeBy v w) b:=by
 rcases bank_cases e b with ⟨_,i,rfl⟩|k
 · simp
 · simp [stamp_miss e _ _ k]
lemma tempZero_apply (i:I):tempZero I i=0:=by (refine (ask (ad (ad start I) i) _).use ?_;rintro ⟨⟨_,I⟩,i⟩);rfl
lemma stamp_zero (b):stamp e (quant (tempZero I)) b=0:=by
 rcases bank_cases e b with ⟨_,i,rfl⟩|k
 · simp [tempZero_apply]
 · rw [stamp_miss e _ _ k]
lemma stamp_moves (p:HPerm I) (v:Temp I) (b) :
  stamp e (quant (spin p v)) (bankSpin e p b)=stamp e (quant v) b:=by
 apply stamp_spin
 intro i;rw [quant_apply,quant_apply,
  show spin p v (p i)=v i by (refine (ask (ad (ad (ad (ad start I) v) p) i) _).use ?_;rintro ⟨⟨⟨⟨_,I⟩,v⟩,p⟩,i⟩);simp]
end OAI.NumberTheory.RankCircuits.XTR.Player
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA
open Pin21
open OAI.NumberTheory.RankCircuits.Growth
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
open scoped Classical
def weigh (x:(fixed ℝ)):(fixed ℝ):=min |x| (clip*K)^2
def sign (s:Bit):(fixed ℝ):=if s=plus then 1 else -1
def effect (c:Cell) (s:Bit) (x:(fixed ℝ)):(fixed ℝ) :=
 if c=variance then sign s*weigh x+2*(clip*K)*x
 else |(val c:(fixed ℝ))| * x
lemma pageVal:Legal val:=by
 refine legal_fun λQ _ hc => ?_
 let A:=(_:Unit)×ℕ
 exact Transfer.Prog.plot_read ((ρ:A)×(Fin (ρ.2+ρ.2+1+1))) (λ _=>ℤ)
  (λρ=>Nat.cast ρ.2.val - Nat.cast ρ.1.2)
  (Transfer.Prog.plot_push A (λρ=>Fin (ρ.2+ρ.2+1+1)) (legal_auto _ Q) hc)
lemma legal_effect:Legal effect:=by
 refine legal_fun λ _ _ hc=>plot_fun λ _ a _ hs=>plot_fun λQ b _ hx => ?_
 have c:=(hc.reindex a).reindex b
 have s:=hs.reindex b
 have w:=Lift.plot_map (λu:ℝ=>u^2)
  (Lift.plot_map₂ (min:ℝ->ℝ->ℝ) (legal_abs.map hx) (legal_auto (clip*K) Q))
 have sg:=plot_ite (((legal_internal_eq Q).app (legal_auto Bit Q) |>.app s).app (legal_auto plus Q))
  (legal_auto (1:fixed ℝ) Q) (legal_auto (-1:fixed ℝ) Q)
 exact plot_ite ((((legal_internal_eq Q).app (legal_auto Cell Q)).app c).app (legal_auto variance Q))
  (Lift.plot_map₂ (· + ·) (Lift.plot_map₂ (· * ·) sg w) (Lift.plot_map₂ (· * ·) (legal_auto (2*(clip*K)) Q) hx))
  (Lift.plot_map₂ (· * ·) (legal_abs.map (Lift.plot_map (λn:ℤ=>(n:ℝ)) (pageVal.map c))) hx)
@[simp] theorem sign_plus:sign plus=1:=by simp [sign]
@[simp] theorem sign_minus:sign minus = -1:=by simp [sign]
lemma sign_rev (s):sign (rev s) = - sign s:=by
  rcases signs s with rfl | rfl <;> simp
lemma weigh_gap (x y:(fixed ℝ)) :
   |weigh x - weigh y| <= 2*(clip*K)*|x-y| := by
 have t:0<=clip*K:=by (nlinarith only [(Q_large 504000000).left,(Q_large 507000000).left])
 unfold weigh
 rw [sq_sub_sq,abs_mul]
 refine mul_le_mul ?_ ?_ (abs_nonneg _) (by positivity)
 · rw [abs_of_nonneg (by positivity)]
   linarith [min_le_right |x| (clip*K),min_le_right |y| (clip*K)]
 · (grind)
lemma effect_mono (c s):Monotone (effect c s):=by
  intro x y h
  unfold effect;split
  · have:=(abs_le.mp (weigh_gap y x))
    rw [abs_of_nonneg (sub_nonneg.mpr h)] at this
    rcases signs s with rfl | rfl <;> simp only [sign_plus,sign_minus] <;> linarith
  · gcongr
lemma effect_flip (c s x):effect c (rev s) x = -effect c s (-x):=by
 unfold effect;split
 · rw [sign_rev];unfold weigh;rw [abs_neg];ring
 · ring
lemma effect_mod (c s) {x p:(fixed ℝ)} (m:(Grow p K 1))
   (h:(Grow p x 1)):(Grow p (effect c s x) 1):=by
 have u:Grow p clip 1:=(Grow.of_nonneg_le (Q_pos _).le
   (Q_strictMono.monotone (by decide:504000000<=507000000))).trans m
 have a:Grow p (cap:fixed ℝ) 1:=(Grow.of_nonneg_le (Q_pos _).le
   (Q_strictMono.monotone (by decide:503600000<=507000000))).trans m
 have v:=(hintCast_le (α:=ℝ)).mpr (val_le c)
 rw [hintCast_add,hintCast_one,hintCast_hnatCast,zabs] at v
 have t:=(Grow.boundedAbs (a.add (Grow.refl _)) v).absLeft
 have n:Grow p (sign s) 1:=by
   unfold sign;split
   · exact Grow.refl _
   exact (Grow.refl _).negLeft
 unfold effect weigh
 split
 · exact (n.mulOne ((h.absLeft.minLeft (u.mulOne m)).powOne 2)).add
    (((Grow.twoBound _).mulOne (u.mulOne m)).mulOne h)
 exact t.mulOne h
lemma effect_raw (c s) {x:(fixed ℝ)} (h : |x| <= rawRad) :
   |effect c s x| <= atomRad:=by
 rw [rawRad,hintCast_hnatCast,QN_cast] at h
 rw [atomRad,hintCast_hnatCast,QN_cast]
 have y:Grow (Q 507100000) K 1 :=
   (Grow.of_nonneg_le (Q_pos _).le (Q_strictMono.monotone (by decide:507000000<=507100000))).trans
     (Grow.selfBound _)
 exact ((Q_gap (by decide:507100000<507200000)).lt_of_mod
   (effect_mod c s y (Grow.boundedAbs (Grow.selfBound _) h)).absLeft (Q_pos _).le).le
variable {G:Scale} [Deep G]
def dial (G:Scale) [Deep G] (c:Cell) (s:Bit):Curve G where
 run:=effect c s
 mono:=effect_mono c s
 mod _ h:=effect_mod c s (qDeep G (by decide:507000000<=510000000)) h
 legal:=(legal_effect.app (legal_auto c)).app (legal_auto s)
lemma legal_dial:Legal (dial G) :=
 legal_fun λ _ _ hc=>plot_fun λ _ u _ hs =>
  (legal_effect.map (hc.reindex u)).app hs
lemma dial_rev (c s):dial G c (rev s)=(dial G c s).flip:=by
 unfold dial Curve.flip
 congr 1
 exact funext (effect_flip c s)
lemma dial_tame (c s):(dial G c s).Tame (peak G):=by
 intro x h;exact effect_mod c s (peakMod G (qPay (by decide:507000000<=509000000))) h
lemma dial_whole (c s):(dial G c s).Whole:=by
  intro x
  have:∃ i:(fixed ℤ),effect c s x=i:=by
    unfold effect weigh sign
    rw [show K=(Kz:fixed ℝ) by rw [Kz,hintCast_hnatCast,QN_cast],
      show clip=(clipZ:fixed ℝ) by rw [clipZ,hintCast_hnatCast,QN_cast]]
    have ab (i:fixed ℤ):((|i| : fixed ℤ):fixed ℝ) = |(i:fixed ℝ)| := by
      by_cases u:0 <= i
      · have t:0<=(i:fixed ℝ):=by simpa using (hintCast_le (α:=ℝ)).mpr u
        rw [abs_of_nonneg u,abs_of_nonneg t]
      · have t:(i:fixed ℝ)<=0:=by simpa using (hintCast_le (α:=ℝ)).mpr (le_of_not_ge u)
        rw [abs_of_nonpos (le_of_not_ge u),hintCast_neg,abs_of_nonpos t]
    have mn (i j:fixed ℤ):((min i j:fixed ℤ):fixed ℝ)=min (i:fixed ℝ) (j:fixed ℝ):=by
      rcases le_total i j with u | u
      · rw [min_eq_left u,min_eq_left (hintCast_le.mpr u)]
      · rw [min_eq_right u,min_eq_right (hintCast_le.mpr u)]
    split_ifs
    · refine ⟨1*min |x| (clipZ*Kz)^2+2*(clipZ*Kz)*x,?_⟩
      simp only [hintCast_add,hintCast_mul,hintCast_one,hintCast_pow,mn,ab,hintCast_ofNat]
    · refine ⟨(-1)*min |x| (clipZ*Kz)^2+2*(clipZ*Kz)*x,?_⟩
      simp only [hintCast_add,hintCast_mul,hintCast_neg,hintCast_one,hintCast_pow,mn,ab,hintCast_ofNat]
    · exact ⟨|val c| * x,by rw [hintCast_mul,ab]⟩
  change ↑(hfloor (effect c s x))=effect c s x
  obtain ⟨i,h⟩:=this
  rw [h]
  (refine (ask (ad start i) _).use ?_;rintro ⟨_,i⟩);simp
def side (c:Cell) (s:Bit):Bit :=
 if c≠variance/\val c<0 then rev s else s
lemma legal_rev:Legal rev:=legal_fun λQ _ hs =>
 Transfer.Prog.plot_read ((_:Unit)×Bool) (λ _=>Bool) (λρ => !ρ.2)
  (Transfer.Prog.plot_push Unit (λ _=>Bool) (legal_auto _ Q) hs)
lemma legal_side:Legal side:=by
 refine legal_fun λ _ _ hc=>plot_fun λQ u _ hs => ?_
 have c:=hc.reindex u
 exact plot_ite (((legal_and Q).app (legal_not.map
  ((((legal_internal_eq Q).app (legal_auto Cell Q)).app c).app (legal_auto variance Q)))).app
  (legal_truth.map (Lift.plot_map₂ (λx y:ℤ=>x<y) (pageVal.map c) (legal_auto 0 Q))))
  (legal_rev.map hs) hs
lemma side_rev (c s):side c (rev s)=rev (side c s):=by
 unfold side;split <;> rfl
@[simp] theorem side_variance (s):side variance s=s:=by simp [side]
end OAI.NumberTheory.RankCircuits.XTR.Player
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Forge
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth OAI.NumberTheory.RankCircuits.Flow Press Engine
open Classical
variable {F:Frame}
abbrev Assign (X:Material F) :=
 ∀ j:(letters F).Key,X.A →+ j.tag.r.Band
namespace Assign
variable {X Y:Material F} (p q:Assign X)
variable {t:(letters F).Target} (x:(letters F).Expr t)
def pre (p:Assign X) (f:Y.Hom X):Assign Y:=λj=>(p j).comp f
def cut (U:Set (letters F).Store):Assign X:=λj=>if j.store∈U then p j else 0
def inner (i:(letters F).Socket) (d:ℝ):Assign X:=λj=>p (j.rename i d)
def outer (i:(letters F).Socket) (d:ℝ):Assign X:=λj =>
 if h:j.store∈Set.range i then p ⟨j.tag,j.time-d,h.choose⟩ else 0
lemma outer_rename (i:(letters F).Socket) (d:ℝ) (j:(letters F).Key) :
  p.outer i d (j.rename i d)=p j:=by
 have h:i j.store∈Set.range i:=⟨_,rfl⟩
 simp [outer,Alphabet.Key.rename,h]
 rw [add_sub_cancel_right,i.injective h.choose_spec]
@[simp] theorem inner_outer (i:(letters F).Socket) (d:ℝ) :
 (p.outer i d).inner i d=p:=funext (p.outer_rename i d)
def render:(letters F).Expr t →+ (X.A →+ Amp t) :=
 DFinsupp.sumAddHom λj=>{
  toFun c:=(amp c).comp (p j)
  map_zero':=by simp
  map_add':=by intros;rw [map_add];rfl
 }
@[simp] theorem render_single (j) (c) :
  p.render (DFinsupp.single j c:(letters F).Expr t)=(amp c).comp (p j):=by
 rw [render,DFinsupp.sumAddHom_single];rfl
lemma render_sum (S:Finset (letters F).Key) (h:x.support ⊆ S) :
  p.render x = ∑ j∈S,(amp (x j)).comp (p j):=by
 have e : ∑ j∈S,DFinsupp.single j (x j)=x:=by
  apply DFinsupp.ext;intro j
  rw [DFinsupp.finsetSum_apply,Finset.sum_eq_single j,DFinsupp.single_eq_same]
  · intro i _ l;exact DFinsupp.single_eq_of_ne l.symm
  · intro m
    rw [DFinsupp.single_eq_same]
    by_contra k;exact m (h (by simpa))
 conv=>lhs;rw [← e]
 rw [map_sum];simp
lemma render_agree (h:∀ j∈x.support,p j=q j) :
  p.render x=q.render x:=by
 rw [render_sum _ _ _ le_rfl,render_sum q _ _ le_rfl]
 exact Finset.sum_congr rfl λj m=>by rw [h j m]
@[simp] theorem render_pre (f:Y.Hom X) :
    (p.pre f).render x=(p.render x).comp f:=by
  induction x using DFinsupp.induction with
  | h0=>simp
  | ha j b x _ _ ih =>
    rw [map_add,map_add,render_single,render_single,ih];rfl
@[simp] theorem render_zero :
 (0:Assign X).render x=0:=by rw [render_sum _ _ _ le_rfl];simp
@[simp] theorem render_add :
  (p+q).render x=p.render x+q.render x:=by
 rw [render_sum _ _ _ le_rfl,render_sum p _ _ le_rfl,render_sum q _ _ le_rfl]
 simp [AddMonoidHom.comp_add,Finset.sum_add_distrib]
@[simp] theorem render_sub :
  (p-q).render x=p.render x - q.render x:=by
 rw [eq_sub_iff_add_eq,← render_add];simp
@[simp] theorem render_map {a b:Shape F.g} (f:a.Hom b)
    (y:(letters F).Expr (port F a)) :
    p.render (Alphabet.Expr.map (route F f) y) =
      (wire F f).comp (p.render y):=by
  induction y using DFinsupp.induction with
  | h0=>simp
  | ha j c y _ _ ih =>
    have e:Alphabet.Expr.map (route F f) (DFinsupp.single j c) =
        DFinsupp.single j (route F f _ c):=by
      apply DFinsupp.ext;intro k
      rcases eq_or_ne k j with rfl|h
      · simp
      · simp [DFinsupp.single_eq_of_ne h]
    rw [map_add,map_add,map_add,e,render_single,render_single,ih,
      AddMonoidHom.comp_add]
    rfl
@[simp] theorem render_post (i:(letters F).Socket) (d) :
    p.render (Alphabet.post i d _ x)=(p.inner i d).render x:=by
  unfold Alphabet.post
  induction x using DFinsupp.induction with
  | h0=>simp
  | ha j c y _ _ ih =>
    rw [map_add,map_add,map_add,Alphabet.Expr.post_single,render_single,render_single,ih]
    rfl
@[simp] theorem render_cut (U) :
  p.render (Alphabet.cut U _ x)=(p.cut U).render x:=by
 have h:(Alphabet.cut U _ x).support ⊆ x.support:=by
  intro j
  simp [Alphabet.cut]
 rw [render_sum _ _ _ h,render_sum _ _ _ le_rfl]
 apply Finset.sum_congr rfl
 intro j _
 by_cases l:j.store∈U <;> simp [cut,Alphabet.cut,l]
@[simp] theorem render_peek (i) :
  p.render (Alphabet.peek i _ x)=(p.outer i 0).render x:=by
 have h:Alphabet.post i 0 _ (Alphabet.peek i _ x) =
   Alphabet.cut (Set.range i) _ x:=by
  apply DFinsupp.ext;intro j
  unfold Alphabet.post Alphabet.peek Alphabet.cut
  by_cases m:j.store∈Set.range i
  · obtain ⟨k,rfl⟩:=Alphabet.Key.mem_range i 0 j m;simp [m]
  · simp [Alphabet.Expr.post_off i _ _ _ m,m]
 have u:(p.outer i 0).cut (Set.range i)=p.outer i 0:=by
  funext j;by_cases m:j.store∈Set.range i <;> simp [outer,cut,m]
 have:=congrArg (λz=>(p.outer i 0).render z) h
 simpa [u] using this
end Assign
end Forge
end EllipticRank
end NumberTheory
end OAI
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open OAI.NumberTheory.RankCircuits.NSA
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
variable {G:Scale} [Deep G] {κ:HX.Sig G} {C:HX G κ} {E:Lab C}
structure Deck (E:Lab C) [Deep G] where
 bay:Bay E (peak G)
 tok:Tok->E.Ray
 legal:Legal tok
 wave (t s):bay.Wave (tok (ipair t s)) (tok (ipair t (rev s)))
namespace Deck
variable (d:Deck E)
def base (r:Reads) (s:Bit):=d.tok (ipair (readName r) s)
def path (b:Bit) (q:Page) (s:Bit) (j:(fixed ℕ)):=d.tok (ipair (pathName b q j) s)
def x (u:Pairing):=d.base {u}
def a (u:Pairing) (c:Cell) (s:Bit) :=
 (d.x u (side c s)).bend (dial G c s)
def atom (b:Bit) (q:Page) (s:Bit) (i:Bank) :=
 d.a (ipair b i) (q i) s
lemma legal_base:Legal d.base:=by unfold base;exact λI=>plot_fun λJ r x a=>plot_fun λJ_1 r x_1 a=>Plot.app (d.legal J_1) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (legal_auto (Transfer.Prog.push ((_:PUnit.{1})×Type) (λρ=>Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (λρ=>Type) (GermKit.U.standard Type) Transfer.Prog.empty Name) Bit) J_1) (Plot.app (legal_read J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))) ‹Plot x_1›))
lemma legal_path:Legal d.path:=by unfold path;exact λI=>plot_fun λJ r x a=>plot_fun λJ_1 r x_1 a=>plot_fun λJ_2 r_1 x_2 a=>plot_fun λJ_3 r_2 x_3 a=>Plot.app (d.legal J_3) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (legal_auto (Transfer.Prog.push ((_:PUnit.{1})×Type) (λρ=>Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (λρ=>Type) (GermKit.U.standard Type) Transfer.Prog.empty Name) Bit) J_3) (Plot.app (Plot.app (Plot.app (Player.legal_path J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) ‹Plot x_3›)) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))
lemma legal_x:Legal d.x:=by unfold x;exact λI=>plot_fun λJ r x a=>Plot.app (legal_base d J) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto (Transfer.Prog.push PUnit.{1} (λρ=>Type) (GermKit.U.standard Type) Transfer.Prog.empty Pairing) J) ‹Plot x›))
lemma qNW:Legal d.a:=by unfold a;exact λI=>plot_fun λJ r x a=>plot_fun λJ_1 r x_1 a=>plot_fun λJ_2 r_1 x_2 a=>Plot.app (Plot.app (Ray.legal_bend J_2) (Plot.app (Plot.app (legal_x d J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.app (legal_side J_2) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) ‹Plot x_2›))) (Plot.app (Plot.app (legal_dial J_2) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) ‹Plot x_2›)
lemma qN2:Legal d.atom:=by unfold atom;exact λI=>plot_fun λJ r x a=>plot_fun λJ_1 r x_1 a=>plot_fun λJ_2 r_1 x_2 a=>plot_fun λJ_3 r_2 x_3 a=>Plot.app (Plot.app (Plot.app (qNW d J_3) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (legal_auto (Transfer.Prog.push ((_:PUnit.{1})×Type) (λρ=>Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (λρ=>Type) (GermKit.U.standard Type) Transfer.Prog.empty Bit) Bank) J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) ‹Plot x_3›))) (Plot.app (Plot.app (Plot.app (Plot.app (legal_ieval J_3) (legal_auto Bank J_3)) (legal_auto Cell J_3)) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) ‹Plot x_3›)) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))
lemma qhD (r s):d.bay.Wave (d.base r s) (d.base r (rev s)):=d.wave _ _
lemma zeb (b q s j) :
 d.bay.Wave (d.path b q s j) (d.path b q (rev s) j):=d.wave _ _
lemma zOD (u s):d.bay.Wave (d.x u s) (d.x u (rev s)):=d.qhD _ _
lemma qdC (u c s):d.bay.Wave (d.a u c s) (d.a u c (rev s)):=by
 unfold a
 rw [side_rev,dial_rev]
 exact (d.zOD ..).bend (dial_tame ..) (dial_whole _ _)
lemma qga (b q s i) :
 d.bay.Wave (d.atom b q s i) (d.atom b q (rev s) i):=d.qdC ..
def Box (r:(fixed ℤ)):=∀ t,(d.tok t).ZBox r
structure Plays:Prop where
 zero (b q s):(OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near (peak G) (d.path b q s 0) 0)
 step (b q s i) :
  (OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near (peak G) (d.path b q s (hval i+1)) (d.path b q s (hval i)+d.atom b q s i))
lemma zAc:(Grow (peak G) (G.res (hcard Bank)) 1):=by
 rw [hcard_hFin];exact peakRes G (qPay (by decide:506000000<=509000000))
variable {d}
lemma Plays.fold (p:d.Plays) (b q s):Fold (peak G) (d.atom b q s) (d.path b q s) :=
 ⟨((d.qN2.app (legal_auto b)).app (legal_auto q)).app (legal_auto s),
  ((d.legal_path.app (legal_auto b)).app (legal_auto q)).app (legal_auto s),
  p.zero b q s,λ _ _=>(d.zeb ..).fst.mild,p.step b q s⟩
lemma Plays.score (p:d.Plays) (b q s) :
  d.bay.Score (d.atom b q s) (d.path b q s N) :=
 (p.fold b q s).score zAc (λ _=>(d.qga ..).beam.span)
lemma Plays.score_at (p:d.Plays) (b q s) {j} (h:j<=N) :
  d.bay.Score (Fold.mask (d.atom b q s) j) (d.path b q s j) :=
 (p.fold b q s).score_at zAc (λ _=>(d.qga ..).beam.span) _ h
def twin (t:Tok):Tok:=ipair (ifst t) (rev (isnd t))
@[simp] theorem zKJ (n s):twin (ipair n s)=ipair n (rev s):=by simp [twin]
lemma duo (d:Deck E) (t):d.bay.Wave (d.tok t) (d.tok (twin t)):=by
 rw [show t=ipair (ifst t) (isnd t) by simp,zKJ]
 exact d.wave ..
end Deck
namespace Deck
lemma seed (F:Bay E (peak G))
  (b:Reads->Bit->E.Ray) (l:Legal b)
  (box:∀ r s,(b r s).ZBox rawRad)
  (wave:∀ r s,F.Wave (b r s) (b r (rev s))) :
  ∃ d:Deck E,d.base=b/\d.Box rawRad:=by
 refine ⟨⟨F,λt=>b (ifst (isnd (ifst t))) (isnd t),
  legal_fun λ _ _ ht=>(l.map (legal_ifst.map (legal_isnd.map (legal_ifst.map ht)))).app (legal_isnd.map ht),?wave⟩,?_,λ _=>box _ _⟩
 · intros;simp;apply wave
 · funext r s;simp [base,readName]
lemma Box.atom {d:Deck E} (x:d.Box rawRad) (b q s i) :
  (d.atom b q s i).ZBox atomRad:=by
 unfold Deck.atom a
 set X:=d.x _ _
 have xb:X.ZBox rawRad:=x _
 intro w
 refine ⟨xb.integral.bend (dial_whole _ _) w,?_⟩
 rw [Ray.bend_val]
 (suffices qqq0:∀ (x15:NSA.Obj.El (fixed ℝ)), ∀ (y:NSA.Obj.El (fixed ℝ)),(Scale.Mod G x15)->(Scale.Mod G y)->(@And (@Eq (NSA.Obj.El (fixed ℝ)) (hintCast (hfloor x15)) x15) (hintCast (-rawRad)<=x15/\x15<=hintCast rawRad))->hintCast (-atomRad)<=(dial G (ieval q i) s).run x15/\(dial G (ieval q i) s).run x15<=hintCast atomRad from (by rename_i qqi1;have qq1 := @Obj.Stage.Eval.x G κ C (E.V w) (X.val w) (X.val w) (Obj.stageOf (X.val w) (X.val w));have qq2:=Obj.Stage.Eval.rescore qq1 _ (@Curve.mono G (dial G (ieval q i) s)) (@Curve.mod G (dial G (ieval q i) s)) (@Curve.legal G (dial G (ieval q i) s));have qq3:=Obj.Stage.Eval.within_iff qq2 (hintCast (-atomRad)) (hintCast atomRad);have qq4:=Obj.Stage.usingHyp _ (Obj.Stage.Two.goal qq3) (@Obj.Stage.Two.hyp G κ C _ _ _ _ _ _ (@stage_ZOn G κ C _ _ _ _ _ _ qq1 _ _)) (xb w);exact Obj.Stage.finish _ qq4 qqq0))
 simp only [hintCast_neg]
 rintro y _ _ _ ⟨_,a,b⟩
 exact abs_le.mp (effect_raw _ _ (abs_le.mpr ⟨a,b⟩))
def Ready (d:Deck E) :=
 ∃ d':Deck E,d'.base=d.base/\d'.Box pathRad/\d'.Plays
private lemma zLH {n:fixed ℕ} (i:HFin n):hval i<n:=by
 refine (ask (ad (ad start n) i) _).use ?_
 rintro ⟨⟨_,n⟩,i⟩
 exact i.isLt
private lemma zLJ {n:fixed ℕ} (i:HFin n):hval i+1<=n:=by
 refine (ask (ad (ad start n) i) _).use ?_
 rintro ⟨⟨_,n⟩,i⟩
 exact i.isLt
private lemma qxu (i:EndPos):hval i<=N:=by
 refine (ask (ad (ad start N) i) _).use ?_
 rintro ⟨⟨_,n⟩,i⟩
 exact Nat.le_of_lt_succ i.isLt
lemma ready {d:Deck E} (x:d.Box rawRad)
   (P:Bit->Page->Bit->(fixed ℕ)->E.Ray) (l:Legal P)
   (box:∀ b q s i,(P b q s i).ZBox pathRad)
   (zero:∀ b q s,P b q s 0=0)
   (step:∀ b q s i,P b q s (hval i+1)=P b q s (hval i)+d.atom b q s i) :
   Ready d:=by
 have whole (b q s i):(P b q s i).Whole (peak G) :=
   (box _ _ _ _).whole (zradNN _) (peakMod G
    (zradMod (QS_strictMono.monotone (by decide:507300000<=509000000))))
 have f (b q s):Fold (peak G) (d.atom b q s) (P b q s) :=
   ⟨((d.qN2.app (legal_auto b)).app (legal_auto q)).app (legal_auto s),
    ((l.app (legal_auto b)).app (legal_auto q)).app (legal_auto s),
    by rw [zero];exact Ray.Near.refl _,λ _ _=>(whole ..).mild,λ _=>by rw [step];exact Ray.Near.refl _⟩
 let e:Deck E:={
   bay:=d.bay
   tok:=λt=>route _
    (d.base · (isnd t))
    (λr=>P (ifst r) (ifst (isnd r)) (isnd t) (hval (isnd (isnd r))))
    (ifst t)
   legal:=by
    refine legal_fun λQ _ ht => ?_
    have n:=legal_ifst.map ht
    have k:=legal_isnd.map n
    have v:=legal_isnd.map k
    have s:=legal_isnd.map ht
    exact plot_ite ((((legal_internal_eq Q).app (legal_auto Bit Q)).app (legal_ifst.map n)).app (legal_auto plus Q))
      ((d.legal_base.map (legal_ifst.map k)).app s)
      ((((l.map (legal_ifst.map v)).app (legal_ifst.map (legal_isnd.map v))).app s).app
       (legal_hval.map (legal_isnd.map (legal_isnd.map v))))
   wave:=by
    intro t s;simp [route];split
    · exact d.qhD ..
    · exact ⟨(f ..).beam zAc (f ..) (λ _=>(d.qga ..).beam)
       _ (qxu _),whole ..,whole ..⟩ }
 have eq:e.base=d.base:=by
   funext r s;simp [e,base,route,readName]
 have path (b q s i) (h:i<=N):e.path b q s i=P b q s i:=by
   have:hval (endPos i)=i:=by (revert h;refine (ask (ad (ad start i) (QN 506000000)) _).use ?_;rintro ⟨⟨_,i⟩,cap1⟩ h);simpa
   simp [Deck.path,e,route,pathName,this]
 refine ⟨e,eq,?_,⟨?_,?_⟩⟩
 · intro t;dsimp [e,route];split
   · exact (x _).mono (zradLe (by decide:507100000<=507300000))
   · exact box _ _ _ _
 · intro b q s;rw [path _ _ _ _ (by (refine (ask (ad start (QN 506000000)) _).use ?_;rintro ⟨_,cap0⟩);omega),zero];exact Ray.Near.refl _
 · have ea:e.atom=d.atom:=by unfold atom a Deck.x;rw [eq]
   intro b q s i
   rw [path _ _ _ _ (zLJ i),path _ _ _ _ (zLH i).le,step,ea];exact Ray.Near.refl _
variable {Ω:NSA.Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω]
variable {V:C.Obj} {pos:0<V.dim}
private def back (v:Bank) (n:(fixed ℕ)):Bank :=
 (by refine (im (ad (ad (ad start (QN 506000000)) n) v) _).pick ?_;exact (λρ=>if h:ρ.1.2<ρ.1.1.2 then ⟨ρ.1.2,h⟩ else ρ.2))
private lemma legal_back (v:Bank):Legal (back v):=by
 refine legal_fun λQ _ hn => ?_
 let A:=(_:Unit)×ℕ
 let B:=(_:A)×(ℕ)
 let C:=(ρ:B)×(Fin ρ.1.2)
 exact Transfer.Prog.plot_read C (λρ=>Fin ρ.1.1.2)
  (λρ=>if h:ρ.1.2<ρ.1.1.2 then ⟨ρ.1.2,h⟩ else ρ.2)
  (Transfer.Prog.plot_push B (λρ=>Fin ρ.1.2)
   (Transfer.Prog.plot_push A (λ _=>ℕ)
   (legal_auto _ Q) hn) (legal_auto v Q))
lemma write {d:Deck (room Ω pos)} {O} (st:Stack O V) (w:Writes O)
   (x:d.Box rawRad):Ready d:=by
 let v:Bank:=Classical.ofNonempty
 have:=fits_page.test
 let work (t:(ProdObj Bit ((ProdObj Page ((ProdObj Bit Ω)))))) (n:(fixed ℕ)):V.Flag :=
   d.atom (ifst t) (ifst (isnd t)) (ifst (isnd (isnd t))) (back v n)
     (isnd (isnd (isnd t)))
 obtain ⟨X,l,box,zero,step⟩:=w _ st _ N atomRad
   (by apply (hnatCast_le (α:=ℝ)).mp;exact ((slackAboveQ
     (by decide:506000000<=509999999) 680000000).lt_of_mod (QS_cmp _).2 (Slack_positive _).le).le)
   (zradNN _) (zradMod ((QS_strictMono.monotone
     (by decide:507200000<=510000000)).trans Deep.high))
   work (legal_fun λ _ _ ht=>plot_fun λQ u _ hn =>
     have p:=ht.reindex u
     have a:=legal_isnd.map p
     have b:=legal_isnd.map a
     (Ray.legal_val.map ((((d.qN2.map (legal_ifst.map p)).app (legal_ifst.map a)).app
      (legal_ifst.map b)).app ((legal_back v).map hn))).app (legal_isnd.map b)) (λt n=>x.atom ..)
 refine ready x (λb q s n =>
   ⟨λy=>X (ipair b (ipair q (ipair s y))) n,
     legal_fun λQ _ hy=>(l.map (((legal_ipair Q).app (legal_auto b Q)).app
      (((legal_ipair Q).app (legal_auto q Q)).app
       (((legal_ipair Q).app (legal_auto s Q)).app hy)))).app (legal_auto n Q)⟩)
   (by
     refine legal_fun λ _ b hb=>plot_fun λ _ j q hq=>plot_fun λ _ k s hs =>
      plot_fun λ _ u n hn => ?_
     change Plot (λi=>λy:Ω=>X (ipair (b (j (k (u i)))) (ipair (q (k (u i))) (ipair (s (u i)) y))) (n i))
     refine plot_fun λQ t _ hy => ?_
     have p:=((legal_ipair Q).app ((hs.reindex u).reindex t)).app hy
     have v:=((legal_ipair Q).app (((hq.reindex k).reindex u).reindex t)).app p
     exact (l.map (((legal_ipair Q).app ((((hb.reindex j).reindex k).reindex u).reindex t)).app v)).app (hn.reindex t))
   ?_ ?_ ?_
 · intro b q s n
   refine Ray.ZBox.mono (λ _=>box ..) ?_
   apply (hintCast_le (α:=ℝ)).mp
   simp only [atomRad,pathRad,hintCast_mul,hintCast_hnatCast,N,QN_cast]
   exact ((gapQ (by decide:507200000<507300000)).lt_of_mod
     ((progQ (by decide:506000000<=507200000)).mul (QS_cmp _).2) (Q_pos _).le).le
 · intros;apply Ray.injective;funext;exact zero _
 · intro b q s i;apply Ray.injective;funext y
   have:back v (hval i)=i:=by (refine (ask (ad (ad (ad start (QN 506000000)) i) v) _).use ?_;rintro ⟨⟨⟨_,cap0⟩,i⟩,cap2⟩);simp [i.isLt]
   change X _ (hval i+1)=X _ (hval i)+(d.atom b q s i) y
   rw [step _ _ (zLH i)]
   simp [work,this]
   rw [show isnd (isnd (isnd (ipair b (ipair q (ipair s y)))))=y by simp]
end Deck
end OAI.NumberTheory.RankCircuits.XTR.Player
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA
open Pin21
open OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.Tropic
open OAI.NumberTheory.RankCircuits.Tropic.Steps
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
variable {G:Scale} [Deep G] {κ:HX.Sig G} {C:HX G κ} {E:Lab C}
structure Gain where
 val:(fixed ℝ)
 nn:0<=val
 small:polish.Mod val
namespace Gain
instance:Law Gain (internalSpace Dyn.{0}):=Law.pull val
instance:AllLegal Gain:=⟨λa=>legal_auto a.val⟩
lemma legal_val:Legal val:=by refine legal_fun λI x hx => ?_;exact hx
lemma legal_mk:Legal @mk:=by
 refine legal_fun λ _ bX0 bH0=>plot_fun λ _ bR1 bX1 bH1=>plot_fun λI bR2 k _k => ?_;have hx:=((bH0.reindex bR1).reindex bR2);exact hx
lemma cost (g:Gain) :
 0<=g.val/\polish.Mod g.val:=⟨g.nn,g.small⟩
variable (g h:Gain)
def mul:Gain:=⟨g.val*h.val,by (nlinarith only [(cost g).1,(cost h).1]),by (exact Scale.Mod.mul (cost g).right (cost h).right)⟩
instance:Mul Gain:=⟨mul⟩
lemma legal_mul:Legal (· * · : Gain->_->_):=by
 exact legal_fun λ _ _ hg=>plot_fun λ _ u _ hh =>
  Lift.plot_map₂ (λa b:ℝ=>a*b) (legal_val.map (hg.reindex u)) (legal_val.map hh)
@[simp] theorem val_mul:(g*h).val=g.val*h.val:=rfl
lemma mod (G:Scale) [Deep G] (g:Gain):G.Mod g.val:=g.small.mono (polishDeep G)
def qEa (G:Scale) [Deep G]:=G.res' g.val (g.mod G)
def curve (G:Scale) [Deep G]:Curve G where
 run x:=g.val*x
 mono:=λ _ _ k=>mul_le_mul_of_nonneg_left k g.nn
 mod:=λ _ m=>(g.mod G).mul m
 legal:=legal_fun λQ _ hx=>Lift.plot_map₂ (λa b:ℝ=>a*b) (legal_auto g.val Q) hx
def on (X:E.Ray):=X.bend (g.curve G)
lemma tame:(g.curve G).Tame (peak G):=by
 intro x m;exact (peakMod G g.small).mulOne m
lemma qOw:Legal (curve (G:=G)):=by
 refine legal_fun λ _ a ha => ?_
 change Plot (λi=>((a i).curve G).run)
 exact plot_fun λ _ u _ hx=>Lift.plot_map₂ (λa b:ℝ=>a*b)
  (legal_val.map (ha.reindex u)) hx
lemma legal_on:Legal (on (E:=E)):=by unfold on;exact λI=>plot_fun λJ r x a=>plot_fun λJ_1 r x_1 a_1=>Plot.app (Plot.app (Ray.legal_bend J_1) a_1) (Plot.app (qOw J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))
variable (X Y:E.Ray)
lemma zaC:g.on X=X.scale g.val (g.mod G):=by
 (suffices q0:∀ (w:NSA.Obj.El E.Ω),Obj.Flag.rescore (X.val w) (curve g G).run (curve g G).mono (curve g G).mod (curve g G).legal=Obj.Flag.scale (X.val w) g.val (mod G g) from (by rename_i qi1;have q1 := @mod _ qi1 g;have q2 := @id (∀ (w:NSA.Obj.El E.Ω),(on g X).val w=(Ray.scale X g.val q1).val w) q0;exact Ray.pilot_eq _ _ q2));intro w;(suffices q0:∀ (x y:NSA.Obj.El (fixed ℝ)),Scale.Mod G x->Scale.Mod G y->(curve g G).run x=max g.val 0*x from (by rename_i qi1;have q1 := @Obj.Stage.Eval.x G κ C (E.V w) (X.val w) (X.val w) (Obj.stageOf (X.val w) (X.val w));have q2:=Obj.Stage.Eval.rescore q1 _ (@Curve.mono G (curve g G)) (@Curve.mod G (curve g G)) (@Curve.legal G (curve g G));have q3:=Obj.Stage.Eval.eq_iff q2 (Obj.Stage.Eval.scale q1 _ (@mod _ qi1 g));exact Obj.Stage.finish _ (Obj.Stage.Two.goal q3) q0));intros;dsimp [curve];rw [max_eq_left g.nn]
lemma pair:(g.on X).pair Y=g.qEa G*X.pair Y:=by
 unfold qEa;(suffices q0:∀ (w:NSA.Obj.El E.Ω),Obj.Flag.pair (Obj.Flag.rescore (X.val w) (curve g G).run (curve g G).mono (curve g G).mod (curve g G).legal) (Y.val w)=Scale.res' G g.val (mod G g)*Obj.Flag.pair (X.val w) (Y.val w) from (by rename_i qi1;have q1 := @mod _ qi1 g;have q2:=Stat.mul (@Ray.stat_pair G κ C E X Y) (Scale.res' G g.val q1);have q3 := @id (∀ (w:NSA.Obj.El E.Ω),Obj.Flag.pair ((on g X).val w) (Y.val w)=Scale.res' G g.val q1*Obj.Flag.pair (X.val w) (Y.val w)) q0;exact Stat.same (@Ray.stat_pair G κ C E (on g X) Y) q2 q3));intro w;(suffices q0:∀ (x y:NSA.Obj.El (fixed ℝ)),Scale.Mod G x->Scale.Mod G y->(curve g G).run x*y=g.val*(x*y) from (by rename_i qi1;have q1 := @Obj.Stage.Eval.x G κ C (E.V w) (X.val w) (Y.val w) (Obj.stageOf (X.val w) (Y.val w));have q2 := @Obj.Stage.Eval.y G κ C (E.V w) (X.val w) (Y.val w) (Obj.stageOf (X.val w) (Y.val w));have q3:=Obj.Stage.Val.mul_l (Obj.Stage.Eval.pair q1 q2) (Obj.Stage.scalar_rep _ (@mod _ qi1 g));have q4:=Obj.Stage.Eval.rescore q1 _ (@Curve.mono G (curve g G)) (@Curve.mod G (curve g G)) (@Curve.legal G (curve g G));exact Obj.Stage.finish _ (Obj.Stage.eq (Obj.Stage.Eval.pair q4 q2) q3) q0));intros;dsimp [curve];ring
@[simp] theorem zas:g.on (X+Y)=g.on X+g.on Y:=by simp [zaC]
@[simp] theorem on_zero:g.on (0:E.Ray)=0:=by simp [zaC]
lemma d2:(g.on X).d2 (g.on Y)=g.qEa G^2*X.d2 Y:=by
 unfold qEa;(suffices q0:∀ (w:NSA.Obj.El E.Ω),Obj.Flag.d (Obj.Flag.rescore (X.val w) (curve g G).run (curve g G).mono (curve g G).mod (curve g G).legal) (Obj.Flag.rescore (Y.val w) (curve g G).run (curve g G).mono (curve g G).mod (curve g G).legal)^2=Scale.res' G g.val (mod G g)^2*Obj.Flag.d (X.val w) (Y.val w)^2 from (by rename_i qi1;have q1 := @mod _ qi1 g;have q2 := @id (∀ (w:NSA.Obj.El E.Ω),Obj.Flag.d ((on g X).val w) ((on g Y).val w)^2=Scale.res' G g.val q1^2*Obj.Flag.d (X.val w) (Y.val w)^2 :) q0;exact Stat.same (@Ray.stat_d2 G κ C E (on g X) (on g Y)) (@Stat.mul G κ C E _ _ (@Ray.stat_d2 G κ C E X Y) _) q2));intro w;(suffices q0:∀ (x y:NSA.Obj.El (fixed ℝ)),Scale.Mod G x->Scale.Mod G y->((curve g G).run x - (curve g G).run y)^2=g.val^2*(x - y)^2 from (by rename_i qi1;have q1 := @Obj.Stage.Eval.x G κ C (E.V w) (X.val w) (Y.val w) (Obj.stageOf (X.val w) (Y.val w));have q2 := @Obj.Stage.Eval.y G κ C (E.V w) (X.val w) (Y.val w) (Obj.stageOf (X.val w) (Y.val w));have q3:=Obj.Stage.Scalar.pow (Obj.Stage.scalar_rep _ (@mod _ qi1 g)) 2;have q4:=Obj.Stage.Eval.rescore q1 _ (@Curve.mono G (curve g G)) (@Curve.mod G (curve g G)) (@Curve.legal G (curve g G));have q5:=Obj.Stage.Eval.rescore q2 _ (@Curve.mono G (curve g G)) (@Curve.mod G (curve g G)) (@Curve.legal G (curve g G));have q6:=Obj.Stage.eq (Obj.Stage.Eval.d q4 q5) (Obj.Stage.Val.mul_l (Obj.Stage.Eval.d q1 q2) q3);exact Obj.Stage.finish _ q6 q0));intros;dsimp [curve];ring
lemma energy:(g.on X).energy=g.qEa G^2*X.energy:=by simpa using g.d2 X 0
lemma qYb:(g*h).on X=g.on (h.on X):=by
 (suffices q0:∀ (w:NSA.Obj.El E.Ω),Obj.Flag.rescore (X.val w) (curve (g*h) G).run (curve (g*h) G).mono (curve (g*h) G).mod (curve (g*h) G).legal=Obj.Flag.rescore (Obj.Flag.rescore (X.val w) (curve h G).run (curve h G).mono (curve h G).mod (curve h G).legal) (curve g G).run (curve g G).mono (curve g G).mod (curve g G).legal from (by rename_i qi1;have q1 := @id (∀ (w:NSA.Obj.El E.Ω),(on (g*h) X).val w=(on g (on h X)).val w) q0;exact Ray.pilot_eq _ _ q1));intro w;(suffices q0:∀ (x y:NSA.Obj.El (fixed ℝ)),Scale.Mod G x->Scale.Mod G y->(curve (g*h) G).run x=(curve g G).run ((curve h G).run x) from (by rename_i qi1;have q1 := @Obj.Stage.Eval.x G κ C (E.V w) (X.val w) (X.val w) (Obj.stageOf (X.val w) (X.val w));have q2:=Obj.Stage.Eval.rescore q1 _ (@Curve.mono G (curve (g*h) G)) (@Curve.mod G (curve (g*h) G)) (@Curve.legal G (curve (g*h) G));have q3:=Obj.Stage.Eval.rescore q1 _ (@Curve.mono G (curve h G)) (@Curve.mod G (curve h G)) (@Curve.legal G (curve h G));have q4:=Obj.Stage.Eval.rescore q3 _ (@Curve.mono G (curve g G)) (@Curve.mod G (curve g G)) (@Curve.legal G (curve g G));exact Obj.Stage.finish _ (Obj.Stage.Two.goal (Obj.Stage.Eval.eq_iff q2 q4)) q0));intros;dsimp [curve];ring
variable {Ω:NSA.Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω]
variable {V:C.Obj} {pos:0<V.dim}
lemma pull (f) (X:(room Ω pos).Ray):(g.on X).pull f=g.on (X.pull f):=rfl
variable {X Y} {F:Bay E (peak G)}
lemma near (e:(OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near (peak G) X Y)):(OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near (peak G) (g.on X) (g.on Y)):=by
 unfold Ray.Near;rw [g.d2]
 exact Much.tiny_by e ((peakRes G g.small).powOne _)
lemma mild (m:X.Mild (peak G)):(g.on X).Mild (peak G):=by
 unfold Ray.Mild;rw [g.energy]
 exact ((peakRes G g.small).powOne _).mulOne m
lemma beam (x:F.Beam X Y):F.Beam (g.on X) (g.on Y):=by
 rw [zaC,zaC];exact x.scale _ (peakRes G g.small)
lemma span (x:F.Span X):F.Span (g.on X):=(g.beam x.choose_spec).span
lemma fold {n} {a:HFin n->E.Ray} {P:(fixed ℕ)->E.Ray}
  (f:Fold (peak G) a P) :
  Fold (peak G) (λi=>g.on (a i)) (λi=>g.on (P i)) where
 leg:=legal_fun λQ _ hi=>(legal_on.map (legal_auto g Q)).app (f.leg.map hi)
 legal:=legal_fun λQ _ hi=>(legal_on.map (legal_auto g Q)).app (f.legal.map hi)
 zero:=by simpa using g.near f.zero
 mild i b:=g.mild (f.mild i b)
 step i:=by simpa using g.near (f.step i)
end Gain
open Gain
def cool:Gain:=⟨K⁻¹,(inv_pos.mpr (Q_pos _)).le,
 by rw [← one_div];exact Grow.divOne (Grow.refl _) (qOne _)⟩
@[simp] theorem qpZ:cool.val=K⁻¹:=rfl
def dry:Gain:=⟨(K^2)⁻¹,(inv_pos.mpr (pow_pos (Q_pos _) 2)).le,
 by rw [← one_div];exact Grow.divOne (Grow.refl _) (one_le_pow₀ (qOne _))⟩
@[simp] theorem qv9:dry.val=(K^2)⁻¹:=rfl
def pool:Gain:=⟨(N:(fixed ℝ))⁻¹,(inv_pos.mpr (Q_pos _)).le,
 by rw [← one_div];exact Grow.divOne (Grow.refl _) (qOne _)⟩
@[simp] theorem zhL:pool.val=(N:(fixed ℝ))⁻¹:=rfl
end OAI.NumberTheory.RankCircuits.XTR.Player
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo
open scoped Classical
open FW Housing
variable {p:Stage}
open Rise
namespace Step
variable (f:Step p)
variable (b:Batch p)
def farm (s:Board p) (k:ℕ) (a:f.Strand) (w:ℝ) (P:Point p.e.d->Prop):Set (Slot p) :=
  {x | b.Owns x/\x.node.s=s/\f.digit x.node=k/\f.strand x.node=a/\P (x.node.loc w)}
variable {s:Board p} {n:ℕ} (c:Cylinder s f.a n (pool f.s f.i))
def seat (a:f.Strand) (k:Fin n) (g:Grid s):Slot p :=
 stageSlot b (Node.run s ((f.chart c).symm (a.1,k)) a.2 g)
set_option maxRecDepth 4096 in
lemma zvc (a k):Function.Injective (f.seat b c a k):=by
 intro g g' h
 simp [seat,stageSlot,Node.run] at h
 exact h
set_option maxRecDepth 4096 in
lemma zva (a:f.Strand) (k:Fin n) {w} {P:Point p.e.d->Prop} {g:Grid s}
  (h:P (knots w g)):f.seat b c a k g∈f.farm b s k.val a w P :=
 ⟨rfl,rfl,f.read_chart c _,Prod.ext (f.pass_chart c _) rfl,h⟩
include c in
set_option maxRecDepth 4096 in
lemma qz0 (k:Fin n) (a w P) :
  (Nat.card (f.farm b s k.val a w P):ℝ) =
   (s.gridN:ℝ)^p.e.d*freq (λg:Grid s=>P (knots w g)):=by
 let domain:={g:Grid s // P (knots w g)}
 let fn (g:domain):f.farm b s k.val a w P:=⟨_,f.zva b c a k g.property⟩
 have inj:Function.Injective fn:=λ _ _ h =>
  Subtype.ext (f.zvc b c a k (congrArg Subtype.val h))
 have sur:Function.Surjective fn:=by
  have make (x:Node p) (hx:x.s=s) (hd:f.digit x=k.val) (ha:f.strand x=a)
    (hp:P (x.loc w)):∃ g:domain,(fn g).val=stageSlot b x:=by
   rcases x with ⟨t,l,z,g⟩
   change t=s at hx
   subst t
   have cl:f.chart c l=(a.1,k):=by
    apply Prod.ext
    · rw [chart_pass]
      exact congrArg Prod.fst ha
    apply Fin.ext
    rw [chart_read]
    exact hd
   have ez:a.2=z:=congrArg Prod.snd ha.symm
   refine ⟨⟨g,hp⟩, ?_⟩
   change f.seat b c a k g=_
   rw [seat, <-cl,Equiv.symm_apply_apply,ez]
  rintro ⟨x,own,hx,hd,ha,hp⟩
  obtain ⟨g,e⟩:=make x.node hx hd ha hp
  exact ⟨g,Subtype.ext (e.trans own.symm)⟩
 rw [← Nat.card_congr (Equiv.ofBijective fn ⟨inj,sur⟩),
  Nat.card_eq_fintype_card]
 have e:=card_mul_freq (λg:Grid s=>P (knots w g))
 rw [card_pad,Nat.cast_pow] at e
 exact e.symm
include c in
set_option maxRecDepth 4096 in
lemma qz2 (k:Fin n) (a w P) :
  p.stock.weight (f.farm b s k.val a w P) =
   freq (λg:Grid s=>P (knots w g)) *
    (s.total b.1.1^p.e.d/s.level b.1.1^(p.e.d+8)):=by
 have value (x) (h:x∈f.farm b s k.val a w P) :
   (p.stock.place x).payload =
    s.width b.1.1^p.e.d/s.level b.1.1^(p.e.d+8):=by
  rw [h.1.booth]
  simp only [Cell.payload,Shape.booth,Rect.vol,Finset.prod_const,Finset.card_univ,
   Fintype.card_fin,h.2.1]
 rw [Stock.weight_const _ value,f.qz0 b c,Shape.width,div_pow]
 field_simp [show (s.gridN:ℝ)≠0 from Nat.cast_ne_zero.mpr (NeZero.ne _)]
include c in
set_option maxRecDepth 4096 in
lemma qz1 (k:Fin n) (a:f.Strand)
  {w scale d:ℝ} {u q:Point p.e.d}
  (ht:s.total b.1.1=scale*w) (hw:0<w) (hscale:0<scale)
  (hle:w/s.gridN<=p.e.margin*d)
  (hu:∀ i, |u i| + d/2<=w/2)
  (hq:Inside ((1-p.e.margin)*d) u (λi=>(q i-s.level b.1.1)/scale)) :
  ∃ x∈f.farm b s k.val a w (Inside d u),
   (p.stock.place x).tag=s.paint/\(p.stock.place x).box.Mem q:=by
 let y i:=(q i-s.level b.1.1)/scale
 have small (i) : |y i| <= w/2:=by
  have hm:0<=p.e.margin*d:=le_trans (by positivity) hle
  have hy : |y i-u i| <= (1-p.e.margin)*d/2:=hq i
  (simp only [abs_le,abs_lt] at *; grind)
 choose g hg using λi=>Apex.knot_cover hw (NeZero.pos s.gridN) (small i)
 have inG:Inside d u (knots w g):=by
  intro i
  have hy : |y i-u i| <= (1-p.e.margin)*d/2:=hq i
  change |Apex.knot w (g i)-u i| <= d/2
  (simp only [abs_le,abs_lt] at *; constructor <;> linarith [hle,hg i,hy])
 refine ⟨_,f.zva b c a k inG,rfl,λi => ?_⟩
 change |q i - s.center b.1.1 g i| <= s.width b.1.1/2
 rw [Shape.center,Shape.width,ht,knot_mul,mul_div_assoc,mul_div_assoc]
 have eq:q i - s.level b.1.1=scale*y i:=by
  exact (mul_div_cancel₀ _ hscale.ne').symm
 rw [←sub_sub,eq,←mul_sub,abs_mul,abs_of_pos hscale]
 exact mul_le_mul_of_nonneg_left (hg i) hscale.le
end Step
end EllipticRank.Geo
namespace RankCircuits.XTR.Vertical
open NSA Growth HX HX.Obj
variable {G H:Scale} {κ:HX.Sig G} {C:HX G κ} {κ₂:HX.Sig H} {E:HX H κ₂}
variable {V:E.Obj} {O:C.Obj} (v:Vertical ledgerD V O)
open ScaleSeq
variable {T:Scale}
lemma zIG {x y:G.R} (hy:T.Tiny y.val) (n:0<=x) (e:x<=y) :
 T.Tiny x.val:=(Grow.of_nonneg_le (show 0<=x.val from n)
  (show x.val<=y.val from e)).trans_much (show Much T.v y.val 1 from hy)
lemma zIy {x y z:G.R} (hy:T.Tiny (y/z).val)
  (n:0<=x) (e:x<=y) (p:0<=z) :
  T.Tiny (x/z).val :=
 zIG hy (div_nonneg n p) (div_le_div_of_nonneg_right e p)
lemma zIA {x y z:G.R} (n:0<=x) (m:0<=y) (l:0<=z) :
   T.Tiny ((x+y)/z).val↔T.Tiny (x/z).val/\T.Tiny (y/z).val:=by
 constructor
 · exact λt=>⟨zIy t n (le_add_of_nonneg_right m) l,
    zIy t m (le_add_of_nonneg_left n) l⟩
 · rintro ⟨a,b⟩;rw [add_div,Scale.R.val_add];exact a.add b
variable (T) (a a' b b' c:O.Sub)
lemma qfl:0<=apart a a':=add_nonneg (Sub.dim_nonneg _) (sub_nonneg.mpr (Sub.dim_le _))
lemma zIv :
  T.Tiny (apart a a'/O.dim).val ↔
   T.Tiny ((a⊓a').dim/O.dim).val ∧
   T.Tiny ((O.dim - (a⊔a').dim)/O.dim).val :=
 zIA (Sub.dim_nonneg _) (sub_nonneg.mpr (Sub.dim_le _)) O.dim_nonneg
lemma zIx :
  T.Tiny (bad a a' b b' c/O.dim).val ↔
   (T.Tiny (apart a a'/O.dim).val/\T.Tiny (apart b b'/O.dim).val) ∧
   T.Tiny ((O.dim - ((a⊓b')⊔(a⊓b⊓c)⊔a').dim)/O.dim).val:=by
 rw [bad,sup_assoc,sup_comm a',
  zIA (add_nonneg (qfl ..) (qfl ..)) (sub_nonneg.mpr (Sub.dim_le _)) O.dim_nonneg,
  zIA (qfl ..) (qfl ..) O.dim_nonneg]
lemma zIw {x y:V.Sector}
  (pos:0<O.dim) (tx:v.Tight x) (ty:v.Tight y) :
  T.Tiny (apart (v.pass x) (v.pass y)/O.dim).val ↔
   T.Tiny (v.mass (x⊓y)).val/\T.Tiny (1 - v.mass (x⊔y)).val:=by
 rw [zIv,mass,mass,v.pass_inf tx ty,v.pass_sup tx ty,sub_div,div_self pos.ne']
end OAI.NumberTheory.RankCircuits.XTR.Vertical
end
namespace OAI.NumberTheory.RFS
open scoped Tape.Proof
lemma Square.Patch.pad {D:Script} {S:Square D} (P:S.Patch) :
  ∃ t:Tape S,t.patch=P/\t.Register/\t.Low/\t.Colors:=by
 obtain ⟨t,e,h,k⟩:=Tape.Builder.register P
 exact ⟨t,e,h,k,t.colors⟩
end OAI.NumberTheory.RFS
section
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.NSA.Pin21
noncomputable section
open OAI.NumberTheory.RankCircuits.Growth
noncomputable section
namespace OAI
namespace NumberTheory
namespace RankCircuits
namespace Square
open NSA Growth HX
open ScaleSeq
variable {G:Scale}
namespace Slot
private lemma quad {s m:Slot} (h:m.Carve s) :
    m.nu - m.mu/m.b<=(s.t/s.a^3)*(m.b - m.a)^2:=by
  have i:=h.cell.mu_le
  rw [h.muOn] at i
  calc
    _ <= m.mu/m.a - m.mu/m.b:=sub_le_sub_right m.nu_bounds.2 _
    _=m.mu*(m.b-m.a)/(m.a*m.b):=by field_simp [m.a_pos.ne',m.b_pos.ne']
    _<=(s.t/s.a*(m.b-m.a))*(m.b-m.a)/(s.a*s.a):=by
      have d:0 < m.b-m.a:=by (linarith only [HB.lt m.I])
      have e:0<s.a:=s.a_pos
      have f:0<s.t:=s.t_pos
      gcongr <;> (first | exact le_of_lt (HB.a_pos m.I) | exact h.left | linarith only [HB.a_pos m.I,h.left,HB.lt m.I])
    _=_:=by field_simp [s.a_pos.ne']
open Transfer.Prog in
lemma zn5 {I:Probe} {a:I->HB} {t:I->Hy ℝ}
  (ha:Plot a) (ht:Plot t) {p:∀ i,0<t i} {q:∀ i,(a i).b<=2*(a i).a} :
  Plot (λi=>Slot.mk (a i) (t i) (p i) (q i)) :=
 plot_read _ _ _ (plot_assumeProof _ _ (plot_push _ _ (plot_push _ _ (legal_auto empty I) ha) ht))
open Transfer.Prog in
private lemma znU {I:Probe} {x y:I->Hy ℝ}
  (hx:Plot x) (hy:Plot y) {p:∀ i,0<x i} {q:∀ i,x i<y i} :
  Plot (λi=>HB.mk (x i) (y i) (p i) (q i)) :=
 plot_read _ _ _ (plot_assumeProof _ _ (plot_push _ _ (plot_push _ _ (legal_auto empty I) hx) hy))
lemma zod (s:Slot) {I:Probe} {x y:I->Hy ℝ}
   (hx:Plot x) (hy:Plot y):Plot (λi=>s.trim (x i) (y i)):=by
 unfold Slot.trim
 refine plot_dite ?_ ?_ ?_
 · exact ((legal_and I).app (legal_truth.map (Lift.plot_map₂ (λl r:ℝ=>l<=r) (legal_auto s.a I) hx))).app
    (((legal_and I).app (legal_truth.map (Lift.plot_map₂ (λl r:ℝ=>l<r) hx hy))).app
     (legal_truth.map (Lift.plot_map₂ (λl r:ℝ=>l<=r) hy (legal_auto s.b I))))
 · exact plot_fun λJ r h _=>zn5 (znU (hx.reindex r) (hy.reindex r)) (legal_auto s.t J)
 · exact plot_fun λJ _ _ _=>legal_auto s J
lemma zn9 {I:Probe} {x:I->Slot} (hx:Plot x):Plot (λi=>(x i).nu):=by
 have h:=Lift.plot_map Stamp.toBand hx
 exact Lift.plot_map₂ (λl r:ℝ=>l*r) (Lift.plot_map Stamp.t hx)
  (Lift.plot_map₂ (λl r:ℝ=>l-r)
   (Lift.plot_map (λl:ℝ=>l⁻¹) (Lift.plot_map Band.a h))
   (Lift.plot_map (λl:ℝ=>l⁻¹) (Lift.plot_map Band.b h)))
lemma tighten {s:Slot} (hs:s.Mod G)
   (f:Slot->G.R) {d:G.R} (hd:0<=d)
   (add:∀ m l r,m.Carve s->m.qcU l r->f l+f r<=f m)
   (step:∀ m,m.Carve s->d*G.res (m.mu/m.b)<=f m)
   (hf:Legal f:=by assumption) :
   d*G.res s.nu<=f s:=by
 rw [← sub_nonneg,← (Carve.refl s).zJ5]
 refine zHO hs.1 hs.znT s.lt
   (λx y=>f (s.trim x y) - d*G.res' (s.trim x y).nu (hs.trim x y).zn8)
   (d*G.res (s.t/s.a^3)) ?_ ?_ (legal_start:=by
    apply legal_fun
    intro J x hx
    have H:=zod s (legal_auto s.a J) hx
    exact ((Scale.legal_sub J).app (hf.map H)).app
     (((Scale.legal_mul J).app (legal_auto d J)).app
      (((Scale.legal_res' J).app (zn9 H)).app (plot_proof λi=>(hs.trim s.a (x i)).zn8))))
 · intro x y i j k
   have w:=s.zCN le_rfl i j k
   unfold Scale.res'
   rw [← w.nu,Scale.res_add (hs.trim s.a x).zn8 (hs.trim x y).zn8,mul_add]
   linarith only [add _ _ _ (Carve.trim ..) w]
 intro x y i j k
 have t:=hs.trim x y
 have h:=Carve.trim s x y
 have q:=quad h
 obtain ⟨l,r⟩:=Cell.trim ⟨i,j.le,k⟩ j
 rw [l,r] at q
 have u:G.res (s.trim x y).nu - G.res ((s.trim x y).mu/y) ≤
    G.res (s.t/s.a^3)*G.res ((y-x)^2):=by
   have m₁:G.Mod ((s.trim x y).mu/y):=by
    rw [div_eq_mul_inv]
    exact t.zn7.mul (show G.Mod y⁻¹ by rw [← r];exact t.zn2)
   have m₂:G.Mod (s.t/s.a^3):=by
    rw [div_eq_mul_inv,← inv_pow]
    exact hs.2.2.mul (hs.2.1.pow 3)
   have m₃:=((hs.znT.sub hs.1).of_between (sub_nonneg.mpr j.le)
    (by linarith only [i,k])).pow 2
   rw [← Scale.res_sub t.zn8 m₁,← Scale.res_mul m₂ m₃,
    Scale.res_le_iff (t.zn8.sub m₁) (m₂.mul m₃)]
   (apply AlmostLE.of_le;linarith only [q])
 have v:=step _ h
 rw [r] at v
 unfold Scale.res'
 linarith only [v,mul_le_mul_of_nonneg_left u hd]
end Slot
end OAI.NumberTheory.RankCircuits.Square
end
open OAI.NumberTheory.RankCircuits.Tropic
open OAI.NumberTheory.RankCircuits.Tropic.Steps
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX
open ScaleSeq
open OAI.NumberTheory.RankCircuits.HX.Obj
variable {G:Scale} {κ:Sig G} {C:HX G κ}
structure Reed (s:Slot) {X:Slot->C.Obj}
  (r:∀ t,(HX.Hom (X s) (X t))) (p:∀ t,RadialView (X t))
  (u:∀ t,(X t).Sub) (m:G.R):Prop where
 mod:s.Mod G
 radial {t}:t.Carve s->(p t).On t.a t.b
 comm {t}:t.Carve s -> ∀ x,(r t).comp (p s x)=(p t x).comp (r t)
 surj {t}:t.Carve s->(r t).Surjective
 rank {t}:t.Carve s->((p s).slice t.a t.b).rank=(X t).dim
 preserves {t}:t.Carve s->(r t).image (u s)<=u t
 dim {t}:t.Carve s->(u t).dim=m*G.res t.mu
namespace Reed
variable {s:Slot} {X:Slot->C.Obj}
 {r:∀ t,(HX.Hom (X s) (X t))} {p:∀ t,RadialView (X t)}
 {u:∀ t,(X t).Sub} {m:G.R}
 (h:Reed s r p u m)
include h
lemma base:(p s).On s.a s.b:=h.radial (.refl _)
lemma ker {t:Slot} (ht:t.Carve s):(r t).ker=((p s).slice t.a t.b).ker:=by
 symm
 apply Sub.eq_of_le_of_dim_ge
 · intro _ x i
   rw [Hom.mem_ker] at i ⊢
   have a:=Hom.congr (h.comm ht t.a) x
   have b:=Hom.congr (h.comm ht t.b) x
   rw [(h.radial ht).left,Hom.comp_apply,Hom.comp_apply,Hom.zero_apply] at a
   rw [(h.radial ht).right,Hom.comp_apply,Hom.comp_apply,Hom.id_apply] at b
   simpa [RadialView.slice,a,b] using congrArg (λx=>r t x) i
 · have e:((p s).slice t.a t.b).range.dim=(r t).range.dim :=
    (h.rank ht).trans (h.surj ht).rank.symm
   linarith [(r t).dim_ker_add_range,((p s).slice t.a t.b).dim_ker_add_range]
lemma dim_image {t:Slot} (ht:t.Carve s) :
  ((r t).image (u s)).dim=(((p s).slice t.a t.b).image (u s)).dim:=by
 have d:=(r t).dim_inf_ker_add_image (u s)
 rw [h.ker ht] at d
 exact add_left_cancel (d.trans (((p s).slice t.a t.b).dim_inf_ker_add_image (u s)).symm)
lemma bound {x y} (c:s.Cell x y) :
   (((p s).slice x y).image (u s)).dim <= m*G.res (s.muOn x y):=by
 rcases c.2.1.eq_or_lt with rfl|l
 · rw [s.muOn_self,Scale.res_zero,mul_zero,RadialView.slice,sub_self]
   apply le_trans _ (show (⊥ : (X s).Sub).dim<=0 by rw [Sub.dim_bot])
   apply Sub.dim_mono
   rw [Hom.image_le];intro _ z _;simp
 have i:=Slot.Carve.trim s x y
 have b:=Sub.dim_mono (h.preserves i)
 rwa [h.dim_image i,h.dim i,(c.trim l).1,(c.trim l).2,c.trim_mu l] at b
lemma plus (x y z) :
  G.res (s.muOn x y)+G.res (s.muOn y z)=G.res (s.muOn x z):=by
 have:=h.mod
 rw [← Scale.res_add (h.mod.zoa x y) (h.mod.zoa y z),s.muOn_add]
lemma tight {x y} (c:s.Cell x y) :
  (((p s).slice x y).image (u s)).dim=m*G.res (s.muOn x y):=by
 let a:=(p s).slice s.a x
 let b:=(p s).slice x y
 let d:=(p s).slice y s.b
 have e:a+b+d=Hom.id _:=by
  unfold a b d RadialView.slice
  rw [h.base.left,h.base.right]
  abel
 have i:=qux (a+b) d (u s)
 rw [e,qJc,h.dim (.refl _), <- s.muOn_full,
  <- h.plus s.a y s.b, <- h.plus s.a x y] at i
 linarith [qux a b (u s),h.bound c,
  h.bound ⟨le_rfl,c.1,c.2.1.trans c.2.2⟩,h.bound ⟨c.1.trans c.2.1,c.2.2,le_rfl⟩]
lemma stable (x):(p s x).image (u s)<=u s:=by
 rcases le_total x s.a with i|i
 · rw [h.base.of_le i,Hom.image_le];intro _ z _;simp
 rcases le_total s.b x with j|j
 · rw [h.base.of_ge j,qJc]
 have w:=h.tight ⟨le_rfl,i,j⟩
 rw [h.base.slice_left] at w
 rw [← Sub.leak_eq_zero,(h.base.proj x).leak, <- h.base.right,← RadialView.slice,
  w,h.tight ⟨i,j,le_rfl⟩,h.dim (.refl _)]
 have k:=h.plus s.a x s.b
 rw [s.muOn_full] at k
 rw [← k]
 ring
lemma image {t:Slot} (ht:t.Carve s) :
  (r t).image (u s)=u t:=by
 apply Sub.eq_of_le_of_dim_ge (h.preserves ht)
 rw [h.dim_image ht,h.tight ht.cell,h.dim ht,ht.muOn]
lemma zCG {l t} (d:s.qcU l t) :
  ((r l).pair (r t)).Injective:=by
 rw [Hom.injective_iff]
 intro x e
 have u:r l x=0:=by simpa using congrArg El.fst e
 have v:r t x=0:=by simpa using congrArg El.snd e
 rw [← Hom.mem_ker,h.ker d.left,d.1,d.2.1,h.base.slice_left,Hom.mem_ker] at u
 rw [← Hom.mem_ker,h.ker d.right,d.2.2.1,RadialView.slice,h.base.right] at v
 simpa [u] using v
lemma split {l t} (d:s.qcU l t) :
   ((r l).pair (r t)).image (u s)=(u l).prod (u t):=by
 apply Sub.eq_of_le_of_dim_ge
 · rw [Hom.image_le];intro _ x i
   rw [Hom.mem_preimage,Hom.pair_apply,Sub.mem_prod]
   simpa using And.intro
    (h.preserves d.left ((r l).mem_image_of_mem i))
    (h.preserves d.right ((r t).mem_image_of_mem i))
 · rw [(h.zCG d).dim_image,Sub.dim_prod,h.dim d.left,h.dim d.right,h.dim (.refl _),
    <- d.mu,Scale.res_add (d.left.mod h.mod).zn7 (d.right.mod h.mod).zn7,mul_add]
end Reed
namespace Sync
variable {z:Plates true} [Rooted z] {U} (u:Sync z U)
variable {s} (hs:z.Live s)
include u hs
lemma res {t} (ht:t <= s) :
  (z.res s t).image (z.restrict U s.mu)=z.restrict U t.mu:=by
 rw [← u.qyu hs z.zNP.width (AlmostLE.of_le hs.lt.le), <- Hom.image_comp,
  z.res_ev hs ht z.zNP.width]
 have i:=hs.mono ht
 exact u.qyu i z.zNP.width (AlmostLE.of_le i.lt.le)
lemma cold :
  Reed s (z.res s) z.rad (λt=>z.restrict U t.mu) (z.mass U) where
 mod:=hs.mod.zn6 (by letI:PrismAPI:=prismAPI;exact z.dLeG)
 radial ht:=z.rad_on (hs.mono ht.le)
 comm ht:=z.res_rad hs ht.le
 surj ht:=z.res_surj hs ht.le
 rank ht:=by
  rw [z.rad_rank_mass hs ht.cell,ht.muOn]
  exact (z.dim_V_mass (hs.mono ht.le).mu).symm
 preserves ht:=(u.res hs ht.le).le
 dim ht:=u.dim_restrict (hs.mono ht.le).mu
variable {p} (hp:z.Has p)
include hp
lemma hot {m} (hm:z.Valid m) :
  Reed s (λt=>z.resY s t p m) (λt=>z.radY t p m)
   (λt=>z.knot U t p m) (z.B*z.mass U) where
 mod:=hs.mod.zn6 (by letI:PrismAPI:=prismAPI;exact z.dLeG)
 radial ht:=z.radY_on (hs.mono ht.le) hp hm
 comm ht:=z.resY_radY hs ht.le hp hm
 surj ht:=z.resY_surj_thick hs ht.le hp hm ht.t
 rank ht:=by
  rw [Hom.rank,z.radY_rank_mass hs hp hm ht.cell,ht.muOn,
   (z.free_Y_mass (hs.mono ht.le) hp hm).dim]
 preserves ht:=u.resY hs hp ht.le hm
 dim ht:=by rw [(u.qDg (hs.mono ht.le) hp _).dim,mul_assoc]
lemma zpV {t} (ht:t <= s) :
  (z.resY s t p .canon).image (z.knot U s p .canon)=z.knot U t p .canon:=by
 have i:=hs.mono ht
 rw [← u.qzD hs hp z.zNP.width (AlmostLE.of_le (z.qzV hs hp)), <- Hom.image_comp,
  z.resY_ey hs ht hp z.zNP.width,u.qzD i hp z.zNP.width (AlmostLE.of_le (z.qzV i hp))]
end Sync
end OAI.NumberTheory.RankCircuits.Square
end
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX
open ScaleSeq
open OAI.NumberTheory.RankCircuits.HX.Obj
section
variable {G:Scale} {κ:Sig G} {C:HX G κ} {X:C.Obj} {U V:X.Sub}
lemma zCU (i:U<=V) {Q R:X.Sub} (j:V⊓Q<=R) :
  V.leak R - U.leak R<=V.leak Q - U.leak Q:=by
 have eq (T:X.Sub) (t:T<=V):T.leak Q=T.leak (R⊓Q):=by
  rw [inf_comm,Sub.leak_inf,Sub.leak_eq_zero.mpr ((inf_le_inf_right Q t).trans j),add_zero]
 rw [eq V le_rfl,eq U i,Sub.leak_inf,Sub.leak_inf]
 linarith [Sub.leak_mono_left (inf_le_inf i (le_refl R)) Q]
variable [C.Rolls]
lemma zC0 (i:U<=V)
  {B x u v} (fx:X.Free B x) (fu:U.Free B u) (fv:V.Free B v)
  (s:u<=v)
  {d} (db:d<=B) {Q:X.Sub} (j:V⊓Q<=X.rollIm d) :
  d*(v-u)<=V.leak Q - U.leak Q:=by
 refine le_trans ?_ (zCU i j)
 rw [fv.leak_rollIm fx,fu.leak_rollIm fx, <- mul_sub]
 exact mul_le_mul_of_nonneg_right (le_min (le_max_left ..) db) (sub_nonneg.mpr s)
end
namespace Plates
variable (z:Plates true)
lemma zqd (x):z.restrict ⊥ x = ⊥ := by
 apply bot_unique
 rw [← Sub.zone_le,z.zPo]
 exact inf_le_left
lemma qU1:z.mass ⊥ = 0:=by
 rw [Sheets.mass,z.zqd,Sub.dim_bot]
lemma qxn:Sync z ⊥ where
 ht:=z.Q.ht_isWeight.bot
 track A:=by rw [Zone.image_bot]
 dim_restrict _:=by rw [z.zqd,Sub.dim_bot,z.qU1,zero_mul]
 ev _ _:=by rw [z.zqd,Hom.image_bot];exact bot_le
 ev_extra _ _ _:=by rw [z.zqd,Hom.image_bot];exact bot_le
 br _ _:=by rw [z.zqd,Hom.image_bot]
end Plates
namespace Span
variable {z:Plates true} (b:Span z)
def spread {s p m} (D:(z.Y s p m).Sub) :=
 (z.knot b.U s p m).leak D - (z.knot b.L s p m).leak D
lemma legal_spread:Legal (@spread z b):=by unfold spread;exact λI=>plot_fun λJ r x a=>plot_fun λJ_1 r x_1 a=>plot_fun λJ_2 r_1 x_2 a=>plot_fun λJ_3 r_2 x_3 a=>Plot.app (Plot.app (Scale.legal_sub J_3) (Plot.app (Plot.app (Plot.app (Sub.legal_leak J_3) (Plot.app (Plot.app (Plot.app (Plates.legal_Y z J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.app (Plot.app (Plot.app (Plates.qPk z J_3) (legal_auto b.U J_3)) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) ‹Plot x_3›)) (Plot.app (Plot.app (Plot.app (Sub.legal_leak J_3) (Plot.app (Plot.app (Plot.app (Plates.legal_Y z J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.app (Plot.app (Plot.app (Plates.qPk z J_3) (legal_auto b.L J_3)) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) ‹Plot x_3›)
lemma qfa:0<=b.amount:=sub_nonneg.mpr (z.mass_mono b.le)
variable [Rooted z]
lemma zCM {s p m l r} (hs:z.Live s) (hp:z.Has p) (hm:z.Valid m)
  (d:s.qcU l r) {D Dl Dr}
  (il:(z.resY s l p m).image D<=Dl)
  (ir:(z.resY s r p m).image D<=Dr) :
  b.spread Dl+b.spread Dr<=b.spread D:=by
 unfold spread
 rw [sub_add_sub_comm,← Sub.leak_prod,← Sub.leak_prod,
  <- (b.syncU.hot hs hp hm).split d,← (b.syncL.hot hs hp hm).split d,
  Hom.leak_image,Hom.leak_image]
 apply zCU (z.knot_mono b.le ..)
 apply le_trans inf_le_right
 intro _ x hx
 rw [Hom.mem_preimage,Hom.pair_apply,Sub.mem_prod]
 simpa using And.intro (il (Hom.mem_image_of_mem _ hx)) (ir (Hom.mem_image_of_mem _ hx))
end Span
namespace Sync
variable {z:Plates true} [Rooted z] {U} (u:Sync z U)
variable {s p m}
include u
lemma qyS (D:(z.Y s p m).Sub) {k:z.G.R}
  (full:(⊤ : (z.Y s p m).Sub).leak D=z.unit*k)
  (bound:∀ b:Span z,b.amount*k<=b.spread D) :
  (z.knot U s p m).leak D=z.mass U*k:=by
 obtain ⟨V,v,all⟩:=Rooted.top (z:=z)
 have t:z.restrict V 1 = ⊤ := by
  apply top_unique
  rw [← Sub.zone_le,z.zPo]
  exact le_inf (all _) le_rfl
 have w:z.mass V=z.unit:=by
  rw [Sheets.mass,t,Sub.dim_top,z.dim_V_mass (show z.Width 1 from ⟨zero_le_one,z.d.mod_one⟩),Scale.res_one,mul_one]
 have l:=bound ⟨⊥,U,bot_le,z.qxn,u⟩
 have h:=bound ⟨U,V,all U,u,v⟩
 simp only [Span.amount,Span.spread,z.qU1,w] at l h
 linarith [Sub.leak_nonneg (z.knot ⊥ s p m) D,
  Sub.leak_mono_left (show z.knot V s p m <= ⊤ from le_top) D]
end Sync
end OAI.NumberTheory.RankCircuits.Square
end
end
noncomputable section
open OAI.NumberTheory.RankCircuits.Growth
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
variable {G:Scale} [Deep G] {κ:HX.Sig G} {C:HX G κ} {E:Lab C}
variable {H:Scale} [Deep H] {μ:HX.Sig H} {B:HX H μ} {D:Lab B}
namespace Deck
variable {L:(fixed ℝ)} {c:Cable E (peak G) D (peak H) L}
variable {d:Deck E} {e:Deck D}
def Wed (d:Deck E) (c:Cable E (peak G) D (peak H) L) (e:Deck D) :=
 ∀ t,c.Wire (d.tok t) (e.tok t)
lemma send {Y:Tok->D.Ray} (l:Legal Y)
  (h:∀ t,c.Wire (d.tok t) (Y t)) :
  ∃ e:Deck D,e.tok=Y/\d.Wed c e :=
 ⟨⟨c.bay d.bay,Y,l,λ _ _=>Cable.Twin.out ⟨d.wave ..,h _,h _⟩⟩,rfl,h⟩
lemma Wed.duo (h:d.Wed c e) (t) :
  c.Twin d.bay (d.tok t) (d.tok (twin t)) (e.tok t) (e.tok (twin t)) :=
 ⟨d.duo t,h t,h _⟩
lemma Wed.path (h:d.Wed c e) (b q s j) :
  c.Twin d.bay (d.path b q s j) (d.path b q (rev s) j)
   (e.path b q s j) (e.path b q (rev s) j) :=
 ⟨d.zeb ..,h _,h _⟩
lemma Wed.atom (h:d.Wed c e) (b q s i) :
  c.Twin d.bay (d.atom b q s i) (d.atom b q (rev s) i)
   (e.atom b q s i) (e.atom b q (rev s) i) :=
 ⟨d.qga ..,(h _).bend rfl (dial_tame _ _) (dial_whole _ _),
  (h _).bend rfl (dial_tame _ _) (dial_whole _ _)⟩
lemma Wed.plays (h:d.Wed c e) (p:d.Plays):e.Plays where
 zero b q s:=(h.path ..).eq .zero (p.zero b q s)
 step b q s i:=((h.path ..).add (h.atom ..) (h.path ..) (p.step b q s i).symm).symm
structure Expense (d:Deck E) (e:Deck D) (L:(fixed ℝ)):Prop where
 mild:polish.Mod L
 nn:0<=L
 energy (t) {f:Curve G} {g:Curve H} (eq:f.run=g.run) (m:f.Tame (peak G)) :
  (AlmostLE polish.v (((e.tok t).bend g).energy.val) (L*((d.tok t).bend f).energy.val))
 d2 (t u):(AlmostLE polish.v (((e.tok t).d2 (e.tok u)).val) (L*((d.tok t).d2 (d.tok u)).val))
lemma Wed.expense (h:d.Wed c e)
  (dist:∀ t u,(AlmostLE ((peak G).val) (((e.tok t).d2 (e.tok u)).val) (L*((d.tok t).d2 (d.tok u)).val))) :
  d.Expense e L where
 mild:=c.budget.2.expand (peakBridge G).2
 nn:=by (exact c.budget.left)
 energy t _ _ eq m:=((h.duo t).energy eq m).shrink (peakBridge G).1
 d2 t u:=(dist t u).shrink (peakBridge G).1
lemma Expense.trans {E':Lab C} {d':Deck E'} {M:(fixed ℝ)}
  (h:d.Expense d' M) (k:d'.Expense e L):d.Expense e (L*M) where
 mild:=by (exact Scale.Mod.mul k.mild h.mild)
 nn:=mul_nonneg k.nn h.nn
 energy t _ _ eq m:=by
  rw [mul_assoc]
  exact (k.energy t eq m).trans ((h.energy t rfl m).mul_left_nonneg k.nn k.mild)
 d2 t u:=by
  rw [mul_assoc]
  exact (k.d2 t u).trans ((h.d2 t u).mul_left_nonneg k.nn k.mild)
variable {Ω:NSA.Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω]
variable {V:C.Obj} {pos:0<V.dim}
variable {Ω':NSA.Obj.{0}} [HFinite Ω'] [Testable Ω'] [Nonempty Ω']
variable {W:B.Obj} {pos':0<W.dim}
def Mirror (d:Deck (room Ω pos)) (e:Deck (room Ω' pos'))
  (g:HPerm Ω) (g':HPerm Ω') :=
 ∀ t u,(OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near (peak G) ((d.tok t).pull g) (d.tok u)) →
  (OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near (peak H) ((e.tok t).pull g') (e.tok u))
def Safe (d:Deck E) (ok:∀ w,(E.V w).Sub->Prop) :=
 ∀ t w i,ok w ((d.tok t w).cut i)
end Deck
end OAI.NumberTheory.RankCircuits.XTR.Player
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
open OAI.NumberTheory.RankCircuits.HX.Obj VF
section
variable {G:Scale} {κ:Sig G} {C:HX G κ} [C.Rolls]
variable {X Y:C.Obj} {U D:X.Sub} {V:Y.Sub} {B k m:G.R}
lemma qDl {p:(HX.Hom X X)} (h:p.Projector)
  (fu:U.Free B k) (i:p.image U<=U) (d:(p.image U).dim=B*m) :
  (p.image U).Free B m:=by
 have e:U=p.image U⊔(Hom.id X - p).image U:=by
  refine le_antisymm (h.le_sup_compl U) (sup_le i ?_)
  rw [Hom.image_le];intro _ x hx
  rw [Hom.mem_preimage,Hom.sub_apply,Hom.id_apply]
  exact U.sub_mem hx (i (p.mem_image_of_mem hx))
 rw [e] at fu
 exact Sub.free_of_summand fu (h.inf_compl ..) d
lemma zEY (f:(HX.Hom X Y))
  (fd:D.Free B k) (fy:Y.Free B k)
  (fu:U.Free B m) (fv:V.Free B m) (ud:U<=D)
  {c} (cb:c<B) (j:Y.rollIm c<=f.image D)
  (i:f.image U<=V) :
  f.image U=V⊓f.image D:=by
 have h:D.inc.image (D.inc.preimage U)=U:=by
  rw [Hom.image_preimage,D.inc_range];simp [inf_eq_right.mpr ud]
 have g:(f.comp D.inc).range=f.image D:=by
  rw [Hom.range,Hom.image_comp,Hom.image_top,D.inc_range]
 rw [← h] at fu i ⊢
 rw [← Hom.image_comp] at i ⊢
 rw [← g] at j ⊢
 exact Hom.saturation (Sub.free_obj.mpr fd) fy
  ((Sub.free_image_iff D.inc_injective).mp fu) fv cb j i
end
end OAI.NumberTheory.RankCircuits.Square
end
end
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open OAI.NumberTheory.RankCircuits.Growth
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square
open NSA Growth ScaleSeq StageSize
abbrev zbJ:=EjN 14
lemma zbY:zbJ≠0:=by
 apply mt (congrArg (λn:fixed ℕ=>(n:fixed ℝ)))
 rw [hnatCast_zero]
 exact (show (zbJ:(fixed ℝ))≠0 by (linarith only [EjN_cast 14,(Ej_trigger 14).left,(Ej_trigger 0).right.left,(Q_large 510000000).left]))
namespace Soundstage
variable (z:Soundstage)
lemma degree:z.k.dg<=Cloud 640000000:=by
 have:hlog z.k.dg<=hlog (Cloud 640000000):=by
  rw [hlog_Cloud]
  exact ((U_Slack 640000000).lt_of_mod z.size.log_dg (Slack_positive _).le).le
 (by_cases h:0<z.k.dg;exact (logOrder h (Cloud_pos 640000000)).mp this;exact (not_lt.mp h).trans (Cloud_pos 640000000).le)
def zbH:(fixed ℝ) :=
 (by refine (im (ad (ad (ad start (EjN 14)) z.toStageData.6) z.toStageData.1) _).pick ?_;exact (λρ=>Nat.cast (Nat.card (Fin ρ.1.1.2×ρ.1.2×Arch ρ.2.K))))
lemma qr7:Grow (Cloud 640000000) z.k.dg 1 :=
 (Grow.of_nonneg_le (zero_le_one.trans z.k.dg_ge) z.degree).trans (Grow.selfBound _)
lemma zbT:z.zbH<=Cloud 630000000:=by
 have e:z.zbH=zbJ*(hcard z.L*z.k.dg):=by
   unfold zbH
   (refine (ask (ad (ad (ad start (EjN 14)) z.L) z.k) _).use ?_;rintro ⟨⟨⟨_,cap0⟩,cap1⟩,cap2⟩)
   simp only [Nat.card_prod,Nat.card_fin,Nat.cast_mul]
   rw [Nat.card_eq_fintype_card (α:=Arch _),NumberField.Embeddings.card]
 rw [e]
 have p:Grow (Cloud 640000000) (zbJ:Hy ℝ) 1 :=
   (Grow.of_not_flip (Ej_trigger 14).2.2).change (Grow.of_not_flip (Q_Cloud_gap _ _))
 have l:Grow (Cloud 640000000) (hcard z.L:Hy ℝ) 1 :=
   (Grow.of_nonneg_le (trop_hnatCast _) z.size.lanes).trans (Grow.selfBound _)
 exact ((Cloud_gap (show 630000000<640000000 by decide)).lt_of_mod
   (p.mulOne (l.mulOne z.qr7)) (Cloud_pos _).le).le
lemma zfQ :
   (HFinset.card z.primes:(fixed ℝ))*z.k.dg<=Cloud 630000000:=by
 have a:Grow (Cloud 640000000) U.v 1:=(QS_cmp 200000000).1.change
   (Grow.of_not_flip (Q_Cloud_gap _ _))
 have m:=Grow.change (U.light_mod z.primes) a
 exact ((Cloud_gap (show 630000000<640000000 by decide)).lt_of_mod
   (m.mulOne z.qr7) (Cloud_pos _).le).le
lemma lane_fit {x} (h:Pitch.On x) :
   z.zbH<=((by refine (im (ad start x) _).pick ?_;exact (λρ=>ρ.2.s)))⁻¹:=by
 have hs:(by refine (im (ad start x) _).pick ?_;exact (λρ=>ρ.2.s))=Pitch.s:=by
   have f:=h.env
   unfold Pitch.s
   (revert f;refine (ask (ad (ad (ad start x) Geo.N0) (Ej 20)) _).use ?_;rintro ⟨⟨⟨_,x⟩,cap1⟩,cap2⟩ f);exact congrArg Housing.Env.s f
 rw [hs]
 refine z.zbT.trans ?_
 have:Slack 630000000<=(Geo.N0:(fixed ℝ))^40:=by
   have u:Much (Slack 630000000) 1 (Geo.N0:Hy ℝ):=by
    intro h
    apply Slack_gap (show 0<630000000 by decide)
    rw [Slack_zero, <- Drum.nCore]
    exact h.powOne _
   exact (u.scale_le Drum.nPos).trans (le_self_pow₀ Drum.nOne (by decide))
 unfold Cloud
 (apply (logOrder (logPair _).1 (inv_pos.mpr Pitch.str.1)).mp;rw [(logPair _).2,logInverse,Pitch.str.2,neg_neg];exact this)
lemma pad_fit {x} (h:Pitch.On x) :
  zbJ<=(by refine (im (ad start x) _).pick ?_;exact (λρ=>ρ.2.I.G)):=by
 have eqR:(by refine (im (ad start x) _).pick ?_;exact (λρ=>ρ.2.I.G))=Drum.G:=Eq.trans (by (refine (ask (ad start x) _).use ?_;rintro ⟨_,x⟩);rfl) h.drum.2.2.1
 rw [eqR]
 exact (hnatCast_le (α:=ℝ)).mp (show (zbJ:(fixed ℝ))<=Drum.G from (Ej_gap (show 14<55 by decide)).scale_le (castEj_pos _))
lemma prime_fit {x} (h:Pitch.On x) :
  HFinset.card z.primes<=(by refine (im (ad start x) _).pick ?_;exact (λρ=>ρ.2.I.l)):=by
 have eqR:(by refine (im (ad start x) _).pick ?_;exact (λρ=>ρ.2.I.l))=Drum.l:=Eq.trans (by (refine (ask (ad start x) _).use ?_;rintro ⟨_,x⟩);rfl) h.drum.2.1
 rw [eqR]
 exact (hnatCast_le (α:=ℝ)).mp (show (HFinset.card z.primes:(fixed ℝ))<=Drum.l from
  (((Drum.nEj (show 0<15 by decide)).shrink
    ((QS_cmp 200000000).1.change
     (Grow.of_not_flip (Q_gap (by decide:200000000<510000000))))).lt_of_mod
       (U.light_mod z.primes) (castEj_pos _).le).le)
end Soundstage
end Casting
end EllipticRank
end NumberTheory
end OAI
end
noncomputable section
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open OAI.NumberTheory.RankCircuits.Growth
namespace OAI
namespace NumberTheory
namespace EllipticRank
namespace Casting
open OAI.NumberTheory.RankCircuits Square
open NSA Growth ScaleSeq StageSize
namespace Soundstage
variable (z:Soundstage)
lemma depth_fit {x} (h:Pitch.On x) :
   0<=z.bar/\2*z.bar<=(by refine (im (ad start x) _).pick ?_;exact (λρ=>ρ.2.I.B)):=by
 have eqR:(by refine (im (ad start x) _).pick ?_;exact (λρ=>ρ.2.I.B))=Drum.B:=Eq.trans (by (refine (ask (ad start x) _).use ?_;rintro ⟨_,x⟩);rfl) h.drum.2.2.2.2.1
 rw [eqR]
 rw [z.size.bar]
 have a:Grow (Q 510000000) R.v 1:=(QS_cmp 300000000).1.change
   (Grow.of_not_flip (Q_gap (by decide:300000000<510000000)))
 exact ⟨R.v_pos.le,((Drum.nEj (show 0<1 by decide)).lt_of_mod
   ((Grow.twoBound _).mulOne a) (castEj_pos _).le).le⟩
end Soundstage
end OAI.NumberTheory.EllipticRank.Casting
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.Growth
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square
open HX NSA Growth
open Square.Params
open scoped Classical
namespace Hem
variable (z:Sheets true)
class Bound:Prop where
 unit_nonneg:0<=z.unit
 bound (x):(z.v x).dim<=z.unit*z.B
 dim {x}:(0<=x/\x<=z.bar)->(z.v x).dim=z.unit*z.G.res x
 height (x):z.height (z.v x)=0
 track {x y A} :
  (0<=x/\x<=z.bar)->(0<=y/\y<=z.bar)->z.OK A →
  (AlmostLE z.sharp.v (x+z.ht A) y) →
  (z.v x).image (z.track A)<=z.v y
 split {x y} {m:(fixed ℕ)} :
  (0<=x/\x<=z.bar)->(0<=y/\y<=z.bar) →
  0 < m->(AlmostEq z.sharp.v (z.logSize m) x) →
  (z.v x).dim+(z.v y).dim ≤
   (z.v x⊔(z.v y).image (z.track (z.natMat m))).dim
variable [Bound z] {x y w:(fixed ℝ)} {A:z.mat} {m:(fixed ℕ)}
omit [Bound z] in
lemma strip (h:z.Width x):0<=x/\x<=z.bar :=
 ⟨h.1,(z.gaps_d.2.lt_of_mod h.2 z.gaps.2.2.1.le).le⟩
lemma zJC (h:z.Pass x y A) :
  (z.v x).image (z.track A)<=z.v y :=
 Bound.track (strip z h.left) (strip z h.right) h.ok h.covers
lemma quP (hx:0<=x/\x<=z.bar) (hy:0<=y/\y<=z.bar)
  (hw:0<=w/\w<=z.bar) (d:(AlmostEq z.sharp.v (x+y) w)) :
  (z.v w).dim=(z.v x).dim+(z.v y).dim:=by
 rw [Bound.dim hw,Bound.dim hx,Bound.dim hy, <- mul_add]
 congr 1
 have m:=Scale.Mod.mono z.gaps.2.2.2.1 z.rG.le
 have ax:=Scale.Mod.of_between m hx.1 hx.2
 have ay:=Scale.Mod.of_between m hy.1 hy.2
 have aw:=Scale.Mod.of_between m hw.1 hw.2
 rw [← Scale.res_add ax ay]
 exact (Scale.res_eq_iff aw (ax.add ay)).mpr (d.symm.shrink z.sharp_ge)
lemma zND (hx:0<=x/\x<=z.bar) (hy:0<=y/\y<=z.bar)
   (p:0 < m) (e:(AlmostEq z.sharp.v (z.logSize m) x))
   (hw:0<=w/\w<=z.bar) (d:(AlmostEq z.sharp.v (x+y) w)) :
   z.v x⊔(z.v y).image (z.track (z.natMat m))=z.v w:=by
 apply Zone.eq_of_le_of_dim_ge
 · apply sup_le _ (Bound.track hy hw (z.ok_natMat _) (by (apply AlmostLE.absorb (AlmostEq.le d) (AlmostEq.le e);linarith only [ht_natMat z.toParams m])))
   intro s a h
   simpa [z.track_one] using (Bound.track hx hw z.ok_one (by (apply AlmostLE.balance (AlmostEq.le d);linarith only [ht_one z.toParams,hy.1])))
     (Zone.act_mem_image _ h)
 rw [quP z hx hy hw d]
 exact Bound.split hx hy p e
lemma apart (hx:0<=x/\x<=z.bar) (hy:0<=y/\y<=z.bar)
  (p:0 < m) (e:(AlmostEq z.sharp.v (z.logSize m) x)) :
  z.v x⊓(z.v y).image (z.track (z.natMat m)) = ⊥ := by
 rw [← Zone.dim_eq_zero]
 refine le_antisymm ?_ (Zone.dim_nonneg _)
 linarith only [Bound.split hx hy p e,(z.v y).dim_image_le (z.track (z.natMat m)),
  (z.v x).dim_inf_add_sup ((z.v y).image (z.track (z.natMat m)))]
def pad (y:(fixed ℝ)):(fixed ℕ):=z.q.nat^z.step z.q y
omit [Bound z] in
lemma pad_pos (y:(fixed ℝ)):0<pad z y:=by
 have h:=z.q.nat_pos
 (revert h;refine (ask (ad (ad (ad start z.q) y) z.n) _).use ?_;rintro ⟨⟨⟨_,cap0⟩,y⟩,cap3⟩ h)
 exact pow_pos h _
omit [Bound z] in
lemma zb3 (hy:0<=y):(AlmostEq z.sharp.v (z.logSize (pad z y)) y):=by
 rw [pad,z.logSize_power]
 exact z.step_sharp z.q_mem hy
def tail (y:(fixed ℝ)):z.C.Zone z.w :=
 (z.v (z.bar-y)).image (z.track (z.natMat (pad z y)))
omit [Bound z] in
lemma legal_tail:Legal (tail z):=by
 refine legal_fun λJ x a => ?_
 have t:Plot (λi=>z.step z.q (x i)):=(Transfer.Prog.plot_read ((_:(_:(_:PUnit.{1})×ℝ)×ℕ)×Nat.Primes) (λρ=>ℕ) (λρ => ⌈HMul.hMul (α:=ℝ) ρ.1.1.2 ↑ρ.1.2/Real.log ↑↑ρ.2⌉₊) (Transfer.Prog.plot_push ((_:(_:PUnit.{1})×ℝ)×ℕ) (λρ=>Nat.Primes) (Transfer.Prog.plot_push ((_:PUnit.{1})×ℝ) (λρ=>ℕ) (Transfer.Prog.plot_push PUnit.{1} (λρ=>ℝ) (legal_auto Transfer.Prog.empty J) a) (legal_auto z.n J)) (legal_auto z.q J)))
 have p:Plot (λi=>pad z (x i)):=Lift.plot_map₂ (λa b:ℕ=>a^b) (legal_auto z.q.nat J) t
 have n:Plot (λi=>z.k.nn (pad z (x i))):=(Transfer.Prog.plot_read ((_:(_:PUnit.{1})×StationField)×ℕ) (λρ=>StationField.K ρ.1.2) (λρ => ↑ρ.2) (Transfer.Prog.plot_push ((_:PUnit.{1})×StationField) (λρ=>ℕ) (legal_auto (Transfer.Prog.push PUnit.{1} (λρ=>StationField) (fixed StationField) Transfer.Prog.empty z.k) J) p))
 have m:Plot (λi=>z.natMat (pad z (x i))):=(Transfer.Prog.plot_read ((ρ:(ρ:(_:(_:(_:PUnit.{1})×StationField)×Type)×Type)×StationField.K ρ.1.1.2)×Matrix ρ.1.1.2 ρ.1.2 (StationField.K ρ.1.1.1.2)) (λρ=>Matrix ρ.1.1.1.2 ρ.1.1.2 (StationField.K ρ.1.1.1.1.2)) (λρ=>HSMul.hSMul (α:=StationField.K ρ.1.1.1.1.2) (β:=Matrix ρ.1.1.1.2 ρ.1.1.2 (StationField.K ρ.1.1.1.1.2)) ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ:(_:(_:(_:PUnit.{1})×StationField)×Type)×Type)×StationField.K ρ.1.1.2) (λρ=>Matrix ρ.1.1.2 ρ.1.2 (StationField.K ρ.1.1.1.2)) (Transfer.Prog.plot_push ((_:(_:(_:PUnit.{1})×StationField)×Type)×Type) (λρ=>StationField.K ρ.1.1.2) (legal_auto (Transfer.Prog.push ((_:(_:PUnit.{1})×StationField)×Type) (λρ=>Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_:PUnit.{1})×StationField) (λρ=>Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (λρ=>StationField) (fixed StationField) Transfer.Prog.empty z.k) z.L) z.L) J) n) (legal_auto 1 J)))
 have v:=(Sheets.legal_v z J).app (Lift.plot_map₂ (λa b:ℝ=>a - b) (legal_auto z.bar J) a)
 exact ((((Zone.legal_image J).app (legal_auto z.w J)).app (legal_auto z.w J)).app v).app ((Chassis.legal_track z.toChassis J).app m)
def Ready (x y:(fixed ℝ)) (A:z.mat) :=
 (0<=x/\x<=z.bar)/\(0<=y/\y<=z.bar)/\z.OK A/\x+z.ht A<=z.bar
omit [Bound z] in
lemma ready (h:z.Pass x y A):Ready z x y A:=by
 have u:x+z.ht A - y<=1:=(le_max_left _ _).trans (Much.tinyLE h.covers)
 have v:=z.gaps_d.2.lt_of_mod (Scale.Mod.add h.right.2 z.d.mod_one) z.gaps.2.2.1.le
 exact ⟨strip z h.left,strip z h.right,h.ok,by linarith only [u,v]⟩
lemma reserve (h:Ready z x y A) :
    z.v y⊓tail z y = ⊥ /\ (z.v x).image (z.track A)<=z.v y⊔tail z y:=by
  obtain ⟨hx,hy,k,n⟩:=h
  have hy':0<=z.bar-y/\z.bar-y<=z.bar:=by (constructor <;> first | assumption | positivity | linarith only [hy.left,hy.right])
  have b:0<=z.bar/\z.bar<=z.bar:=by (constructor <;> first | assumption | positivity | linarith only [z.gaps.right.right.left])
  refine ⟨apart z hy hy' (pad_pos z y) (zb3 z hy.1), ?_⟩
  rw [tail,zND z hy hy' (pad_pos z y) (zb3 z hy.1) b (AlmostEq.fromEq (by ring))]
  exact Bound.track hx b k (.of_le n)
end Hem
end Casting
end EllipticRank
end NumberTheory
end OAI
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA
open Pin21
open OAI.NumberTheory.RankCircuits.Growth
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square
open HX NSA Growth
open Square.Params
open scoped Classical
namespace Hem
variable (z:Sheets true)
variable [Bound z] {x y w:(fixed ℝ)} {A:z.mat}
def vx (x y:(fixed ℝ)) (A:z.mat):(HX.Hom (z.V x) (z.V y)) :=
 if h:Ready z x y A then
  Crochet.baste _ _ _ _ (reserve z h).1 (reserve z h).2
 else 0
omit [Bound z] in
private lemma zgX {I:Probe} {x y:I->fixed ℝ} {A:I->z.mat}
  (a:Plot x) (b:Plot y) (c:Plot A) :
  Plot (λi=>Ready z (x i) (y i) (A i)):=by
 have X:Plot (λi=>0<=x i):=(legal_truth I).app (Lift.plot_map₂ (λa b:ℝ=>a<=b) (legal_auto (0:fixed ℝ) I) a)
 have X':Plot (λi=>x i<=z.bar):=(legal_truth I).app (Lift.plot_map₂ (λa b:ℝ=>a<=b) a (legal_auto z.bar I))
 have Y:Plot (λi=>0<=y i):=(legal_truth I).app (Lift.plot_map₂ (λa b:ℝ=>a<=b) (legal_auto (0:fixed ℝ) I) b)
 have Y':Plot (λi=>y i<=z.bar):=(legal_truth I).app (Lift.plot_map₂ (λa b:ℝ=>a<=b) b (legal_auto z.bar I))
 have Q:Plot (λi=>z.OK (A i)):=Transfer.Prog.plot_readProp _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ I) c)
 have ht:Plot (λi=>NF.ht (A i)):=Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ I) c)
 have h:Plot (λi=>z.ht (A i)):=Lift.plot_map₂ (λa b:ℝ=>a/b) ht (legal_auto (z.n:fixed ℝ) I)
 have H:Plot (λi=>x i+z.ht (A i)<=z.bar):=by
  exact (legal_truth I).app (Lift.plot_map₂ (λa b:ℝ=>a<=b) (Lift.plot_map₂ (λa b:ℝ=>a+b) a h) (legal_auto z.bar I))
 exact ((legal_and I).app (((legal_and I).app X).app X')).app
  (((legal_and I).app (((legal_and I).app Y).app Y')).app (((legal_and I).app Q).app H))
lemma legal_vx:Legal (vx z):=by
 unfold vx
 apply legal_fun
 intro I x a
 apply plot_fun
 intro J r y b
 apply plot_fun
 intro K s A c
 have X:=(a.reindex r).reindex s
 have Y:=b.reindex s
 refine plot_dite (zgX z X Y c) ?_ ?_
 · apply plot_fun
   intro T t h _
   have W:=legal_auto z.w T
   have u:=((@Crochet.legal_baste z.G z.sigX z.C T).app W).app W
   have v:=(u.app (z.legal_v.map (X.reindex t))).app (z.legal_v.map (Y.reindex t))
   have k:=(v.app ((legal_tail z).map (Y.reindex t))).app (z.legal_track.map (c.reindex t))
   exact (k.app (plot_proof λi=>(reserve z (h i)).1)).app
    (plot_proof λi=>(reserve z (h i)).2)
 · apply plot_fun
   intro T t _ _
   exact ((@Hom.legal_zero z.G z.sigX z.C T).app (z.legal_V.map (X.reindex t))).app
    (z.legal_V.map (Y.reindex t))
lemma zMz (h:z.Pass x y A) :
  vx z x y A=(z.v x).map _ _ (zJC z h):=by
 erw [vx,dif_pos (ready z h)]
 exact Crochet.baste_eq ..
lemma zp5 {p:HPrime} (hp:z.Has p) (h:Ready z x y A) :
  z.Q.red p (z.v y)⊓z.Q.red p (tail z y) = ⊥ ∧
  (z.Q.red p (z.v x)).image (z.track A)<=z.Q.red p (z.v y)⊔z.Q.red p (tail z y):=by
 have v:z.Q.ht (z.v y)=0:=Bound.height y
 have t:z.Q.ht (tail z y)=0 :=
  le_antisymm ((z.Q.ht_image_le ..).trans (Bound.height _).le) (z.Q.ht_nonneg _)
 rw [← z.Q.red_sup v t hp,← z.Q.red_inf v t hp,(reserve z h).1,z.Q.red_bot]
 exact ⟨rfl,z.Q.red_carries _ _ _ _ (reserve z h).2⟩
def vy₂ (p:HPrime) (x y:(fixed ℝ)) (A:z.mat):(HX.Hom (z.V₂ x p) (z.V₂ y p)) :=
 if h:z.Has p/\Ready z x y A then
  Crochet.baste _ _ _ _ (zp5 z h.1 h.2).1 (zp5 z h.1 h.2).2
 else 0
def vy (p:HPrime) (x y:(fixed ℝ)) (A:z.mat):(HX.Hom (z.Vy x p) (z.Vy y p)) :=
 (vy₂ z p x y A).crop (z.B/2) z.B
lemma legal_vy₂:Legal (vy₂ z):=by
 unfold vy₂
 apply legal_fun
 intro I p a
 apply plot_fun
 intro J r x b
 apply plot_fun
 intro K s y c
 apply plot_fun
 intro D u A d
 have P:=((a.reindex r).reindex s).reindex u
 have X:=(b.reindex s).reindex u
 have Y:=c.reindex u
 have mem:Plot (λi=>z.Has (p (r (s (u i))))):=by
   exact Transfer.Prog.plot_readProp _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ D) P)
 refine plot_dite (((legal_and D).app mem).app (zgX z X Y d)) ?_ ?_
 · apply plot_fun
   intro T t h _
   have W:=legal_auto z.w T
   have R:=((Chassis.legal_red₂ z.toChassis T).app (P.reindex t)).app W
   have g:=((@Crochet.legal_baste z.G z.sigX z.H T).app W).app W
   have v:=(g.app (R.app (z.legal_v.map (X.reindex t)))).app
    (R.app (z.legal_v.map (Y.reindex t)))
   have k:=(v.app (R.app ((legal_tail z).map (Y.reindex t)))).app
    (z.legal_track.map (d.reindex t))
   exact (k.app (plot_proof λi=>(zp5 z (h i).1 (h i).2).1)).app
    (plot_proof λi=>(zp5 z (h i).1 (h i).2).2)
 · apply plot_fun
   intro T t _ _
   exact ((@Hom.legal_zero z.G z.sigX z.H T).app
    ((z.legal_V₂.map (X.reindex t)).app (P.reindex t))).app
     ((z.legal_V₂.map (Y.reindex t)).app (P.reindex t))
lemma legal_vy:Legal (vy z):=by unfold vy;exact λI=>plot_fun λJ r x a=>plot_fun λJ_1 r x_1 a_1=>plot_fun λJ_2 r_1 x_2 a_2=>plot_fun λJ_3 r_2 x_3 a_3=>Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_crop J_3) (Plot.app (Plot.app (Sheets.legal_V₂ z J_3) (Plot.reindex (Plot.reindex a_1 r_1) r_2)) (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2))) (Plot.app (Plot.app (Sheets.legal_V₂ z J_3) (Plot.reindex a_2 r_2)) (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2))) (legal_auto (B z.toParams/2) J_3)) (legal_auto (B z.toParams) J_3)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_vy₂ z J_3) (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2)) (Plot.reindex (Plot.reindex a_1 r_1) r_2)) (Plot.reindex a_2 r_2)) a_3)
lemma vy₂_map {p} (hp:z.Has p) (h:z.Pass x y A) :
  vy₂ z p x y A =
   (z.Q.red p (z.v x)).map _ _ (z.Q.red_carries _ _ _ _ (zJC z h)):=by
 erw [vy₂,dif_pos (And.intro hp (ready z h))]
 exact Crochet.baste_eq ..
lemma radix {m:(fixed ℕ)}
   (hx:z.Width x) (hy:z.Width y) (hw:z.Width w)
   (p:0 < m) (d:(AlmostEq z.sharp.v (x+y) w)) (e:(AlmostEq z.sharp.v (z.logSize m) x)) :
   ((vx z x w 1).copair (vx z y w (z.natMat m))).Bijective:=by
 rw [zMz z (show z.Pass x w 1 from ⟨hx,hw,z.ok_one,by (apply AlmostLE.balance (AlmostEq.le d);linarith only [ht_one z.toParams,hy.1])⟩),
   zMz z (show z.Pass y w (z.natMat m) from ⟨hy,hw,z.ok_natMat m,by (apply AlmostLE.absorb (AlmostEq.le e) (AlmostEq.le d);linarith only [ht_natMat z.toParams m])⟩)]
 apply Hom.Surjective.bijective
 · rw [Hom.surjective_iff]
   intro c
   have h:((z.v x⊔(z.v y).image (z.track (z.natMat m))).contains ((z.v w).val c)):=by
    rw [zND z (strip z hx) (strip z hy) p e (strip z hw) d]
    exact Zone.val_mem ..
   obtain ⟨a,ha,b,hb,k⟩:=Zone.mem_sup.mp h
   obtain ⟨b,bm,rfl⟩:=Zone.mem_image.mp hb
   refine ⟨.pair ((z.v x).obj.view a ha) ((z.v y).obj.view b bm),?_⟩
   apply (z.v w).val_inj.mp
   erw [Hom.copair_apply,Obj.El.fst_pair,Obj.El.snd_pair,Zone.val_add,Zone.val_map,Zone.val_map]
   simpa only [Zone.val_view,z.track_one,act_id]
 · change ((HX.Obj.prod ((z.v x).obj) ((z.v y).obj))).dim<=(z.v w).obj.dim
   simp only [Obj.dim_prod,Zone.dim_obj,quP z (strip z hx) (strip z hy) (strip z hw) d,le_refl]
end Hem
end Casting
end EllipticRank
end NumberTheory
end OAI
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open OAI.NumberTheory.RankCircuits.NSA
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square
open HX NSA Growth
open Square.Params
open scoped Classical
namespace Hem
variable (z:Sheets true)
set_option synthInstance.maxSize 2048 in
def zEQ [Bound z]:Printing z where
 permit:=(by refine (im (ad (ad start z.toAmbient.1) z.toSettings.12) _).pick ?_;exact (λρ x x_1 x_2 x_3 x_4=>False))
 vx:=vx z
 vy₂:=vy₂ z
 vy:=vy z
 ev _ _:=0
 br _ _:=0
 res _ _:=0
 rad _ _:=0
 Y _ _ _:=(⊥ : z.H.Zone z.w).obj
 ey _ _ _:=0
 resY _ _ _ _:=0
 radY _ _ _ _:=0
 fly _ _ _ _ _:=0
 cost _ _ _:=0
 Y₂ _ _:=(⊥ : z.H.Zone z.w).obj
 ey₂ _ _ _:=0
 ver₂ _ _ _:=0
 res₂ _ _ _:=0
 tray _ _ _ _:=⊥
 pour _ _ _ _:=0
 Lens _ _ _:=(⊥ : z.H.Zone z.w).obj
 lo _ _ _:=0
 hi _ _ _:=0
 focus _ _ _ _ _:=0
 beam _ _ _ _ _:=0
 cut _ _ _:=0
 arc _ _ _ _:=0
 legal_vx:=by exact λI=>legal_vx z I
 legal_vy₂:=by exact λI=>legal_vy₂ z I
 legal_vy:=by exact λI=>legal_vy z I
 legal_ev:=by exact λI=>plot_fun λJ r x a=>plot_fun λJ_1 r x_1 a=>Plot.app (Plot.app (Hom.legal_zero J_1) (Plot.app (Sheets.legal_V z J_1) ‹Plot x_1›)) (Plot.app (Sheets.legal_X z J_1) (Plot.reindex ‹Plot x› r))
 legal_br:=by exact λI=>plot_fun λJ r x a=>plot_fun λJ_1 r x_1 a=>Plot.app (Plot.app (Hom.legal_zero J_1) (Plot.app (Sheets.legal_X z J_1) (Plot.reindex ‹Plot x› r))) (Plot.app (Sheets.legal_X z J_1) (Plot.reindex ‹Plot x› r))
 legal_res:=by exact λI=>plot_fun λJ r x a=>plot_fun λJ_1 r x_1 a=>Plot.app (Plot.app (Hom.legal_zero J_1) (Plot.app (Sheets.legal_X z J_1) (Plot.reindex ‹Plot x› r))) (Plot.app (Sheets.legal_X z J_1) ‹Plot x_1›)
 legal_rad:=by exact λI=>plot_fun λJ r x a=>plot_fun λJ_1 r x_1 a=>Plot.app (Plot.app (Hom.legal_zero J_1) (Plot.app (Sheets.legal_X z J_1) (Plot.reindex ‹Plot x› r))) (Plot.app (Sheets.legal_X z J_1) (Plot.reindex ‹Plot x› r))
 legal_Y:=by exact λI=>plot_fun λJ r x a=>plot_fun λJ_1 r x a=>plot_fun λJ r x a=>legal_auto (Zone.obj ⊥) J
 legal_ey:=by exact λI=>plot_fun λJ r x a=>plot_fun λJ_1 r x a=>plot_fun λJ r x_1 a=>Plot.app (Plot.app (Hom.legal_zero J) (Plot.app (Plot.app (Sheets.legal_Vy z J) ‹Plot x_1›) (Plot.reindex ‹Plot x› r))) (legal_auto (Zone.obj ⊥) J)
 legal_resY:=by exact λI=>plot_fun λJ r x a=>plot_fun λJ_1 r x a=>plot_fun λJ r x a=>plot_fun λJ_2 r x a=>legal_auto 0 J_2
 legal_radY:=by exact λI=>plot_fun λJ r x a=>plot_fun λJ_1 r x a=>plot_fun λJ r x a=>plot_fun λJ_2 r x a=>legal_auto 0 J_2
 legal_fly:=by exact λI=>plot_fun λJ r x a=>plot_fun λJ_1 r x a=>plot_fun λJ r x_1 a=>plot_fun λJ_2 r_1 x_2 a=>plot_fun λJ_3 r_2 x_3 a=>legal_auto 0 J_3
 legal_cost:=by exact λI=>plot_fun λJ r x a=>plot_fun λJ_1 r x a=>plot_fun λJ r x a=>legal_auto 0 J
 legal_Y₂:=by exact λI=>plot_fun λJ r x a=>plot_fun λJ_1 r x a=>legal_auto (Zone.obj ⊥) J_1
 legal_ey₂:=by exact λI=>plot_fun λJ r x a=>plot_fun λJ_1 r x a=>plot_fun λJ r x_1 a=>Plot.app (Plot.app (Hom.legal_zero J) (Plot.app (Plot.app (Sheets.legal_V₂ z J) ‹Plot x_1›) (Plot.reindex ‹Plot x› r))) (legal_auto (Zone.obj ⊥) J)
 legal_ver₂:=by exact λI=>plot_fun λJ r x a=>plot_fun λJ_1 r x a=>plot_fun λJ r x a=>legal_auto 0 J
 legal_res₂:=by exact λI=>plot_fun λJ r x a=>plot_fun λJ_1 r x a=>plot_fun λJ r x a=>legal_auto 0 J
 legal_tray:=by exact λI=>plot_fun λJ r x a=>plot_fun λJ_1 r x a=>plot_fun λJ r x a=>plot_fun λJ_2 r x a=>legal_auto ⊥ J_2
 legal_pour:=by exact λI=>plot_fun λJ r x a=>plot_fun λJ_1 r x a=>plot_fun λJ r x a=>plot_fun λJ_2 r x a=>legal_auto 0 J_2
 legal_Lens:=by exact λI=>plot_fun λJ r x a=>plot_fun λJ_1 r x a=>plot_fun λJ r x a=>legal_auto (Zone.obj ⊥) J
 legal_lo:=by exact λI=>plot_fun λJ r x a=>plot_fun λJ_1 r x a=>plot_fun λJ r x a=>legal_auto 0 J
 legal_hi:=by exact λI=>plot_fun λJ r x a=>plot_fun λJ_1 r x a=>plot_fun λJ r x a=>legal_auto 0 J
 legal_focus:=by exact λI=>plot_fun λJ r x a=>plot_fun λJ_1 r x a=>plot_fun λJ r x a=>plot_fun λJ_2 r x a=>plot_fun λJ r x a=>legal_auto 0 J
 legal_beam:=by exact λI=>plot_fun λJ r x a=>plot_fun λJ_1 r x a=>plot_fun λJ r x a=>plot_fun λJ_2 r x_1 a=>plot_fun λJ_3 r_1 x_2 a=>legal_auto 0 J_3
 legal_cut:=by exact λI=>plot_fun λJ r x a=>plot_fun λJ_1 r x_1 a=>plot_fun λJ_2 r_1 x_2 a=>Plot.app (Plot.app (Hom.legal_zero J_2) (Plot.app (Plot.app (Sheets.legal_Vy z J_2) (Plot.reindex ‹Plot x_1› r_1)) (Plot.reindex (Plot.reindex ‹Plot x› r) r_1))) (Plot.app (Plot.app (Sheets.legal_Vy z J_2) ‹Plot x_2›) (Plot.reindex (Plot.reindex ‹Plot x› r) r_1))
 legal_arc:=by exact λI=>plot_fun λJ r x a=>plot_fun λJ_1 r x_1 a=>plot_fun λJ_2 r_1 x_2 a=>plot_fun λJ_3 r_2 x_3 a=>Plot.app (Plot.app (Hom.legal_zero J_3) (Plot.app (Plot.app (Sheets.legal_Vy z J_3) (Plot.reindex (Plot.reindex ‹Plot x_1› r_1) r_2)) (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x› r) r_1) r_2))) (Plot.app (Plot.app (Sheets.legal_Vy z J_3) (Plot.reindex (Plot.reindex ‹Plot x_1› r_1) r_2)) (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x› r) r_1) r_2))
lemma page [Bound z]:SectionPage ⟨z,zEQ z⟩ where
 unit_nonneg:=Bound.unit_nonneg
 dim_V_mass {x} h:=by
  change (z.v x).obj.dim=_
  rw [Zone.dim_obj]
  change z.Width _ at h
  exact Bound.dim (strip z h)
 dim_V_bound_mass x:=by
  change (z.v x).obj.dim<=_
  rw [Zone.dim_obj]
  exact Bound.bound _
 ht_v:=Bound.height
 ht_den:=z.Q.ht_bot
 vx_desc h:=⟨Zone.desc_map _ _ _ (zJC z h),zMz z h⟩
 vy₂_desc hp h :=
  ⟨Zone.desc_map _ _ _ (z.Q.red_carries _ _ _ _ (zJC z h)),vy₂_map z hp h⟩
 slice_vy {p x y A} _ _:=by
  refine ⟨Hom.carries_rollIm .., ?_⟩
  apply Hom.ext;intro t
  rw [Hom.comp_apply,Hom.comp_apply]
  exact (Hom.crop_proj _ _ (vy₂ z p x y A) t).symm
 vx_radix:=radix z
end Hem
end Casting
end EllipticRank
end NumberTheory
end OAI
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square
open NSA
open Housing
def StageData.like (a b:StageData):Prop :=
 a.k=b.k/\(pred (ad (ad (ad (ad start a.k) a.kit) b.k) b.kit) (λρ=>HEq ρ.1.1.2 ρ.2)) ∧
 a.K0=b.K0/\a.n=b.n/\a.bar=b.bar/\a.L=b.L/\a.primes=b.primes/\a.q=b.q
lemma StageData.qVk {a b} (h:StageData.like a b):a=b:=by
 rcases a with ⟨k,x,K0,n,bar,L,p,q⟩
 rcases b with ⟨l,y,K0',n',bar',L',p',q'⟩
 simp only [like] at h
 rcases h with ⟨rfl,h,rfl,rfl,rfl,rfl,rfl,rfl⟩
 have:x=y:=by (revert h;refine (askSt (adB1 (adB1 (adB1 start k) x) y) _).use ?_;rintro ⟨⟨⟨_,k⟩,x⟩,y⟩ h);exact eq_of_heq h
 subst y;rfl
lemma Soundstage.qVl {a b:Soundstage}
  (h:a.toStageData=b.toStageData):a=b:=by
 cases a;cases b;congr
lemma zMk {l} {a b:(fixed Env)} {u:(Transfer.Prog.readType ((_:PUnit.{1})×Env) (λρ=>Stock (ρ.2).d) (Transfer.Prog.push PUnit.{1} (λρ=>Env) (fixed Env) Transfer.Prog.empty a))} {v:(Transfer.Prog.readType ((_:PUnit.{1})×Env) (λρ=>Stock (ρ.2).d) (Transfer.Prog.push PUnit.{1} (λρ=>Env) (fixed Env) Transfer.Prog.empty b))}
  (h:Geo.Veto l a u) (e:a=b) (s:(pred (ad (ad (ad (ad start a) u) b) v) (λρ=>HEq ρ.1.1.2 ρ.2))):Geo.Veto l b v:=by
 subst b
 have:u=v:=by (revert s;refine (askSt (adB1 (adB1 (adB1 start a) u) v) _).use ?_;rintro ⟨⟨⟨_,a⟩,u⟩,v⟩ s);exact eq_of_heq s
 subst v;exact @h
open Pitch (bell)
variable [Spectrum.WAPI]
structure Scenery.Privileges (s:Scenery):Prop where
 score:Score s.theater.P s.K0
 house:Nonempty s.theater.House
structure Premises (s:Hy Scenery):Prop where
 size:StageLimits (snapshot s)
 pitch:Pitch.On (by refine (im (ad start s) _).pick ?_;exact (λρ=>ρ.2.dial))
 pad:(by refine (im (ad start s) _).pick ?_;exact (λρ=>ρ.2.pad))=zbJ
 privileges:(pred (ad start s) (λρ=>Scenery.Privileges ρ.2))
 veto:Geo.Veto bell (by refine (im (ad start s) _).pick ?_;exact (λρ=>ρ.2.dial.toEnv)) (by refine (im (ad start s) _).pick ?_;exact (λρ=>ρ.2.stock))
open NSA.Tiny NSA.Transfer NSA.ShelfModel in
set_option maxHeartbeats 900000 in
lemma ziI (geo:Geo.Goal) (host:Hospitality) {K0:ℝ} (uni:Uniform K0)
   (z:Soundstage) (cost:z.K0=std K0)
   (i:(pred (ad start z.k) (λ(ρ:(_:Unit)×StationField)=>∃ u:ρ.2.K,u^2 = -1))) :
   ∃ s,Premises s/\snapshot s=z.toStageData:=by
 obtain ⟨x,h⟩:=Pitch.start
 have can:Geo.Can bell (by refine (im (ad start x) _).pick ?_;exact (λρ=>ρ.2.toEnv)):=by
   rw [h.env]
   exact geo _ (Geo.large_Ej _ (by decide))
 obtain ⟨S,fits,veto⟩:=can
 suffices ∃ s:Hy Scenery,(snapshot s).like z.toStageData/\(by refine (im (ad start s) _).pick ?_;exact (λρ=>ρ.2.dial))=x ∧
     (by refine (im (ad start s) _).pick ?_;exact (λρ=>ρ.2.pad))=zbJ/\(pred (ad start s) (λρ=>Scenery.Privileges ρ.2))/\(pred (ad (ad (ad start x) S) s) (λ(ρ:(_:(ρ:(_:Unit)×Gate.Dial)×Stock ρ.2.d)×Scenery)=>HEq ρ.1.2 ρ.2.stock)) by
   obtain ⟨s,e,d,p,g,f⟩:=this
   have e':=StageData.qVk e
   refine ⟨s,⟨by rw [e'];exact z.size,d.symm ▸ h,p,g, ?_⟩,e'⟩
   have d':(by refine (im (ad start x) (fixed Env)).pick ?_;exact (λρ=>ρ.2.toEnv))=(by refine (im (ad start s) (fixed Env)).pick ?_;exact (λρ=>ρ.2.dial.toEnv)):=by
     (revert d;refine (askSt (adB1 (adB1 start x) s) _).use ?_;rintro ⟨⟨_,x⟩,s⟩ d);rw [d]
   refine @zMk _ _ _ _ _ (@veto) d' ?_
   (revert f;refine (askSt (adB1 (adB1 (adB1 start x) S) s) _).use ?_;rintro ⟨⟨⟨_,x⟩,S⟩,s⟩ f)
   exact f
 have nz:=zbY
 have lane:=z.lane_fit h
 unfold Soundstage.zbH at lane
 have pad:=Soundstage.pad_fit h
 have prime:=z.prime_fit h
 have depth:=z.depth_fit h
 have mem:=z.size.q_mem
 have fin:=z.fin
 have ne:=z.nonempty
 have n:(by refine (im (ad start x) _).pick ?_;exact (λρ=>ρ.2.n))=z.n:=h.n.trans z.size.n.symm
 simp only [StageData.like,snapshot]
 suffices H:∀ {j:NSA.ShelfModel.Stage} {Xx:Sample->Gate.Dial}
     {XS:∀ r,Stock (Xx r).d} {Xk:Sample->StationField} {Xkit:∀ r,Kit (Xk r).K}
     {Xc:Sample->ℝ} {Xn0:Sample->ℕ} {Xbar:Sample->ℝ} {XL:Sample->Type}
     {Xprimes:Sample->Finset Nat.Primes} {Xq:Sample->Nat.Primes} {Xpc:Sample->ℕ},
     NSA.Rep j x Xx->NSA.Rep j S XS->NSA.Rep j z.k Xk->NSA.Rep j z.kit Xkit →
     NSA.Rep j z.K0 Xc->NSA.Rep j z.n Xn0->NSA.Rep j z.bar Xbar->NSA.Rep j z.L XL →
     NSA.Rep j z.primes Xprimes->NSA.Rep j z.q Xq->NSA.Rep j zbJ Xpc →
     ∃ s:Hy Scenery,(snapshot s).like z.toStageData/\(by refine (im (ad start s) _).pick ?_;exact (λρ=>ρ.2.dial))=x ∧
     (by refine (im (ad start s) _).pick ?_;exact (λρ=>ρ.2.pad))=zbJ/\(pred (ad start s) (λρ=>Scenery.Privileges ρ.2))/\(pred (ad (ad (ad start x) S) s) (λ(ρ:(_:(ρ:(_:Unit)×Gate.Dial)×Stock ρ.2.d)×Scenery)=>HEq ρ.1.2 ρ.2.stock)) by
   let C4:=adB1 (adB1 (adB1 (adB1 start x) S) z.k) z.kit
   let C5:=extend C4 z.K0 constV
   let C6:=extend C5 z.n constV
   let C7:=extend C6 z.bar constV
   let C8:=extend C7 z.L constV
   let C9:=extend C8 z.primes (a:=λ _=>Finset Nat.Primes)
     ⟨λ{j _} _=>rep_hFinset (rep_std j Nat.Primes)⟩
   let C:=extend (extend C9 z.q constV) zbJ constV
   obtain ⟨j,M,w⟩:=C.ok
   have rx:=w.1.1.1.1.1.1.1.1.1.1.2
   have rS:=w.1.1.1.1.1.1.1.1.1.2
   have rk:=w.1.1.1.1.1.1.1.1.2
   have rkit:=w.1.1.1.1.1.1.1.2
   have rc:=w.1.1.1.1.1.1.2
   have rn0:=w.1.1.1.1.1.2
   have rbar:=w.1.1.1.1.2
   have rL:=w.1.1.1.2
   have rprimes:=w.1.1.2
   have rq:=w.1.2
   have rpc:=w.2
   exact H rx rS rk rkit rc rn0 rbar rL rprimes rq rpc
 intro j Xx XS Xk Xkit Xc Xn0 Xbar XL Xprimes Xq Xpc rx rS rk rkit rc rn0 rbar rL rprimes rq rpc
 have rEnv:NSA.Rep j (by refine (im (ad start x) (fixed Env)).pick ?_;exact (λ(ρ:(_:Unit)×Gate.Dial)=>ρ.2.toEnv)) (λr=>(Xx r).toEnv):=by
   exact zr (zm zk rx)
 have rSx:NSA.Rep j (by refine (im (ad start x) (fixed ℝ)).pick ?_;exact (λ(ρ:(_:Unit)×Gate.Dial)=>ρ.2.s)) (λr=>(Xx r).s):=by
   exact zr (zm zk rx)
 have rG:NSA.Rep j (by refine (im (ad start x) (fixed ℕ)).pick ?_;exact (λ(ρ:(_:Unit)×Gate.Dial)=>ρ.2.I.G)) (λr=>(Xx r).I.G):=by
   exact zr (zm zk rx)
 have rl:NSA.Rep j (by refine (im (ad start x) (fixed ℕ)).pick ?_;exact (λ(ρ:(_:Unit)×Gate.Dial)=>ρ.2.I.l)) (λr=>(Xx r).I.l):=by
   exact zr (zm zk rx)
 have rB:NSA.Rep j (by refine (im (ad start x) (fixed ℝ)).pick ?_;exact (λ(ρ:(_:Unit)×Gate.Dial)=>ρ.2.I.B)) (λr=>(Xx r).I.B):=by
   exact zr (zm zk rx)
 have rN:NSA.Rep j (by refine (im (ad start x) (fixed ℕ)).pick ?_;exact (λ(ρ:(_:Unit)×Gate.Dial)=>ρ.2.n)) (λr=>(Xx r).n):=by
   exact zr (zm zk rx)
 have rCost:NSA.Rep j (Soundstage.zbH z)
     (λr=>(Nat.card (Fin (Xpc r)×(XL r)×Arch (Xk r).K):ℝ)):=by
   unfold Soundstage.zbH
   exact zr (zm (zm (zm zk rpc) rL) rk)
 have ufits:Filter.Eventually (λr=>Housing.Fits (Xx r).toEnv (XS r)) (base j):=by
   refine (show Tr j _ _ from ?_).mp fits
   exact zq (zm (zm zk rEnv) rS)
 have ui:Filter.Eventually (λr=>∃ u:(Xk r).K,u^2 = -1) (base j):=by
   refine (show Tr j _ _ from ?_).mp i
   exact zq (zm zk rk)
 have ucost:Filter.Eventually (λr=>(Xc r)=K0) (base j):=by
   refine (show Tr j _ _ from ?_).mp cost
   exact rc.eq_iff (rep_std j K0)
 have unz:Filter.Eventually (λr=>(Xpc r)≠0) (base j):=by
   refine (show Tr j _ _ from ?_).mp nz
   exact zn (rpc.eq_iff (rep_std j (0:ℕ)))
 have ulane:Filter.Eventually (λr=>(Nat.card (Fin (Xpc r)×(XL r)×Arch (Xk r).K):ℝ)<=(Xx r).s⁻¹) (base j):=by
   refine (show Tr j _ _ from ?_).mp lane
   exact ple rCost (pii rSx)
 have upad:Filter.Eventually (λr=>(Xpc r)<=(Xx r).I.G) (base j):=by
   refine (show Tr j _ _ from ?_).mp pad
   exact ple rpc rG
 have uprime:Filter.Eventually (λr=>(Xprimes r).card<=(Xx r).I.l) (base j):=by
   refine (show Tr j _ _ from ?_).mp prime
   exact ple (HFinset.rep_card (rep_std j Nat.Primes) rprimes) rl
 have udepth:Filter.Eventually (λr=>0<=(Xbar r)/\2*(Xbar r)<=(Xx r).I.B) (base j):=by
   refine (show Tr j _ _ from ?_).mp depth
   exact za (ple (rep_std j (0:ℝ)) rbar) (ple (pm (rep_std j (2:ℝ)) rbar) rB)
 have umem:Filter.Eventually (λr=>(Xq r)∈(Xprimes r)) (base j):=by
   refine (show Tr j _ _ from ?_).mp mem
   exact HFinset.rep_mem (rep_std j Nat.Primes) rprimes rq
 have ufin:Filter.Eventually (λr=>Finite (XL r)) (base j):=by
   refine (show Tr j _ _ from ?_).mp fin.out
   exact rep_finite rL
 have une:Filter.Eventually (λr=>Nonempty (XL r)) (base j):=by
   refine (show Tr j _ _ from ?_).mp ne
   exact zj rL
 have un:Filter.Eventually (λr=>(Xx r).n=(Xn0 r)) (base j):=by
   refine (show Tr j _ _ from ?_).mp n
   exact rN.eq_iff rn0
 refine (tr_ex _ _ _
   (λr (y:Scenery) =>
     (y.toStationField=(Xk r)/\HEq y.kit (Xkit r)/\y.K0=(Xc r)/\y.dial.n=(Xn0 r)/\y.bar=(Xbar r) ∧
      y.L=(XL r)/\y.primes=(Xprimes r)/\y.q=(Xq r)) ∧
      y.dial=(Xx r)/\y.pad=(Xpc r)/\Scenery.Privileges y/\HEq (XS r) y.stock)
   (rep_std j Scenery) ?_).mpr ?_
 · intro s u Y hY
   have rsk:NSA.Rep u.stage (snapshot s).k (λr=>(Y r).toStationField):=by
     exact zr (zm zk hY)
   have rskit:NSA.Rep u.stage (snapshot s).kit (λr=>(Y r).kit):=by
     exact zr (zm zk hY)
   exact za (za (ze rsk (rk.reidx u))
     (za (zq (zm (zm (zm (zm zk rsk) rskit) (rk.reidx u)) (rkit.reidx u)))
       (za (ze (by exact zr (zm zk hY)) (rc.reidx u))
        (za (ze (by exact zr (zm zk hY)) (rn0.reidx u))
         (za (ze (by exact zr (zm zk hY)) (rbar.reidx u))
          (za (ze (by exact zt (zm zk hY)) (rL.reidx u))
           (za (ze (by exact zr (zm zk hY)) (rprimes.reidx u))
               (ze (by exact zr (zm zk hY)) (rq.reidx u)))))))))
     (za (ze (by exact zr (zm zk hY)) (rx.reidx u))
      (za (ze (by exact zr (zm zk hY)) (rpc.reidx u))
       (za (zq (zm zk hY))
         (zq (zm (zm (zm zk (rx.reidx u)) (rS.reidx u)) hY)))))
 filter_upwards [ufits,ui,ucost,unz,ulane,upad,uprime,udepth,umem,ufin,une,un]
   with r fits i cost nz lane pad prime depth mem fin ne n
 let x:=Xx r
 let S:=XS r
 let k:=Xk r
 let kit:=Xkit r
 let c:=Xc r
 let n0:=Xn0 r
 let bar:=Xbar r
 let L:=XL r
 let primes:=Xprimes r
 let q:=Xq r
 let zbJ:=Xpc r
 letI:Finite L:=fin
 letI:Nonempty L:=ne
 obtain ⟨H⟩:=host k.K i x.d
 let s:Scenery:={
   toStationField:=k
   kit:=kit
   L:=L
   primes:=primes
   q:=q
   q_mem:=mem
   pad:=zbJ
   pad_pos:=⟨nz⟩
   bar:=bar
   K0:=K0
   dial:=x
   stock:=S
   fits:=fits
   lane_fit:=lane
   pad_fit:=pad
   prime_fit:=prime
   depth_fit:=by exact_mod_cast depth
   scene:=H.scene
   costs:=H.costs
   desk:=H.desk
   chart:=H.chart }
 have priv:s.Privileges :=
   ⟨uni k.K i H,⟨H.estate,H.spirit⟩⟩
 exact ⟨s,⟨rfl,.rfl,cost.symm,n,rfl,rfl,rfl,rfl⟩,rfl,rfl,priv,.rfl⟩
end Casting
end OAI.NumberTheory.EllipticRank
end
end
noncomputable section
open OAI.NumberTheory.RankCircuits renaming NSA.Obj-> SB,HX.Hom-> WD,NSA.fixed-> ND,NSA.Legal-> LD,NSA.Scale-> TD,NSA.Testable-> ZF
namespace OAI.NumberTheory.RankCircuits
namespace HX.Dense.Polar
open RankCircuits.NSA Pin21 NSA Growth Obj Runner
variable{G:TD}{κ:Sig G}{C:HX G κ}{s:Obs G}{X Y Z:C.Obj}{I J:SB.{0}}[G.Small I][G.Small J]
def Fork {m:(ND ℕ)} (hm:G.Mod m) (U:X.Sub) (f:(WD X X))
  (child:HFin m->((WD X X))):Prop :=
 ∃ a b z:(WD X X),z.image U<=U/\f=a+z.comp b ∧
  ∀ i,child i=a+num (hval i) (mod_val i hm)•b ∧
   z.comp (child i)=(child i).comp z
def loss(U:X.Sub) (f:(WD X X)):=(f.image U).leak U
lemma legal_loss:LD (@loss G κ C):=by
 refine T4 λ _ _ u=>A4 λ _ r _ w=>A4 λ _ s _ h => ?_
 have x:=((u.reindex r).reindex s)
 have y:=w.reindex s
 exact((Sub.legal_leak.map x).app ((((Hom.legal_image.map x).app x).app h).app y)).app y
lemma pick [Flat X] {m:(ND ℕ)} {hm:G.Mod m} (mp:0 < m)
  {U:X.Sub} {f:(WD X X)} {child:HFin m->((WD X X))}
  (h:Fork hm U f child) (lc:LD child:=by exact J1 _):
  ∃ i,(G.res m - 1)*loss U f<=G.res m*loss U (child i):=by
 have:=W3 hm
 have:ZF (HFin m):=E2 G _
 have:Nonempty (HFin m):=by (revert mp;refine (ask (ad start m) _).use ?_;rintro ⟨_,m⟩ mp);exact ⟨⟨0,mp⟩⟩
 obtain ⟨a,b,z,hz,rfl,hc⟩:=h
 let t i:=Hom.scalar X (num (hval i) (mod_val i hm))
 have stable:∀ i W,(t i).image W<=W:=λ _ _ =>
  Hom.image_le_iff.mpr λ _=>smul_mem _
 have inj:∀ i j,i≠j->(t i - t j).Injective:=by
  intro i j h
  unfold t;rw [← Hom.scalar_sub]
  apply Flat.inj;rw [sub_ne_zero]
  intro e
  have eq:hval i=hval j:=hnatCast_inj.mp (HY Subtype.val e)
  apply h
  (revert eq;refine (ask (ad (ad (ad start m) i) j) _).use ?_;rintro ⟨⟨⟨_,m⟩,i⟩,j⟩ eq)
  exact Fin.ext eq
 have q:=Pencil.eval U U a b t stable inj child (λi=>(hc i).1) z 0 (by
  intro s _
  apply (Pencil.roughNoise U U child z z (λi=>(hc i).2) s).trans
  rw [Sub.leak_eq_zero.mpr hz,add_zero,mul_zero])
 rw [ZW,sub_zero] at q
 have lm:LD (λi=>loss U (child i)) :=
  T4 λ _ _ h=>(legal_loss.map (C4 X _)).app (C4 U _) |>.app (lc.map h)
 obtain ⟨i,hi⟩:=Legal.exists_max lm
 refine ⟨i,q.trans ?_⟩
 simpa only [dbg,loss,ZW] using
  dbZ lm (T4 λ _ _ _=>C4 (loss U (child i)) _) hi
lemma faster {R:Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {x y m M j j':R} (hj':0<=j') (hj:j'+1<=j) (hM:j<M) (hm:M < m)
  (hx:0<(M-j)*x) (h:(m-1)*x <= m*y):
  (M-j)*x<(M-j')*y:=by
 have xp:0<x:=pos_of_mul_pos_right hx (by linarith)
 have s:(M-j)*m<(M-j')*(m-1):=by
  linarith only [hm,hj',GX hj (show 0 <= m by linarith)]
 rw [← mul_lt_mul_iff_right₀ (show 0 < m by linarith)]
 linarith only [mul_lt_mul_of_pos_right s xp,
  MX h (show 0<=M-j' by linarith)]
end Polar
end Dense
end HX
end RankCircuits
end NumberTheory
end OAI
end
