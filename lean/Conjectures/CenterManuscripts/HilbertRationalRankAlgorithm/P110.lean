import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P108
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P109
/- SPDX-License-Identifier: Apache-2.0
Modified for this proof from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
CGandGameEngineLearner/goldbach-proofs@e1d01966a06688ad52742408695dc1c57c922722
and cadamcat/tate-shafarevich-finiteness-lean4@7f684fc5d47bc2c0db67b59a84d9485c237994bf.
https://www.apache.org/licenses/LICENSE-2.0 -/
section
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.NSA.Pin21
section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
section
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.NSA.Pin21
noncomputable section
open OAI.NumberTheory.RankCircuits.Growth
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Pas
open NSA HX Growth
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {X:C.Obj} {S:Obj.{0}}
def density [HIdx S] (c:Swatch S):(fixed ℝ) :=
 (by refine (im (ad (ad (ad start S) (idxFin (I:=S))) c) _).pick ?_;exact (λρ => @HDiv.hDiv ℝ ℝ ℝ _ (@Finset.sum ρ.1.1.2 ℝ _ (@Finset.univ ρ.1.1.2 ρ.1.2) (λs=>if ρ.2 s=true then 1 else 0)) (@Nat.cast ℝ _ (@Fintype.card ρ.1.1.2 ρ.1.2))))
private def dyeArr (c:Swatch S):Arr S (fixed ℝ):=by
 refine (im (ad (ad start S) c) _).pick ?_
 exact λt i=>if t.2 i then 1 else 0
private lemma dyeEval (c:Swatch S) (s:S) :
   dyeArr c s=if c s=std true then (1:fixed ℝ) else 0:=by
 split <;> rename_i h <;> revert h <;> refine (ask (ad (ad (ad start S) c) s) _).use ?_ <;>
   rintro ⟨⟨⟨_,S⟩,c⟩,s⟩ h
 · change c s=true at h
   change (if c s then (1:ℝ) else 0)=1
   simp [h]
 · change ¬c s=true at h
   change (if c s then (1:ℝ) else 0)=0
   simp [h]
open scoped BigOperators
lemma density_hexpect [HIdx S] [Nonempty S] (c:Swatch S) :
  hexpect (HDist.unif S) (λs=>if c s=std true then (1:(fixed ℝ)) else 0) =
   density c:=by
 rw [hexpect,heval_eq_eval _ (dyeArr c) (λi _=>dyeEval c i), <- packMean_eq]
 refine (ask (ad (ad (ad start S) (idxFin (I:=S))) c) _).use ?_
 rintro ⟨⟨⟨_,S⟩,fin⟩,c⟩
 letI:=fin
 classical
 change (if h:Finite S then
  (letI:=Fintype.ofFinite S;𝔼 i,if c i then (1:ℝ) else 0) else 0) =
   (∑ i,if c i then (1:ℝ) else 0)/Fintype.card S
 have hs:Finite S:=inferInstance
 rw [dif_pos hs,show @Fintype.ofFinite S hs=fin from Subsingleton.elim ..]
 exact Fintype.expect_eq_sum_div_card _
lemma density_rexpect_mul [Testable S] [HIdx S] [Nonempty S] (c:Swatch S) (x:G.R) :
  rexpect (HDist.unif S) (λs=>if c s=std true then x else 0) =
   x*G.res (density c):=by
 let y (s:S):=if c s=std true then (1:(fixed ℝ)) else 0
 let z (s:S):=if c s=std true then (1:G.R) else 0
 have ly:Legal y:=by
  change Legal (λi=>if c i=std true then (1:fixed ℝ) else 0)
  simp_rw [←dyeEval]
  exact (isInternal_arr _).legal
 have my (i):G.Mod (y i):=by
  unfold y
  split
  · exact G.mod_one
  · exact G.mod_zero
 have p:z=(λs=>G.res (y s)):=by funext s;unfold z y;split <;> simp
 have lz:Legal z:=by rw [p];exact Scale.legal_res_of_mod ly my
 have e:rexpect (HDist.unif S) z=G.res (density c):=by
  rw [p,rexpect,reval_res (G:=G) (HDist.measure (HDist.unif S)) (g:=y) ly my]
  exact congrArg _ (density_hexpect c)
 rw [← e,rexpect,rexpect, <- reval_mul (HDist.measure (HDist.unif S)) (f:=z) x lz]
 apply congrArg;funext s;unfold z;split <;> simp
lemma end_rank_zero:Hom.rank (0:X.End)=0:=by
 have h:Hom.range (0:X.End) = ⊥ := by
  apply Obj.Sub.ext;intro x;rw [Hom.mem_range];simp [eq_comm]
 rw [Hom.rank,h,Obj.Sub.dim_bot]
lemma end_rank_one:Hom.rank (1:X.End)=X.dim :=
 (1:X.Aut).injective.rank
namespace Board.Covers
variable [HIdx S] {b:Board S X} {ok} (h:b.Covers ok)
include h
lemma image_mask_le {P:zMat S} (hp:ok P)
  {c d:Swatch S} (hf:Fits P c d) :
  (b.seat P).image (b.mask c).range<=(b.mask d).range:=by
 rw [Hom.image_le_iff]
 intro x hx
 obtain ⟨y,rfl⟩:=Hom.mem_range.mp hx
 rw [← Hom.mul_apply,h.slide_mask hp hf,Hom.mul_apply]
 exact Hom.apply_mem_range ..
lemma rank_mask [Testable S] [Nonempty S] (hl:G.Mod (hlog (hcard S))) (c:Swatch S) :
  (b.mask c).rank=X.dim*G.res (density c):=by
 have t:=h.pack_sub hl (U:=λc=>(b.mask c).range) (legal_fun λJ _ hc=>Plot.app (Plot.app (Plot.app (Hom.legal_range J) (legal_auto X J)) (legal_auto X J)) (b.legal_mask.map hc))
  (λ _ _ _ hp=>h.image_mask_le (h.cheap (by rw [hp];(exact Grow.zero _)))) c
 rw [Hom.rank,t, <- density_rexpect_mul]
 apply congrArg;funext s
 rw [← Hom.rank]
 obtain e|e:c s=std true\/c s=std false:=by (refine (ask (ad start (c s)) _).use ?_;rintro ⟨_,x⟩);cases x <;> simp
 · rw [ite_eq_left e,e,h.mask_true,end_rank_one]
 · rw [e,ite_eq_right (by (refine (ask start _).use ?_;intro _);change (false:Bool)≠true;decide),h.mask_false,end_rank_zero]
end Board.Covers
end OAI.NumberTheory.RankCircuits.Pas
end
end
end
end
end
noncomputable section
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA
open Pin21
namespace OAI.NumberTheory.EllipticRank.Low
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
variable {G:Scale} {K:Sig G} {C:HX G K}
lemma Cold.qvY (q:Cold C) {P:Probe} {d:P->(fixed ℝ)} {A:P->K.Wire}
  (hd:Legal d) (hA:Legal A) (ok:∀ p,0<=d p/\(Grow 2 (d p) q.A)) :
  Nonempty (Drawer q.toCompiler d A):=by
 obtain ⟨c⟩:=q.catalog hd.internal hA ok
 obtain ⟨_,b,_⟩:=c.cover (λp=>p) _ IsInternal.id
  ((q.bot hA).relax (λp=>(ok p).1))
 exact ⟨{
  T:=ISections c.code
  ne:=⟨b.code⟩
  zone:=λp t=>c.zone p (c.intern.sec t p)
  fast:=λg _ hg ht=>c.fast g _ hg (zaR _ hg ht)
  cover:=λg Z hg hZ=>by
   obtain ⟨x,hx,e⟩:=c.cover g Z hg hZ
   obtain ⟨t,w⟩:=qAB c.intern b.code hg hx
   exact ⟨t,isInternal_arr _,λi=>by rw [w];exact e i⟩
  }⟩
structure PairDrawer (q:Compiler C) {P:Probe} {J:Obj.{0}}
  (d:J->(fixed ℝ)) (A:P->K.Wire) where
 T:Obj.{3}
 ne:Nonempty T
 zone:∀ p,J->T->C.Zone (A p)
 fast {I:Obj.{3}} (g:I->P) (j:I->J) (k:I->T) :
  IsInternal g->IsInternal j->IsInternal k →
  q.Fast (λi=>d (j i)) (λi=>zone (g i) (j i) (k i))
 cover {I:Obj.{3}} (g:I->P) (j:I->J) :
  IsInternal g->IsInternal j -> ∀ Z:∀ i,C.Zone (A (g i)),
  q.Fast (λi=>d (j i)) Z →
  ∃ k:I->T,IsInternal k /\ ∀ i,zone (g i) (j i) (k i)=Z i
lemma zcp {I P J:Obj} (R:(I->P)->(I->J)->Prop)
  {g:I->P} {j:I->J} (hg:IsInternal g) (hj:IsInternal j)
  (h:∀ f:(Arr I (((ProdObj P J)))),R (λi=>ifst (f i)) (λi=>isnd (f i))) :
  R g j:=by
 obtain ⟨g,rfl⟩:=hg;obtain ⟨j,rfl⟩:=hj
 obtain ⟨f,e⟩:IsInternal (λi=>ipair (g i) (j i)):=by
  apply Boxed.internal
  unfold ipair
  exact RichMeta.boxed_read _ _ _ (RichMeta.internal_push _ _
   (RichMeta.internal_push _ _ (isInternal_const _ _) (isInternal_arr g).boxed)
   (isInternal_arr j).boxed)
 specialize h f
 rw [← e] at h
 simpa only [ifst_ipair,isnd_ipair] using h
lemma Cold.zcl (q:Cold C) {P:Probe} {J:Obj.{0}} [Testable J]
   {d:J->(fixed ℝ)} {A:P->K.Wire}
   (hd:Legal d) (hA:Legal A) (ok:∀ j,0<=d j/\(Grow 2 (d j) q.A)) :
   Nonempty (PairDrawer q.toCompiler d A):=by
 obtain ⟨c⟩:=q.qvY (P:=⟨(ProdObj P J),inferInstance⟩)
   (d:=λx=>d (isnd x)) (A:=λx=>A (ifst x))
   (by exact λI=>plot_fun λJ_1 r x a=>Plot.app (hd J_1) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto (Transfer.Prog.push ((_:PUnit.{1})×Type 3) (λρ=>Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (λρ=>Type 3) (GermKit.U.standard (Type 3)) Transfer.Prog.empty ↑P) J) J_1) ‹Plot x›))) (by exact λI=>plot_fun λJ_1 r x a=>Plot.app (hA J_1) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto (Transfer.Prog.push ((_:PUnit.{1})×Type 3) (λρ=>Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (λρ=>Type 3) (GermKit.U.standard (Type 3)) Transfer.Prog.empty ↑P) J) J_1) ‹Plot x›))) (λ _=>ok _)
 let X (p:P):=c.T->C.Zone (A p)
 let z:∀ p,J->X p:=λp j =>
   cast (congrArg X (ifst_ipair p j)) (c.zone (ipair p j))
 have e (v:(ProdObj P J)):z (ifst v) (isnd v)=c.zone v:=by
   apply eq_of_heq
   unfold z
   refine (cast_heq _ _).trans ?_
   rw [ipair_eta]
 refine ⟨⟨_,c.ne,z,?_,?_⟩⟩
 · intro I g j k hg hj hk
   refine zcp (λg j=>q.Fast (λi=>d (j i)) (λi=>z (g i) (j i) (k i)))
    hg hj (λf => ?_)
   simp only [e];exact c.fast f k (isInternal_arr _) hk
 · intro I g j hg hj
   refine zcp (λg j=>∀ U:∀ i,C.Zone (A (g i)),q.Fast (λi=>d (j i)) U →
    ∃ k,IsInternal k /\ ∀ i,z (g i) (j i) (k i)=U i) hg hj (λf U => ?_)
   simp only [e]
   exact c.cover f U (isInternal_arr _)
end Low
end EllipticRank
end NumberTheory
end OAI
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open OAI.NumberTheory.RankCircuits.NSA
namespace OAI.NumberTheory.EllipticRank.Low
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
local instance rinst12b4d76e:rankInstanceType (@topSmall) := @topSmall
variable {r:Reel} {h:Hall r} {a b c:r.sig.Wire}
open Obj Cable
def Rush (q:Compiler h.B) (d:h.J->(fixed ℝ))
  {I:NSA.Obj.{3}} {A:I -> r.sig.Wire} (U:∀ i,Film h (A i)):Prop :=
 ∀ ⦃K:NSA.Obj.{3}⦄ (u:K->I),IsInternal u →
  ∀ j:K->h.J,IsInternal j →
   q.Fast (λk=>d (j k)) (λk=>(U (u k)).frame (j k))
namespace Rush
variable {q:Compiler h.B} {d e:h.J->(fixed ℝ)}
variable {I:NSA.Obj.{3}}
section
variable {A:I -> r.sig.Wire} {U:∀ i,Film h (A i)}
lemma pull (hU:Rush q d U) {K:NSA.Obj.{3}} (u:K->I) (hu:IsInternal u) :
  Rush q d (λk=>U (u k)) :=
 λ _ _ hv=>hU _ (hu.comp hv)
lemma relax (hU:Rush q d U) (le:∀ j,d j<=e j):Rush q e U :=
 λ _ u hu j hj=>(hU u hu j hj).relax (λ _=>le _)
lemma zlJ (hU:Rush q d U) (hA:Legal A):Legal U:=by
 suffices Legal (λi j=>(U i).still j) from
  legal_fun λK u hu=>this.map hu
 refine legal_fun λ _ bX0 bH0=>plot_fun λK bR1 j hj => ?_;let u:=λj=>bX0 (bR1 j);have hu:Plot u:=(bH0.reindex bR1)
 exact plot_iff_legal.mpr ((hU u hu.internal j hj.internal).legal (by exact ((legal_core K).app (hA.map hu)).asLegal))
end
variable {P:Probe} (g:I->P)
section
variable (A B:P -> r.sig.Wire) {U:∀ i,Film h (A (g i))}
lemma product {V:∀ i,Film h (B (g i))}
   (hU:Rush q d U) (hV:Rush q d V)
   (hg:IsInternal g) (hA:Legal A:=by assumption) (hB:Legal B:=by assumption) :
   Rush q (λj=>d j+4) (λi=>(U i).prod (V i)):=by
 intro K u hu j hj
 simp only [Film.frame_prod]
 dsimp only [core_prod]
 exact (hU u hu j hj).product (ha:=by exact λI=>plot_fun λJ r_1 x a=>Plot.app (legal_core J) (Plot.app (hA J) ‹Plot x›)) (hb:=by exact λI=>plot_fun λJ r_1 x a=>Plot.app (legal_core J) (Plot.app (hB J) ‹Plot x›))
   (λk=>g (u k))
   (λp=>core (A p)) (λp=>core (B p)) (hV u hu j hj) (hg.comp hu)
set_option synthInstance.maxSize 2048 in
lemma io (f:∀ p,r.sig.Arr (A p) (B p))
   (hU:Rush q d U) (low:Rush q d (λp=>(⊥ : Film h (B p))))
   (hg:IsInternal g) (hA:Legal A:=by assumption) (hB:Legal B:=by assumption)
   (hf:Legal f:=by assumption) :
   Rush q (λj=>d j+12) (λi=>(U i).image (f (g i))) ∧
   Rush q (λj=>d j+12) (λi=>(U i).ker (f (g i))):=by
 constructor
 · intro K u hu j hj
   simp only [Film.frame_image]
   have n:=(hU u hu j hj).image (ha:=by exact λI=>plot_fun λJ r_1 x a=>Plot.app (legal_core J) (Plot.app (hA J) ‹Plot x›)) (hb:=by exact λI=>plot_fun λJ r_1 x a=>Plot.app (legal_core J) (Plot.app (hB J) ‹Plot x›))
     (hf:=by exact λI=>plot_fun λJ r_1 x a=>Plot.app (Plot.app (Plot.app (legal_up J) (Plot.app (hA J) ‹Plot x›)) (Plot.app (hB J) ‹Plot x›)) (Plot.app (hf J) ‹Plot x›)) _ (λp=>core (A p)) (λp=>core (B p))
     (λp=>up (f p)) (hg.comp hu)
   exact (n.sup (ha:=by exact λI=>plot_fun λJ r_1 x a=>Plot.app (legal_core J) (Plot.app (hB J) ‹Plot x›)) _ (λp=>core (B p))
     ((low _ (hg.comp hu) j hj).relax (by intro;linarith))
     (hg.comp hu)).relax (by intro;linarith)
 · intro K u hu j hj
   simp only [Film.frame_ker]
   exact (hU u hu j hj).whereIn (ha:=by exact λI=>plot_fun λJ r_1 x a=>Plot.app (legal_core J) (Plot.app (hA J) ‹Plot x›)) (hb:=by exact λI=>plot_fun λJ r_1 x a=>Plot.app (legal_core J) (Plot.app (hB J) ‹Plot x›))
     (hf:=by exact λI=>plot_fun λJ r_1 x a=>Plot.app (Plot.app (Plot.app (legal_up J) (Plot.app (hA J) ‹Plot x›)) (Plot.app (hB J) ‹Plot x›)) (Plot.app (hf J) ‹Plot x›)) _ (λp=>core (A p)) (λp=>core (B p))
     (λp=>up (f p)) (low _ (hg.comp hu) j hj) (hg.comp hu)
end
lemma montage (A:P -> r.sig.Wire) {U:∀ i,Film h (A (g i))}
   (hU:Rush q d U) (hg:IsInternal g)
   (D:(fixed ℝ)) (pos:0<=D) (le:∀ j,d j<=D) (hA:Legal A:=by assumption) :
   q.Fast (λ _=>D+4) (λi=>(U i).montage.zone):=by
 simp only [Film.montage_zone]
 exact q.fast_pi (hD:=by exact λI=>plot_fun λJ r_1 x a=>legal_auto h.J J) (hA:=by exact λI=>plot_fun λJ r_1 x a=>plot_fun λJ_1 r_2 x_1 a=>Plot.app (legal_core J_1) (Plot.app (hA J_1) (Plot.app
   (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r_2 J_1) (plot_id J_1))))) g (λp (_:h.J)=>core (A p)) _ (λ _=>pos)
   (λu hu j hj=>(hU u hu j hj.internal).relax (λ _=>le _)) hg
lemma pi {D:P->NSA.Obj.{0}} [∀ p,r.L.Small (D p)] (A:∀ p,D p -> r.sig.Wire)
   (U:∀ i k,Film h (A (g i) k))
   (hU:∀ {K:NSA.Obj.{3}} (u:K->I),IsInternal u →
    ∀ k:∀ x,D (g (u x)),Boxed k->Rush q d (λx=>U (u x) (k x)))
   (leg:∀ i,Legal (U i))
   (pos:∀ j,0<=d j)
   (hg:IsInternal g) (hD:Legal D:=by assumption) (hA:Legal A:=by assumption) :
   Rush q (λj=>d j+4) (λi=>Film.pi (U i)):=by
 intro K u hu j hj
 have a (i):Legal (A (g i)):=by exact λI=>Plot.app (hA I) (legal_auto (g i) I)
 simp only [Film.frame_pi (a _) (leg _)]
 dsimp only [core_pi]
 refine q.fast_pi (hD:=by exact λI=>hD I) (hA:=by exact λI=>plot_fun λJ r_1 x a=>plot_fun λJ_1 r_2 x_1 a=>Plot.app (legal_core J_1) (Plot.app (Plot.app (hA J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app
   (legal_ieval_const r_2 J_1) (plot_id J_1)))) ‹Plot x_1›)) _ (λp k=>core (A p k)) _ (λ _=>pos _) ?_ (hg.comp hu)
 intro M v hv k hk
 exact hU _ (hu.comp hv) k hk (λi=>i) IsInternal.id _ (hj.comp hv)
lemma split {A:I -> r.sig.Wire} {U:∀ i,Film h (A i)}
  (p p':IPred I) (cp:∀ i,i∈p'↔i∉p)
  (l:Rush q d (λx:ISub p=>U (ival x)))
  (rgt:Rush q d (λx:ISub p'=>U (ival x))) :
  Rush q d U:=by
 intro K u hu j hj
 obtain ⟨u,rfl⟩:=hu
 have half (p:IPred I) (l:Rush q d (λx:ISub p=>U (ival x))) :
   q.Fast (λx:ISub (icomp p u)=>d (j (ival x)))
    (λx=>(U (u (ival x))).frame (j (ival x))):=by
  obtain ⟨v,hv⟩:∃ v:(Arr (ISub (icomp p u)) (ISub p)),
    ∀ x,ival (v x)=u (ival x):=by
   (refine (askSt (adB1 (adB1 (adB1 (adB1 start K) I) p) u) _).use ?_;rintro ⟨⟨⟨⟨_,K⟩,I⟩,p⟩,u⟩);exact ⟨λx=>⟨u x.val,x.property⟩,λ _=>rfl⟩
  let Goal (i:ISub (icomp p u)->I):=q.Fast (λx=>d (j (ival x)))
   (λx=>(U (i x)).frame (j (ival x)))
  change Goal _
  rw [← funext hv]
  have hi:IsInternal (λx:ISub (icomp p u)=>ival x):=by
   apply Boxed.internal
   unfold ival
   exact RichMeta.boxed_read _ _ _
    (RichMeta.internal_push _ _ (isInternal_const _ _) IsInternal.id.boxed)
  exact l _ (isInternal_arr v) _ (hj.comp hi)
 exact q.split (icomp p u) (icomp p' u)
  (by (revert cp;refine (askSt (adB1 (adB1 (adB1 (adB1 (adB1 start I) p') p) K) u) _).use ?_;rintro ⟨⟨⟨⟨⟨_,I⟩,p'⟩,p⟩,K⟩,u⟩ cp);exact λ _=>cp _) (half _ l) (half _ rgt)
end Rush
end Low
end OAI.NumberTheory.EllipticRank
end
end
noncomputable section
open OAI.NumberTheory.RankCircuits renaming NSA.Obj.El-> UB,NSA.Obj-> SB,NSA.Pin21.ask-> AB,NSA.fixed-> ND,NSA.Legal-> LD,NSA.Scale-> TD,NSA.Testable-> ZF
namespace OAI.NumberTheory
section
open RankCircuits.NSA.Plot renaming reindex->qi
open RankCircuits.NSA.Plot renaming app->qa
open RankCircuits.NSA renaming plot_fun->qf
open RankCircuits.NSA.Transfer.Prog renaming plot_read->qr
open RankCircuits.NSA.Transfer.Prog renaming plot_push->qs
open RankCircuits.NSA.Transfer.Prog renaming empty->qe
open RankCircuits.NSA renaming legal_auto->ql
open RankCircuits.NSA renaming plot_proof->qp
open RankCircuits.NSA.Pin21
section
open RankCircuits.NSA Pin21
namespace EllipticRank.PlateBuild
open RankCircuits NSA Growth Engine HX Little Scale
variable{D G:TD}{kx:Sig G}{C:HX G kx}{h:D<=G}{X:C.Obj}(p:Plate h X){k:Tag letters}{a:Target letters}{I J K:SB.{0}}
def dot(v:Coef k (tgt I)) (i:I):(ND ℤ):=(by refine(im (ad (ad (ad (ad start k) I) v) i) _).pick ?_;exact(λρ=>ρ.1.2 ρ.2))
lemma RM {v w:Coef k (tgt I)} (e:∀ i,dot v i=dot w i):v=w:=by
 (revert e;refine(AB (ad (ad (ad (ad start I) k) v) w) _).use ?_;rintro⟨⟨⟨⟨_,I⟩,k⟩,v⟩,w⟩ e);exact funext e
@[simp] lemma qvE(i:I):dot (k:=k) 0 i=0:=by (refine(AB (ad (ad (ad start k) I) i) _).use ?_;rintro⟨⟨⟨_,k⟩,I⟩,i⟩);rfl
@[simp] lemma qvB (v w:Coef k (tgt I)) (i) :
 dot (v+w) i=dot v i+dot w i:=by (refine(AB (ad (ad (ad (ad (ad start k) I) v) w) i) _).use ?_;rintro⟨⟨⟨⟨⟨_,k⟩,I⟩,v⟩,w⟩,i⟩);rfl
@[simp] lemma qvC (v:Coef k (tgt I)) (i) :
 dot (-v) i = -dot v i:=by (refine(AB (ad (ad (ad (ad start k) I) v) i) _).use ?_;rintro⟨⟨⟨⟨_,k⟩,I⟩,v⟩,i⟩);rfl
@[simp] lemma qvD (v w:Coef k (tgt I)) (i) :
 dot (v-w) i=dot v i - dot w i:=by (refine(AB (ad (ad (ad (ad (ad start k) I) v) w) i) _).use ?_;rintro⟨⟨⟨⟨⟨_,k⟩,I⟩,v⟩,w⟩,i⟩);rfl
open NSA.Transfer NSA.Transfer.Prog
def zEx (v:Coef k a) (x:ND ℤ) :=
 readProp ((_:(ρ:(_:(_:Unit)×Type)×qCx.Tag)×(ρ.1.2->ℤ))×ℤ)
  (λρ=>∃ i,ρ.1.2 i=ρ.2)
  (Prog.push _ (λ _=>ℤ) _ (Prog.push _ (λρ=>ρ.1.2->ℤ) _
   (Prog.push _ (λ _=>qCx.Tag) _ (Prog.push _ (λ _=>Type) _ Prog.empty a) k) v) x)
lemma zEw(v:Coef k (tgt I)) (x):zEx v x ↔ ∃ i,dot v i=x:=by (refine(AB (ad (ad (ad (ad start I) k) v) x) _).use ?_;rintro⟨⟨⟨⟨_,I⟩,k⟩,v⟩,x⟩);rfl
def Small(D:TD) (v:Coef k a):=∀ x,zEx v x->x∈D.intRing
lemma z9 {v:Coef k (tgt I)}:Small D v ↔ ∀ i,dot v i∈D.intRing:=by
 simp[Small,zEw]
def qKO (D:TD) (k:Tag letters) (a:Target letters) :
   AddSubgroup (Coef k a):={
 carrier:={v | Small D v}
 zero_mem':=by
   obtain ⟨I,rfl⟩:=zHm a
   exact z9.mpr (by simp)
 , add_mem':=by
   obtain ⟨I,rfl⟩:=zHm a
   intro v w h g
   exact z9.mpr λi=>by rw [qvB];exact add_mem (z9.mp h i) (z9.mp g i)
 neg_mem':=by
   obtain ⟨I,rfl⟩:=zHm a
   intro v h
   exact z9.mpr λi=>by rw[qvC];exact neg_mem (z9.mp h i)
}
private lemma qJW {A B:Type} (S:Finset A) (f:A->B->ℤ) (y:B) :
  (((∑ i∈S,f i) y:ℤ):ℝ)=(FMeasure.count S).eval (λi=>(f i y:ℝ)):=by
 rw[Finset.sum_apply,Int.cast_sum,ddO]
private lemma qJL (k:Tag letters) (J:SB.{0}) (j:J) :
  LD (λv:Coef k (tgt J)=>dot v j):=by
 refine T4 λT x h => ?_
 exact plot_read ((ρ:(ρ:(_:(_:Unit)×qCx.Tag)×Type)×(ρ.2->ℤ))×ρ.1.2)
  (λ _=>ℤ) (λρ=>ρ.1.2 ρ.2)
  (plot_push _ _ (plot_push _ _ (C4
   (Prog.push ((_:Unit)×qCx.Tag) (λ _=>Type) (ND Type)
    (Prog.push Unit (λ _=>qCx.Tag) (tags letters) Prog.empty k) J) T) h) (C4 j T))
private lemma tO (v:Coef k (tgt J)):LD (λj:J=>dot v j):=by
 refine T4 λT x h => ?_
 apply plot_read
 apply plot_push
 · exact C4 _ _
 ·exact h
open NSA.ShelfModel
private lemma zFW (j:ShelfModel.Stage):Rep j (tags letters) (λ _=>qCx.Tag) :=
 rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (rep_std j qCx))
private lemma FL {j:ShelfModel.Stage} {A:Sample->Type} (h:Rep j I A) :
  Rep j (tgt I) A :=
 rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h)
private lemma Bb {j:ShelfModel.Stage} {s:AlphabetH} {S:Sample->Alphabet}
  (hs:Rep j s S) {k:Tag s} {K:∀ i,(S i).Tag} (hk:Rep j k K)
  {a:Target s} {A:∀ i,(S i).Target} (ha:Rep j a A) :
  Rep j (coefs k a) (λi=>(S i).Coef (K i) (A i)) :=
 rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _
  (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty hs) hk) ha)
private lemma eT {j:ShelfModel.Stage} {K:Sample-> qCx.Tag} (hk:Rep j k K)
  {A:Sample->Type} (h:Rep j I A) {z:Coef k (tgt I)}
  {Z:∀ i,A i->ℤ} (hz:Rep j z Z)
  {x:I} {X:∀ i,A i} (hx:Rep j x X) :
  Rep j (dot z x) (λi=>Z i (X i)) :=
 rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
  (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
   (models_push _ _ _ _ _ _ _ models_empty hk) h) hz) hx)
private lemma zE8 {j:ShelfModel.Stage} {s:AlphabetH} {P:Sample->Alphabet}
  (hp:Rep j s P) {k:Tag s} {K:∀ i,(P i).Tag} (hk:Rep j k K)
  {A:Sample->Type} (hi:Rep j I A)
  {a:Target s} {B:∀ i,(P i).Target} (hj:Rep j a B)
  {S:HFinset I} {T:∀ i,Finset (A i)} (hs:Rep j S T)
  {v:Arr I (coefs k a)} {V:∀ i,A i->(P i).Coef (K i) (B i)} (hv:Rep j v V) :
  Rep j (Coef.sum S v) (λi => ∑ l∈T i,V i l) :=
 rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
  (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
   (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty hi) hp) hk) hj) hs) hv)
open scoped Classical
set_option maxHeartbeats 520000 in
lemma small_sum [D.Small I] (S:HFinset I) (v:(Arr I (coefs k a)))
  (hv:∀ i,Small D (v i)):Small D (Coef.sum S v):=by
 obtain ⟨J,rfl⟩:=zHm a
 apply z9.mpr;intro j
 change D.Mod _
 have:=D.small_hFinite I
 have e:(dot (Coef.sum S v) j:(ND ℝ)) =
   hsumOn S (λi=>(dot (v i) j:(ND ℝ))):=by
  obtain ⟨u,A,B,hi,hj⟩:=pair_rep_hy I J
  obtain ⟨r0,x,hk⟩:=(zFW u).exists_rep k
  obtain ⟨r1,s,hs⟩:=(rep_hFinset (hi.reidx r0)).exists_rep S
  obtain ⟨r2,y,hy⟩:=((hj.reidx r0).reidx r1).exists_rep j
  have i0:=((hi.reidx r0).reidx r1).reidx r2
  have j0:=((hj.reidx r0).reidx r1).reidx r2
  have k0:=(hk.reidx r1).reidx r2
  obtain ⟨r3,f,hv⟩:=(TQ i0 (Bb (rep_std _ qCx) k0 (FL j0))).exists_rep v
  have i1:=i0.reidx r3
  have j1:=j0.reidx r3
  have k1:=k0.reidx r3
  have hs1:=(hs.reidx r2).reidx r3
  have y1:=hy.reidx r3
  have d:=phint (α:=ℝ) (eT k1 j1 (zE8 (rep_std _ qCx) k1 i1 (FL j1) hs1 hv) y1)
  have c:=rep_heval i1 (HMeasure.rep_count i1 hs1)
   (λi=>(dot (v i) j:ND ℝ)) (λa l=>(f a l (y (r3 a)):ℝ))
   (λi r z e=>phint (α:=ℝ) (eT (k1.reidx r) (j1.reidx r)
    (P8 (i1.reidx r) ((Bb (rep_std _ qCx) k1 (FL j1)).reidx r) (hv.reidx r) e) (y1.reidx r)))
  apply (d.eq_iff c).mpr
  refine Filter.Eventually.of_forall λa => ?_
  exact qJW _ (f a) (y (r3 a))
 have:=D.count_slim S
 have ld:LD (λi=>(dot (v i) j:ND ℝ)):=by
  refine T4 λT x l => ?_
  exact U2 (λn:ℤ=>(n:ℝ)) ((qJL k J j).map ((G4 v).map l))
 rw [e];refine heval_mod _ ld (λi _ => ?_)
 exact z9.mp (hv i) j
def budget:Budget D letters where
 source _:=True
 sense:=Valid p
 pool:=qKO D
 closed:=small_sum
def mv {I J:Type} (A:I->J->ℤ):(J->ℤ) →+ (I->ℤ) :=
 if h:Finite J then
  letI:=h;letI:=Fintype.ofFinite J
  { toFun:=λv i => ∑ j,A i j*v j
    map_zero':=by ext;simp
    map_add':=by intros;ext;simp [MV,Finset.sum_add_distrib] }
 else 0
def Hh (A:(Arr I ((Arr J (ND ℤ))))):WireMap (tgt J) (tgt I) :=
 (by refine(im (ad (ad (ad start I) J) A) _).pick ?_;exact(λρ x=>mv ρ.2))
def route[D.Small I] [D.Small J] (A:D.MatZ I J):=Hh A.raw
lemma legal_route:LD (@route D):=by
 refine T4 λ _ _ hI=>A4 λ _ r _ hJ=>A4 λ _ s _ _ =>
  A4 λ _ t _ _=>A4 λP u _ hA => ?_
 exact plot_read ((ρ:(_:(_:Unit)×Type)×Type)×(ρ.1.2->ρ.2->ℤ)) (λρ=>qCx.Tag->(ρ.1.2->ℤ) →+ (ρ.1.1.2->ℤ)) (λρ _=>mv ρ.2) (plot_push _ _
  (plot_push _ _ (plot_push _ _ (C4 Prog.empty P)
   ((((hI.reindex r).reindex s).reindex t).reindex u)) (((hJ.reindex s).reindex t).reindex u)) hA)
private lemma qVu {j:ShelfModel.Stage} {P Q:Sample->Type}
  (hi:Rep j I P) (hj:Rep j J Q)
  {A:Arr I (Arr J (ND ℤ))} {M:∀ r,P r->Q r->ℤ} (ha:Rep j A M) :
  Rep j (Hh A) (λi (_:qCx.Tag)=>mv (M i)) :=
 rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
  (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty hi) hj) ha)
private lemma qYl {j:ShelfModel.Stage}
  {s:AlphabetH} {S:Sample->Alphabet} (hs:Rep j s S)
  {k:Tag s} {K:∀ i,(S i).Tag} (hk:Rep j k K)
  {a:Target s} {A:∀ i,(S i).Target} (ha:Rep j a A)
  {b:Target s} {B:∀ i,(S i).Target} (hb:Rep j b B)
  {w:WireMap a b} {W:∀ i,(S i).WireMap (A i) (B i)} (hw:Rep j w W)
  {c:Coef k a} {C:∀ i,(S i).Coef (K i) (A i)} (hc:Rep j c C) :
  Rep j (w.mapCoef c) (λi=>W i (K i) (C i)) :=
 rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
  (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
   (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty hs) hk) ha) hb) hw) hc)
lemma bP [HFinite J] (A:(Arr I ((Arr J (ND ℤ))))) (v:Coef k (tgt J)) (i) :
  (dot ((Hh A).mapCoef v) i:(ND ℝ)) =
   hsum (λj=>(A i j:(ND ℝ))*(dot v j:(ND ℝ))):=by
 obtain ⟨u,P,Q,hi,hj⟩:=pair_rep_hy I J
 obtain ⟨r0,x,hk⟩:=(zFW u).exists_rep k
 obtain ⟨r1,z,hz⟩:=(hi.reidx r0).exists_rep i
 have i0:=(hi.reidx r0).reidx r1
 have j0:=(hj.reidx r0).reidx r1
 have k0:=hk.reidx r1
 obtain ⟨r2,y,hy⟩:=(Bb (rep_std _ qCx) k0 (FL j0)).exists_rep v
 obtain ⟨r3,M,ha⟩:=(TQ (i0.reidx r2) (TQ (j0.reidx r2) (rep_std _ ℤ))).exists_rep A
 have j1:=(j0.reidx r2).reidx r3
 obtain ⟨r4,_,hf⟩:=reindex_of_eventually ((rep_finite j1).mp (Fact.out:IsHFinite J))
 have i2:=((i0.reidx r2).reidx r3).reidx r4
 have j2:=j1.reidx r4
 have k2:=((k0.reidx r2).reidx r3).reidx r4
 have z2:=((hz.reidx r2).reidx r3).reidx r4
 have y2:=(hy.reidx r3).reidx r4
 have a2:=ha.reidx r4
 have d:=phint (α:=ℝ) (eT k2 i2 (qYl (rep_std _ qCx) k2
  (FL j2) (FL i2) (qVu i2 j2 a2) y2) z2)
 have ca:=P8 i2 (TQ j2 (rep_std _ ℤ)) a2 z2
 have c:=rep_heval j2 (HMeasure.rep_count j2 (HFinset.rep_allS j2 Fact.out hf))
  (λl=>(A i l:ND ℝ)*(dot v l:ND ℝ))
  (λt l=>(M (r4 t) (z (r2 (r3 (r4 t)))) l:ℝ)*(y (r3 (r4 t)) l:ℝ))
  (λl r t e=>pm (phint (α:=ℝ) (P8 (j2.reidx r) (rep_std _ ℤ) (ca.reidx r) e))
   (phint (α:=ℝ) (eT (k2.reidx r) (j2.reidx r) (y2.reidx r) e)))
 apply (d.eq_iff c).mpr
 refine Filter.Eventually.of_forall λt => ?_
 letI:=hf t
 letI:=Fintype.ofFinite (Q (r0 (r1 (r2 (r3 (r4 t))))))
 rw [mv,dite_eq_left (hf t)]
 change ((∑ l,M (r4 t) (z (r2 (r3 (r4 t)))) l*y (r3 (r4 t)) l:ℤ):ℝ)=_
 simp[ddO]
private lemma ED {x:J->ND ℤ} (h:LD x) :
  LD (λi=>(x i:ND ℝ)) :=
 T4 λ _ _ hx=>U2 (λn:ℤ=>(n:ℝ)) (h.map hx)
private lemma qzG (v:Arr J (Arr K (ND ℤ))) :
  LD (λj i=>(v j i:ND ℝ)):=by
 refine T4 λ _ _ hj=>A4 λT r _ hi => ?_
 exact U2 (λn:ℤ=>(n:ℝ))
  ((((legal_ieval.map (C4 K T)).app (C4 (ND ℤ) T)).app
   ((G4 v).map (hj.reindex r))).app hi)
private lemma qCr [HFinite J] [HFinite K] [ZF J] [ZF K]
   {f:J->ND ℝ} {g:J->K->ND ℝ} {v:K->ND ℝ}
   (hf:LD f) (hg:LD g) (hv:LD v) :
   hsum (λk=>hsum (λj=>f j*g j k)*v k) =
    hsum (λj=>f j*hsum (λk=>g j k*v k)):=by
 let m:=HMeasure.count (HFinset.univ J)
 let n:=HMeasure.count (HFinset.univ K)
 let z:=λj k=>f j*(g j k*v k)
 have h:LD z:=by
   refine T4 λ _ _ hj=>A4 λ _ r _ hk => ?_
   exact G2 (· * ·) (hf.map (hj.reindex r))
     (G2 (· * ·) ((hg.map (hj.reindex r)).app hk) (hv.map hk))
 trans heval n (λk=>heval m (λj=>z j k))
 · apply HY (heval n)
   funext k
   change heval m (λj=>f j*g j k)*v k=_
   have h₂:LD (λj=>f j*g j k):=legalR₂ (· * ·) hf (hg.flipPair.app (C4 k))
   rw [WU, <- heval_mul m (v k) h₂]
   apply HY (heval m)
   funext j;dsimp [z];ring
 rw [← heval_comm m n h]
 apply HY (heval m)
 funext j
 exact heval_mul n _ (legalR₂ (· * ·) (hg.app (C4 j)) hv)
lemma zr3 [D.Small I] [D.Small J] (A:D.MatZ I J)
  (v:Coef k (tgt J)) (hv:Small D v):Small D ((route A).mapCoef v):=by
 apply z9.mpr
 intro i;change D.Mod _
 have:=D.small_hFinite J
 rw [route,bP]
 have:=D.count_slim (HFinset.univ J)
 refine heval_mod _ (legalR₂ (· * ·) (ED (G4 (A.raw i))) (ED (tO v)))
  λj _=>Mod.mul ?_ (z9.mp hv j)
 rw[A.raw_apply];exact(A i j).prop
lemma zmd [D.Small I] [D.Small J] [D.Small K] [HFinite J]
  (A:D.MatZ I J) (B:D.MatZ J K) (i k) :
  ((A.comp B).raw i k:(ND ℝ)) =
   hsum (λj=>(A.raw i j:(ND ℝ))*(B.raw j k:(ND ℝ))):=by
 simp_rw [MatZ.raw_apply]
 rw [MatZ.comp_entry]
 change Integer.real _=_
 have l:LD (λj=>A i j*B j k):=T4 λT _ hj =>
  (Integer.legal_mul.map (((A.legal T).app (C4 i T)).app hj)).app
   (((B.legal T).app hj).app (C4 k T))
 rw [Integer.real_sum l]
 simp only[Integer.real_mul];rfl
lemma route_comp [D.Small I] [D.Small J] [D.Small K]
  (A:D.MatZ I J) (B:D.MatZ J K) (v:Coef k (tgt K)) :
  (route (A.comp B)).mapCoef v=(route A).mapCoef ((route B).mapCoef v):=by
 have:=D.small_hFinite J;have:=D.small_hFinite K
 apply RM;intro i
 suffices (dot ((route (A.comp B)).mapCoef v) i:(ND ℝ)) =
   (dot ((route A).mapCoef ((route B).mapCoef v)) i:(ND ℝ)) by exact hintCast_inj.mp this
 simp_rw [route,bP,zmd]
 have:=Small.testable D J
 have:=Small.testable D K
 exact qCr (ED (G4 (A.raw i))) (qzG B.raw) (ED (tO v))
lemma route_add [D.Small I] [D.Small J] (A B:D.MatZ I J) (v:Coef k (tgt J)) :
  (route (A+B)).mapCoef v=(route A).mapCoef v+(route B).mapCoef v:=by
 have:=D.small_hFinite J
 apply RM;intro i
 rw [qvB]
 suffices (dot ((route (A+B)).mapCoef v) i:(ND ℝ)) =
   dot ((route A).mapCoef v) i+(dot ((route B).mapCoef v) i:(ND ℝ)) by rw [← hintCast_add] at this;exact hintCast_inj.mp this
 have e (j):(A+B).raw i j=A.raw i j+B.raw i j:=by simp [MatZ.raw_apply]
 simp_rw [route,bP,e]
 have:=D.count_slim (HFinset.univ J)
 simp_rw [hintCast_add,AV]
 exact heval_add _
  (legalR₂ (· * ·) (ED (G4 (A.raw i))) (ED (tO v)))
  (legalR₂ (· * ·) (ED (G4 (B.raw i))) (ED (tO v)))
private def marker (x y:J):ND ℤ :=
 (by refine(im (ad (ad (ad start J) x) y) _).pick ?_;exact λρ=>if ρ.1.2=ρ.2 then 1 else 0)
private lemma qUD (x y:J):marker x y=if x=y then 1 else 0:=by
 split
 · subst y;(refine (AB (ad (ad start J) x) _).use ?_;rintro ⟨⟨_,J⟩,x⟩);simp
 ·rename_i e;(revert e;refine(AB (ad (ad (ad start J) x) y) _).use ?_;rintro⟨⟨⟨_,J⟩,x⟩,y⟩ e);simp[e]
private lemma qUC {j:ShelfModel.Stage} {A:Sample->Type} (ha:Rep j J A)
  {x y:J} {X Y:∀ i,A i} (hx:Rep j x X) (hy:Rep j y Y) :
  Rep j (marker x y) (λi=>if X i=Y i then (1:ℤ) else 0) :=
 rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
  (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty ha) hx) hy)
private lemma zfi [HFinite J] [ZF J] (x:J) {f:J->ND ℝ} (hf:LD f) :
  hsum (λi=>(marker x i:ND ℝ)*f i)=f x:=by
 obtain ⟨v,rfl⟩:=hf.internal
 obtain ⟨j,A,ha⟩:=exists_rep_hy J
 obtain ⟨r,X,hx⟩:=ha.exists_rep x
 obtain ⟨s,F,hv⟩:=(TQ (ha.reidx r) (rep_std _ ℝ)).exists_rep v
 have h:=(ha.reidx r).reidx s
 obtain ⟨u,_,e⟩:=reindex_of_eventually ((rep_finite h).mp (Fact.out:IsHFinite J))
 have b:=h.reidx u
 have y:=(hx.reidx s).reidx u
 have w:=hv.reidx u
 have c:=rep_heval b (HMeasure.rep_count b (HFinset.rep_allS b Fact.out e))
  (λi=>(marker x i:ND ℝ)*v i)
  (λa l=>((λn:ℤ=>(n:ℝ)) (if X (s (u a))=l then (1:ℤ) else 0))*F (u a) l)
  (λl t z g=>pm (phint (α:=ℝ) (qUC (b.reidx t) (y.reidx t) g))
   (P8 (b.reidx t) (rep_std _ ℝ) (w.reidx t) g))
 apply (c.eq_iff (P8 b (rep_std _ ℝ) w y)).mpr
 refine Filter.Eventually.of_forall λa => ?_
 letI:=e a
 letI:=Fintype.ofFinite (A (r (s (u a))))
 simp[ddO,Int.cast_ite,ite_mul]
lemma zr2 [D.Small I] [D.Small J] (f:I->J) (hf:LD f)
  (v:Coef k (tgt J)) (i) :
  dot ((route (MatZ.pick D f hf)).mapCoef v) i=dot v (f i):=by
 have:=D.small_hFinite J
 suffices (dot ((route (MatZ.pick D f hf)).mapCoef v) i:(ND ℝ)) =
   (dot v (f i):(ND ℝ)) by exact hintCast_inj.mp this
 rw [route,bP]
 have e (j):(MatZ.pick D f hf).raw i j=marker (f i) j:=by
  rw [MatZ.raw_apply,MatZ.pick_entry,qUD]
  split <;> rfl
 simp_rw [e]
 have:=Small.testable D J
 exact zfi _ (ED (tO v))
def zfB:Layout (budget p) (Little.sig D) where
 port:=port
 eye:=eye
 sense_eye:=zLA p
 route:=route
 safe_route f _ v:=zr3 f v
 qPP:=qPP
 qOT:=qOT
 legal_route:=by
  change LD (λA B:Wire D=>λf:Arr A B=>route f)
  refine T4 λT A hA=>A4 λU r B hB=>A4 λV s f hf => ?_
  exact ((((legal_route.map (Wire.legal_ix.map (hB.reindex s))).app
   (Wire.legal_ix.map ((hA.reindex r).reindex s))).app
   (E5 (λi=>(B (s i)).small))).app
   (E5 (λi=>(A (r (s i))).small))).app hf
 route_id v:=RM λi=>zr2 (λi=>i) (T4 λ _ _ h=>h) v i
 route_comp A B _ v:=route_comp A B v
 route_add A B _ v:=route_add A B v
 route_faithful:=by
  intro J _ W h k v e
  apply RM;intro j
  rw [qvE]
  obtain ⟨i,i',rfl⟩:=slot_cases W h j
  have z:(route (Little.eval W i)).mapCoef v=0:=e i
  rw [Little.eval_eq_pick h] at z
  have z1:=HY (λx=>dot x i') z
  simp only [qvE] at z1
  erw [zr2] at z1
  exact z1
end EllipticRank.PlateBuild
end
namespace EllipticRank.PlateBuild
open RankCircuits.NSA.Pin21 RankCircuits NSA Growth Engine HX Little Scale
variable{D G:TD}{kx:Sig G}{C:HX G kx}{h:D<=G}{X:C.Obj}{p:Plate h X}
abbrev Line(A:Wire D):=((Arr A.ix (keys letters))).El
def Rows{I:SB} (S:HFinset I):=HFin (HFinset.card S)
def PE {I:SB} (S:HFinset I):(Arr (Rows S) I) :=
 (by refine(im (ad (ad start I) S) _).pick ?_;exact(λρ i=>(DFunLike.coe (Equiv.symm (Finset.equivFin ρ.2)) i).val))
lemma VW {I:SB} (S:HFinset I) (i:Rows S):PE S i∈S:=by
 (refine(AB (ad (ad (ad start I) S) i) _).use ?_;rintro⟨⟨⟨_,I⟩,S⟩,i⟩);exact(S.equivFin.symm i).prop
lemma zsj {I:SB} {S:HFinset I} {x} (hx:x∈S) :
  ∃ i:Rows S,PE S i=x:=by
 (revert hx;refine(AB (ad (ad (ad start I) S) x) _).use ?_;rintro⟨⟨⟨_,I⟩,S⟩,x⟩ hx);exact⟨S.equivFin ⟨x,hx⟩,by simp⟩
lemma OB {I:SB} {S:HFinset I} (h:D.Light S):D.Small (Rows S) :=
 small_hFin h.bound
abbrev Rack(D):={t:HFinset (keys letters) // Scale.Light D t}
def span(t:Rack D):Wire D := @Little.Wire.mk D (Rows t.val) (OB t.prop)
abbrev line(t:Rack D):Line (span t):=PE t.val
lemma legal_span:LD (@span D):=by unfold span;exact λI=>qf λJ r x a=>qa (qa (Wire.legal_mk J) (Transfer.Prog.plot_readType ((_:PUnit.{1})×ℕ) (λρ=>Fin ρ.2) (qs PUnit.{1} (λρ=>ℕ) (ql qe J) (qr ((ρ:(_:PUnit.{1})×Type 1)×Finset ρ.2) (λρ=>ℕ) (λρ=>Finset.card ρ.2) (qs ((_:PUnit.{1})×Type 1) (λρ=>Finset ρ.2) (ql _ J) (plot_val a)))))) (qp λi=>(λ{D} t=>OB (Subtype.prop t)) (x i))
lemma legal_line:LD (@line D):=by unfold line;exact λI=>qf λJ r x a=>qr ((ρ:(_:PUnit.{1})×Type 1)×Finset ρ.2) (λρ=>Fin (Finset.card ρ.2)->ρ.1.2) (λρ i => ↑((Equiv.symm (Finset.equivFin ρ.2)) i)) (qs ((_:PUnit.{1})×Type 1) (λρ=>Finset ρ.2) (ql _ J) (plot_val a))
abbrev W0(p:Plate h X) (A:Wire D):={x:Expr (port A) // (budget p).Good x}
abbrev Safe(p:Plate h X):={c:Claim letters // (budget p).Safe c}
abbrev File(p:Plate h X):={g:Guard letters // (budget p).Ok g}
variable{A B R T:Wire D}
def cell (x:W0 p A) (i:A.ix) (j:Key letters):D.Integer :=
 ⟨dot (x.val.row j.tag j.time j.store) i,z9.mp (x.prop.2 _ _ _) i⟩
lemma legal_cell:LD (@cell D G kx C h X p):=by unfold cell;exact λI=>qf λJ r x a=>qf λJ_1 r x_1 a_1=>qf λJ_2 r_1 x_2 a_2=>qf λJ_3 r_2 x_3 a_3=>plot_subtype_mk (α:=λi=>UB (ND ℤ)) (p:=λi x=>x∈intRing D) (qr ((ρ:(ρ:(_:(_:PUnit.{1})×qCx.Tag)×Type)×qCx.Coef ρ.1.2 ρ.2)×ρ.1.2) (λρ=>ℤ) (λρ=>ρ.1.2 ρ.2) (qs ((ρ:(_:(_:PUnit.{1})×qCx.Tag)×Type)×qCx.Coef ρ.1.2 ρ.2) (λρ=>ρ.1.2) (qs ((_:(_:PUnit.{1})×qCx.Tag)×Type) (λρ=>qCx.Coef ρ.1.2 ρ.2) (qs ((_:PUnit.{1})×qCx.Tag) (λρ=>Type) (qs PUnit.{1} (λρ=>qCx.Tag) (ql qe J_3) (qr ((ρ:(_:PUnit.{1})×Alphabet)×Alphabet.Key ρ.2) (λρ=>Alphabet.Tag ρ.1.2) (λρ=>Alphabet.Key.tag ρ.2) (qs ((_:PUnit.{1})×Alphabet) (λρ=>Alphabet.Key ρ.2) (ql _ J_3) a_3))) (qa (Wire.legal_ix J_3) (qa (T3 (α:=λi=>Little.Wire D) a J_3) (qa (G4 r J_3) (qa (G4 r_1 J_3) (qa (G4 r_2 J_3) (XX J_3))))))) (qr ((ρ:(_:(ρ:(ρ:(ρ:(_:PUnit.{1})×Alphabet)×Alphabet.Target ρ.2)×Alphabet.Expr ρ.1.2 ρ.2)×Alphabet.Tag ρ.1.1.2)×ℝ)×Alphabet.Store ρ.1.1.1.1.2) (λρ=>Alphabet.Coef ρ.1.1.1.1.1.2 (Alphabet.Key.tag { tag:=ρ.1.1.2,time:=ρ.1.2,store:=ρ.2 }) ρ.1.1.1.1.2) (λρ=>ρ.1.1.1.2 { tag:=ρ.1.1.2,time:=ρ.1.2,store:=ρ.2 }) (qs ((_:(ρ:(ρ:(ρ:(_:PUnit.{1})×Alphabet)×Alphabet.Target ρ.2)×Alphabet.Expr ρ.1.2 ρ.2)×Alphabet.Tag ρ.1.1.2)×ℝ) (λρ=>Alphabet.Store ρ.1.1.1.1.2) (qs ((ρ:(ρ:(ρ:(_:PUnit.{1})×Alphabet)×Alphabet.Target ρ.2)×Alphabet.Expr ρ.1.2 ρ.2)×Alphabet.Tag ρ.1.1.2) (λρ=>ℝ) (qs ((ρ:(ρ:(_:PUnit.{1})×Alphabet)×Alphabet.Target ρ.2)×Alphabet.Expr ρ.1.2 ρ.2) (λρ=>Alphabet.Tag ρ.1.1.2) (qs ((ρ:(_:PUnit.{1})×Alphabet)×Alphabet.Target ρ.2) (λρ=>Alphabet.Expr ρ.1.2 ρ.2) (qs ((_:PUnit.{1})×Alphabet) (λρ=>Alphabet.Target ρ.2) (ql _ J_3) (qa (qPP J_3) (qa (T3 (α:=λi=>Little.Wire D) a J_3) (qa (G4 r J_3) (qa (G4 r_1 J_3) (qa (G4 r_2 J_3) (XX J_3))))))) (plot_val (α:=λi=>Expr (port (x (ieval r (ieval r_1 (ieval r_2 i)))))) (p:=λi x_4=>Budget.Good (budget p) x_4) (qa (T3 (α:=λi=>W0 p (x (ieval r i))) a_1 J_3) (qa (G4 r_1 J_3) (qa (G4 r_2 J_3) (XX J_3)))))) (qr ((ρ:(_:PUnit.{1})×Alphabet)×Alphabet.Key ρ.2) (λρ=>Alphabet.Tag ρ.1.2) (λρ=>Alphabet.Key.tag ρ.2) (qs ((_:PUnit.{1})×Alphabet) (λρ=>Alphabet.Key ρ.2) (ql _ J_3) a_3))) (qr ((ρ:(_:PUnit.{1})×Alphabet)×Alphabet.Key ρ.2) (λρ=>ℝ) (λρ=>Alphabet.Key.time (s:=ρ.1.2) ρ.2) (qs ((_:PUnit.{1})×Alphabet) (λρ=>Alphabet.Key ρ.2) (ql _ J_3) a_3))) (qr ((ρ:(_:PUnit.{1})×Alphabet)×Alphabet.Key ρ.2) (λρ=>Alphabet.Store ρ.1.2) (λρ=>Alphabet.Key.store ρ.2) (qs ((_:PUnit.{1})×Alphabet) (λρ=>Alphabet.Key ρ.2) (ql _ J_3) a_3))))) (qa (T3 (α:=λi=>UB (x (ieval r (ieval r_1 i))).ix) a_2 J_3) (qa (G4 r_2 J_3) (XX J_3)))))
def form (l:Line R) (x:W0 p A):Arr R A :=
 ⟨λi j=>cell x i (l j),by exact λI=>qf λJ r x_1 a=>qf λJ_1 r x_2 a_1=>qa (qa (qa (qa (legal_cell J_1) (ql A J_1)) (ql x J_1)) (qi a r)) (qa (G4 l J_1) a_1)⟩
lemma legal_form:LD (@form D G kx C h X p):=by
 refine T4 λP A hA=>A4 λQ u R hR=>A4 λW s l hl =>
  A4 λT t x hx => ?_
 have a:=Wire.legal_ix.map (((hA.reindex u).reindex s).reindex t)
 have r:=Wire.legal_ix.map ((hR.reindex s).reindex t)
 have hh:=(((MatZ.legal_mk.map a).app r).app (E5 (λi=>(A (u (s (t i)))).small))).app
  (E5 (λi=>(R (s (t i))).small))
 refine (hh.app (A4 λ _ b _ hi=>A4 λM c _ hj => ?_)).app
  (E5 (λi=>(form (l (t i)) (x i)).legal))
 exact (((legal_cell.map (((((hA.reindex u).reindex s).reindex t).reindex b).reindex c)).app
  ((hx.reindex b).reindex c)).app (hi.reindex c)).app
   ((((legal_ieval.map ((r.reindex b).reindex c)).app (C4 (keys letters) M)).app
    (((hl.reindex t).reindex b).reindex c)).app hj)
abbrev scan(l:Line R) (x:W0 p A):=run h X (form l x)
lemma qQb:LD (@scan D G kx C h X p):=by unfold scan;exact λI=>qf λJ r x a=>qf λJ_1 r x_1 a_1=>qf λJ_2 r_1 x_2 a_2=>qf λJ_3 r_2 x_3 a_3=>qa (qa (qa (qa (qa (legal_run J_3) (qp λi=>h)) (ql X J_3)) (qi (qi a_1 r_1) r_2)) (qi (qi (qi a r) r_1) r_2)) (qa (qa (qa (qa (legal_form J_3) (qi (qi (qi a r) r_1) r_2)) (qi (qi a_1 r_1) r_2)) (qi a_2 r_2)) a_3)
def empty(p:Plate h X) (A:Wire D):W0 p A:=⟨0,(budget p).good_zero⟩
def less(x y:W0 p A):W0 p A:=⟨x.val-y.val,x.prop.sub y.prop⟩
def via (f:Arr A B) (x:W0 p A):W0 p B :=
 ⟨(route f).map x.val,x.prop.map _ λ _ _=>zr3 f _⟩
lemma kJ (l:Line R) (x:W0 p A) (i j) :
 (form l x i j:(ND ℤ))=dot (x.val.row (Key.tag (l j)) (Key.time (l j)) (Key.store (l j))) i:=rfl
lemma Hn (l:Line R):scan l (empty p A)=0:=by
 have:form l (empty p A)=0 :=
  MatZ.eq_of_entries λ _ _=>Subtype.ext (by simp [kJ,empty])
 rw[scan,this,run_zero]
lemma Kn (l:Line R) (x y:W0 p A) :
  scan l (less x y)=scan l x - scan l y:=by
 have:form l (less x y)=form l x - form l y :=
  MatZ.eq_of_entries λ _ _=>Subtype.ext (by simp [kJ,less])
 rw[scan,this,run_sub]
lemma zug (l:Line R) (f:Arr A B) (x:W0 p A) :
  scan l (via f x)=(run h X f).comp (scan l x):=by
 have e:form l (via f x)=f.comp (form l x):=by
  have:=D.small_hFinite A.ix
  refine MatZ.eq_of_entries λi j=>Integer.real_inj ?_
  unfold Integer.real
  rw [kJ,←MatZ.raw_apply,zmd]
  simp only [via,Expr.row_map,route,bP,MatZ.raw_apply,kJ]
 rw[scan,e,run_comp]
def ci(c:Claim letters):=ix c.target
def cr(c:Claim letters):Sensor (tgt (ci c)):=(by refine(im (ad start c) _).pick ?_;exact(λρ=>ρ.2.sensor))
def cx(c:Claim letters):Expr (tgt (ci c)):=(by refine(im (ad start c) _).pick ?_;exact(λρ=>ρ.2.expr))
lemma uP(c:Claim letters):see (cr c) c.offset (cx c)=c:=by (refine(AB (ad start c) _).use ?_;rintro⟨_,c⟩);rfl
lemma safe (c:Safe p) :
  Valid p (cr c.val)/\D.Mod c.val.offset/\(budget p).Good (cx c.val) :=
 ((budget p).V7 ..).mp (by rw[uP];exact c.prop)
abbrev carrier (c:Safe p):Wire D :=
 @Little.Wire.mk _ (ci c.val) (zLG p (safe c).1)
abbrev parse(c:Safe p):W0 p (carrier c):=⟨cx c.val,(safe c).2.2⟩
def test (l:Line R) (c:Safe p) :=
 (scan l (parse c)).preimage (znl p (carrier c) (cr c.val) (safe c).1)
set_option maxHeartbeats 430000 in
lemma zHV (l:Line R) (c:Safe p):p.Tight (test l c) :=
 p.tight_preimage (form l (parse c)) ((zLB p (A:=carrier c) (r:=cr c.val)).mp (safe c).1).2
lemma legal_carrier:LD (@carrier D G kx C h X p):=by unfold carrier;exact λI=>qf λJ r x a=>qa (qa (Wire.legal_mk J) (Transfer.Prog.plot_readType ((_:PUnit.{1})×qCx.Target) (λρ=>ρ.2) (qs PUnit.{1} (λρ=>qCx.Target) (ql qe J) (qr ((ρ:(_:PUnit.{1})×Alphabet)×Alphabet.Claim ρ.2) (λρ=>ρ.1.2.Target) (λρ=>ρ.2.target) (qs ((_:PUnit.{1})×Alphabet) (λρ=>Alphabet.Claim ρ.2) (ql _ J) (plot_val a)))))) (qp λi=>(λ{D G:TD} {kx:Sig G} {C:HX G kx} {h:D<=G} {X:HX.Obj C} {p:Plate h X} (c:Safe p)=>zLG p (safe c).left) (x i))
lemma qPH:LD (@parse D G kx C h X p):=by unfold parse;exact λI=>qf λJ r x a=>plot_subtype_mk (qr ((_:PUnit.{1})×Alphabet.Claim qCx) (λρ=>Alphabet.Expr qCx ρ.2.target) (λρ=>ρ.2.expr) (qs PUnit.{1} (λρ=>Alphabet.Claim qCx) (ql qe J) (plot_val a)))
lemma legal_test:LD (@test D G kx C h X p):=by unfold test;exact λI=>qf λJ r x a=>qf λJ_1 r x_1 a_1=>qf λJ_2 r_1 x_2 a_2=>qa (qa (qa (qa (Hom.legal_preimage J_2) (qa (qa (qa (legal_on J_2) (qp λi=>h)) (ql X J_2)) (qi (qi a r) r_1))) (qa (qa (qa (legal_on J_2) (qp λi=>h)) (ql X J_2)) (qa (legal_carrier J_2) a_2))) (qa (qa (qa (qa (qQb J_2) (qa (legal_carrier J_2) a_2)) (qi (qi a r) r_1)) (qi a_1 r_1)) (qa (qPH J_2) a_2))) (qa (qa (qa (qPY p J_2) (qa (legal_carrier J_2) a_2)) (qr ((_:PUnit.{1})×Alphabet.Claim qCx) (λρ=>qCx.Sensor ρ.2.target) (λρ=>ρ.2.sensor) (qs PUnit.{1} (λρ=>Alphabet.Claim qCx) (ql qe J_2) (plot_val a_2)))) (qp λi=>(λ{D G:TD} {kx:Sig G} {C:HX G kx} {h:D<=G} {X:HX.Obj C} {p:Plate h X} (c:Safe p)=>(safe c).left) (x_2 i)))
lemma zhO:Function.Injective (@port D):=by
 rintro ⟨a,_⟩ ⟨b,_⟩ e
 obtain rfl:a=b:=zHk e
 rfl
lemma EL (l:Line R) (c:Safe p) (x:W0 p A)
  {r:Sensor (port A)} {d} (e:see r d x.val=c.val) :
  test l c=(scan l x).preimage (qjk p A r):=by
 have z:see r d x.val=see (cr c.val) c.val.offset (parse c).val :=
  e.trans (uP c.val).symm
 obtain rfl:A=carrier c :=
  zhO (by simpa only [Claim.target_see,carrier,port] using HY Claim.target z)
 obtain ⟨rfl,_,z'⟩:=Claim.injective z
 obtain rfl:x=parse c:=Subtype.ext z'
 rfl
end EllipticRank.PlateBuild
end
end OAI.NumberTheory
end
noncomputable section
open OAI.NumberTheory.RankCircuits renaming NSA.Pin21.start-> MB,NSA.Pin21.extend-> GB,NSA.fixed-> ND,NSA.Pin21.prev-> KF,NSA.Pin21.here-> UF
namespace OAI.NumberTheory
open RankCircuits.NSA.Pin21
namespace EllipticRank.Forge
open FQ Gems RankCircuits NSA Growth Flow Press Engine Classical
namespace Assign
variable {F:Frame} {X Y:Material F} (U:Set (letters F).Store)
 (p:Assign X) (q:Assign Y)
def join:Assign (X.prod Y):=λj =>
 if j.store∈U then (p j).comp (.fst _ _) else (q j).comp (.snd _ _)
lemma cut_join:
  (join U p q).cut U=(p.pre (.fst _ _)).cut U:=by
 funext j;by_cases h:j.store∈U <;> simp[join,cut,h,pre]
lemma cut_join':
  (join U p q).cut Uᶜ=(q.pre (.snd _ _)).cut Uᶜ:=by
 funext j;by_cases h:j.store∈U <;> simp[join,cut,h,pre]
lemma ziA:
  (join U p q).pre ((AddMonoidHom.id X.A).prod 0)=p.cut U:=by
 funext j
 simp only [join,pre,cut];split
 · rfl
 ·exact AddMonoidHom.ext λ _=>(q j).map_zero
end Assign
namespace Firing
variable{z:Input}{x y:Bed z}{ω:Oracle.Eye}{v:Mode z}{g h:Guard (abc z)}
section
variable(U:Region (abc z))
def join (p:Firing x) (q:Firing y):Firing (x.prod y) :=
 (by refine(im (GB (GB (fgU z (GB (GB (GB MB z.2 C2) x (Q2 (Y1 W1 UF))) y (Q2 (Y1 W1 L2))) U C3) p (Q2 (Y1 (Y1 W1 (KF C3)) C3))) q (Q2 (Y1 (Y1 W1 (KF (KF C3))) C3))) _).pick ?_;exact(λρ=>Assign.join ρ.1.1.2 ρ.1.2 ρ.2))
variable{p:Firing x}{q:Firing y}
private lemma zv1 {v:Mode z} {j:Key (abc z)}
  {Γ:Type*} {C:Context Γ} {F:Γ->Frame} {U0:∀ i,Set (letters (F i)).Store} {J:∀ i,(letters (F i)).Key} {X:∀ i,Material (F i)} {Y:∀ i,Material (F i)} {V0:∀ i,V (F i)} {P:∀ i,Assign (X i)} {Q:∀ i,Assign (Y i)}
  (hF:Val C z.f F) (hU:Val C U U0) (hj:Val C j J) (hx:Val C x X) (hy:Val C y Y) (hv:Val C v V0) (hp:Val C p P) (hq:Val C q Q):
  (j.store∈U->(join U p q).send v j=(p.send v j).comp (Link.fst x y)) ∧
  (j.store∉U->(join U p q).send v j=(q.send v j).comp (Link.snd x y)):=by
 (refine (askWire C _ (d := ?_)).use ?_;(constructor;(apply andV;(apply impV;(apply W4;(iterate 3 apply Y1);apply W1;exact u0 z (hF);exact hU;(apply K1;apply Y1;apply Y1;apply W1;exact u0 z (hF);exact hj;rfl;rfl));(apply eqV;(apply K1;(iterate 5 apply Y1);apply W1;exact hF;(apply K1;(iterate 3 apply Y1);apply W1;exact hF;exact hx;exact hy;rfl;rfl);(apply K1;(iterate 6 apply Y1);apply W1;exact hF;exact hx;exact hy;exact hU;exact hp;exact hq;rfl;rfl);exact hv;exact hj;rfl;rfl);(apply K1;(iterate 6 apply Y1);apply W1;exact hF;(apply K1;(iterate 3 apply Y1);apply W1;exact hF;exact hx;exact hy;rfl;rfl);exact hx;(apply K1;(iterate 3 apply Y1);apply W1;exact hF;exact hv;exact hj;rfl;rfl);(apply K1;(iterate 5 apply Y1);apply W1;exact hF;exact hx;exact hp;exact hv;exact hj;rfl;rfl);(apply K1;(iterate 3 apply Y1);apply W1;exact hF;exact hx;exact hy;rfl;rfl);rfl;rfl)));(apply impV;(apply negV;(apply W4;(iterate 3 apply Y1);apply W1;exact u0 z (hF);exact hU;(apply K1;apply Y1;apply Y1;apply W1;exact u0 z (hF);exact hj;rfl;rfl)));(apply eqV;(apply K1;(iterate 5 apply Y1);apply W1;exact hF;(apply K1;(iterate 3 apply Y1);apply W1;exact hF;exact hx;exact hy;rfl;rfl);(apply K1;(iterate 6 apply Y1);apply W1;exact hF;exact hx;exact hy;exact hU;exact hp;exact hq;rfl;rfl);exact hv;exact hj;rfl;rfl);(apply K1;(iterate 6 apply Y1);apply W1;exact hF;(apply K1;(iterate 3 apply Y1);apply W1;exact hF;exact hx;exact hy;rfl;rfl);exact hy;(apply K1;(iterate 3 apply Y1);apply W1;exact hF;exact hv;exact hj;rfl;rfl);(apply K1;(iterate 5 apply Y1);apply W1;exact hF;exact hy;exact hq;exact hv;exact hj;rfl;rfl);(apply K1;(iterate 3 apply Y1);apply W1;exact hF;exact hx;exact hy;rfl;rfl);rfl;rfl)))));intro ρ)
 constructor <;> intro h <;> simp[Assign.join,h]
private lemma zv0 (v:Mode z) (j:Key (abc z)):
  (j.store∈U->(join U p q).send v j=(p.send v j).comp (Link.fst x y)) ∧
  (j.store∉U->(join U p q).send v j=(q.send v j).comp (Link.snd x y)):=by
 let C:=(GB (GB (GB (GB (GB (fgK z (fgU z (GB MB z.f C2) U UF) j L2) x (Q2 (Y1 W1 C3))) y (Q2 (Y1 W1 (KF C3)))) v (Q2 (Y1 W1 (KF (KF C3))))) p (Q2 (Y1 (Y1 W1 (KF (KF (KF C3)))) C3))) q (Q2 (Y1 (Y1 W1 (KF (KF (KF (KF C3))))) C3)))
 exact zv1 U (z:=z) (p:=p) (q:=q) (v:=v) (j:=j) (C:=C) (KF (KF (KF (KF (KF C3))))) (KF (KF (KF (KF C3)))) (KF (KF (KF C3))) (KF (KF C3)) (KF C3) C3 L2 UF
lemma Ok.join (hp:p.Ok ω v) (hq:q.Ok ω v):
  (join U p q).Ok ω v:=by
 refine ⟨hp.1.prod hq.1,λj k => ?_⟩
 by_cases m:j.store∈U
 · rw [(zv0 U v j (p:=p) (q:=q)).1 m];exact (hp.2 j k).fst_pre hq.1
 ·rw[(zv0 U v j (p:=p) (q:=q)).2 m];exact(hq.2 j k).snd_pre hp.1
private lemma qC8 {s t r:HFinset (keys (abc z))} {w:Bed z}
  {a:Firing w} {f:Link w x} {d:Link w y}
  {Γ:Type*} {C:Context Γ} {F:Γ->Frame} {R:∀ i,Finset (letters (F i)).Key} {U0:∀ i,Set (letters (F i)).Store} {S:∀ i,Finset (letters (F i)).Key} {T:∀ i,Finset (letters (F i)).Key} {W:∀ i,Material (F i)} {X:∀ i,Material (F i)} {P:∀ i,Assign (X i)} {F0:∀ i,Slab.Hom (W i) (X i)} {A:∀ i,Assign (W i)} {Y:∀ i,Material (F i)} {Q:∀ i,Assign (Y i)} {D:∀ i,Slab.Hom (W i) (Y i)}
  (hF:Val C z.f F) (hr:Val C r R) (hU:Val C U U0) (hs:Val C s S) (ht:Val C t T) (hw:Val C w W) (hx:Val C x X) (hp:Val C p P) (hf:Val C f F0) (ha:Val C a A) (hy:Val C y Y) (hq:Val C q Q) (hd:Val C d D):
  (∀ j:Key (abc z),j∈r->(j.store∈U->j∈s)/\(j.store∉U->j∈t)) →
  Agree s (p.pre f) a->Agree t (q.pre d) a->Agree r ((join U p q).pre (f.pair d)) a:=by
 (refine (askWire C _ (d := ?_)).use ?_;(constructor;(apply impV;(apply everyV;(case h=>(apply Q2;apply Y1;apply W1;exact u0 z (hF)));(case q=>exact λρ=>ρ.2∈R ρ.1->(ρ.2.store∈U0 ρ.1->ρ.2∈S ρ.1)/\(ρ.2.store∉U0 ρ.1->ρ.2∈T ρ.1));(case k=>intro;apply laterV;(apply impV;(apply W4;(iterate 3 apply Y1);apply W1;(apply Q2;apply Y1;apply W1;exact u0 z (KF hF));exact KF hr;exact UF);(apply andV;(apply impV;(apply W4;(iterate 3 apply Y1);apply W1;exact u0 z (KF hF);exact KF hU;(apply K1;apply Y1;apply Y1;apply W1;exact u0 z (KF hF);exact UF;rfl;rfl));(apply W4;(iterate 3 apply Y1);apply W1;(apply Q2;apply Y1;apply W1;exact u0 z (KF hF));exact KF hs;exact UF));(apply impV;(apply negV;(apply W4;(iterate 3 apply Y1);apply W1;exact u0 z (KF hF);exact KF hU;(apply K1;apply Y1;apply Y1;apply W1;exact u0 z (KF hF);exact UF;rfl;rfl)));(apply W4;(iterate 3 apply Y1);apply W1;(apply Q2;apply Y1;apply W1;exact u0 z (KF hF));exact KF ht;exact UF))));rfl));(apply impV;(apply W4;(iterate 5 apply Y1);apply W1;exact hF;exact hs;exact hw;(apply K1;(iterate 5 apply Y1);apply W1;exact hF;exact hx;exact hw;exact hp;exact hf;rfl;rfl);exact ha);(apply impV;(apply W4;(iterate 5 apply Y1);apply W1;exact hF;exact ht;exact hw;(apply K1;(iterate 5 apply Y1);apply W1;exact hF;exact hy;exact hw;exact hq;exact hd;rfl;rfl);exact ha);(apply W4;(iterate 5 apply Y1);apply W1;exact hF;exact hr;exact hw;(apply K1;(iterate 5 apply Y1);apply W1;exact hF;(apply K1;(iterate 3 apply Y1);apply W1;exact hF;exact hx;exact hy;rfl;rfl);exact hw;(apply K1;(iterate 6 apply Y1);apply W1;exact hF;exact hx;exact hy;exact hU;exact hp;exact hq;rfl;rfl);(apply K1;(iterate 6 apply Y1);apply W1;exact hF;exact hw;exact hx;exact hy;exact hf;exact hd;rfl;rfl);rfl;rfl);exact ha)))));intro ρ l e i)
 intro j m
 specialize l j m
 change ((Assign.join (U0 ρ) (P ρ) (Q ρ)).pre ((F0 ρ).prod (D ρ))) j=A ρ j
 unfold Assign.pre Assign.join
 split
 · exact e j (l.1 ‹_›)
 ·exact i j (l.2 ‹_›)
private lemma qC9 {s t r:HFinset (keys (abc z))} {w:Bed z}
  {a:Firing w} {f:Link w x} {d:Link w y}
  {Γ:Type*} {C:Context Γ} {F:Γ->Frame} {R:∀ i,Finset (letters (F i)).Key} {U0:∀ i,Set (letters (F i)).Store} {S:∀ i,Finset (letters (F i)).Key} {T:∀ i,Finset (letters (F i)).Key} {W:∀ i,Material (F i)} {X:∀ i,Material (F i)} {P:∀ i,Assign (X i)} {F0:∀ i,Slab.Hom (W i) (X i)} {A:∀ i,Assign (W i)}
  (hF:Val C z.f F) (hr:Val C r R) (hU:Val C U U0) (hs:Val C s S) (ht:Val C t T) (hw:Val C w W) (hx:Val C x X) (hp:Val C p P) (hf:Val C f F0) (ha:Val C a A):
  (∀ j:Key (abc z),j∈r->(j.store∈U->j∈s)/\(j.store∉U->j∈t)) →
  Agree s (p.pre f) a->Agree t (q.pre d) a->Agree r ((join U p q).pre (f.pair d)) a:=by
 let Z:=(GB (GB (GB C y (Q2 (Y1 W1 hF))) q (Q2 (Y1 (Y1 W1 (KF hF)) UF))) d (Q2 (Y1 (Y1 (Y1 W1 (KF (KF hF))) (KF (KF hw))) L2)))
 exact qC8 U (z:=z) (p:=p) (q:=q) (s:=s) (t:=t) (r:=r) (a:=a) (f:=f) (d:=d) (C:=Z) (KF (KF (KF hF))) (KF (KF (KF hr))) (KF (KF (KF hU))) (KF (KF (KF hs))) (KF (KF (KF ht))) (KF (KF (KF hw))) (KF (KF (KF hx))) (KF (KF (KF hp))) (KF (KF (KF hf))) (KF (KF (KF ha))) C3 L2 UF
private lemma qC7 {s t r:HFinset (keys (abc z))} {w:Bed z}
  {a:Firing w} {f:Link w x} {d:Link w y}
  {Γ:Type*} {C:Context Γ} {F:Γ->Frame} {R:∀ i,Finset (letters (F i)).Key} {U0:∀ i,Set (letters (F i)).Store} {S:∀ i,Finset (letters (F i)).Key} {T:∀ i,Finset (letters (F i)).Key} {W:∀ i,Material (F i)}
  (hF:Val C z.f F) (hr:Val C r R) (hU:Val C U U0) (hs:Val C s S) (ht:Val C t T) (hw:Val C w W):
  (∀ j:Key (abc z),j∈r->(j.store∈U->j∈s)/\(j.store∉U->j∈t)) →
  Agree s (p.pre f) a->Agree t (q.pre d) a->Agree r ((join U p q).pre (f.pair d)) a:=by
 let Z:=(GB (GB (GB (GB C x (Q2 (Y1 W1 hF))) p (Q2 (Y1 (Y1 W1 (KF hF)) UF))) f (Q2 (Y1 (Y1 (Y1 W1 (KF (KF hF))) (KF (KF hw))) L2))) a (Q2 (Y1 (Y1 W1 (KF (KF (KF hF)))) (KF (KF (KF hw))))))
 exact qC9 U (z:=z) (p:=p) (q:=q) (s:=s) (t:=t) (r:=r) (a:=a) (f:=f) (d:=d) (C:=Z) (KF (KF (KF (KF hF)))) (KF (KF (KF (KF hr)))) (KF (KF (KF (KF hU)))) (KF (KF (KF (KF hs)))) (KF (KF (KF (KF ht)))) (KF (KF (KF (KF hw)))) (KF C3) C3 L2 UF
lemma Free.join {s t r}
  (hp:p.Free ω v s) (hq:q.Free ω v t)
  (l:∀ j:Key (abc z),j∈r->(j.store∈U->j∈s)/\(j.store∉U->j∈t)):
  (join U p q).Free ω v r:=by
 refine ⟨hp.mirror.prod hq.mirror,hp.ok.join U hq.ok,?_⟩
 intro w a ha
 obtain ⟨f,hf,e⟩:=hp.lifts a ha
 obtain ⟨d,hd,i⟩:=hq.lifts a ha
 refine ⟨_,hf.pair hd,?_⟩
 let C:=(GB (fgS z (fgS z (fgU z (fgS z (GB MB z.f C2) r UF) U L2) s C3) t (KF C3)) w (Q2 (Y1 W1 (KF (KF C3)))))
 exact qC7 U (z:=z) (p:=p) (q:=q) (s:=s) (t:=t) (r:=r) (a:=a) (f:=f) (d:=d) (C:=C) (KF (KF (KF C3))) (KF (KF C3)) (KF C3) C3 L2 UF l e i
end
variable{U:Region (abc z)}(p:Firing x)(q:Firing y)(v)
private lemma Kx {p q:Firing x} {v:Mode z}
  {Γ:Type*} {C:Context Γ} {F:Γ->Frame} {U0:∀ i,Set (letters (F i)).Store} {G:∀ i,(letters (F i)).Guard} {V0:∀ i,V (F i)} {X:∀ i,Material (F i)} {P:∀ i,Assign (X i)} {Q:∀ i,Assign (X i)}
  (hF:Val C z.f F) (hU:Val C U U0) (hg:Val C g G) (hv:Val C v V0) (hx:Val C x X) (hp:Val C p P) (hq:Val C q Q)
  (e:∀ i,(P i).cut (U0 i)=(Q i).cut (U0 i)):
  P2 (p.panel v (Op.load (cut U) g)) (q.panel v (Op.load (cut U) g)):=by
 (refine (askWire C _ (d:=?_)).use ?_;(constructor;(apply W4;(iterate 5 apply Y1);apply W1;exact hF;exact hv;exact hx;(apply K1;(iterate 5 apply Y1);apply W1;exact hF;exact hx;exact hp;exact hv;(apply K1;(iterate 3 apply Y1);apply W1;exact u0 z hF;(apply K1;apply Y1;apply Y1;apply W1;exact u0 z hF;exact hU;rfl;rfl);exact hg;rfl;rfl);rfl;rfl);(apply K1;(iterate 5 apply Y1);apply W1;exact hF;exact hx;exact hq;exact hv;(apply K1;(iterate 3 apply Y1);apply W1;exact u0 z hF;(apply K1;apply Y1;apply Y1;apply W1;exact u0 z hF;exact hU;rfl;rfl);exact hg;rfl;rfl);rfl;rfl)));intro i)
 have a:=(P i).zcY (V0 i) (G i) (U0 i)
 rw [e i] at a
 exact a.trans ((Q i).zcY (V0 i) (G i) (U0 i)).symm
private lemma qoE {p q:Firing x} {v:Mode z}
  {Γ:Type*} {C:Context Γ} {F:Γ->Frame} {U0:∀ i,Set (letters (F i)).Store} {G:∀ i,(letters (F i)).Guard} {V0:∀ i,V (F i)} {X:∀ i,Material (F i)} {P:∀ i,Assign (X i)} {Q:∀ i,Assign (X i)}
  (hF:Val C z.f F) (hU:Val C U U0) (hg:Val C g G) (hv:Val C v V0) (hx:Val C x X) (hp:Val C p P) (hq:Val C q Q)
  (e:∀ i,(P i).cut (U0 i)=Q i):
  P2 (p.panel v (Op.load (cut U) g)) (q.panel v g):=by
 (refine (askWire C _ (d:=?_)).use ?_;(constructor;(apply W4;(iterate 5 apply Y1);apply W1;exact hF;exact hv;exact hx;(apply K1;(iterate 5 apply Y1);apply W1;exact hF;exact hx;exact hp;exact hv;(apply K1;(iterate 3 apply Y1);apply W1;exact u0 z hF;(apply K1;apply Y1;apply Y1;apply W1;exact u0 z hF;exact hU;rfl;rfl);exact hg;rfl;rfl);rfl;rfl);(apply K1;(iterate 5 apply Y1);apply W1;exact hF;exact hx;exact hq;exact hv;exact hg;rfl;rfl)));intro i)
 have a:=(P i).zcY (V0 i) (G i) (U0 i)
 rw [e i] at a
 exact a
private lemma qK8
   {Γ:Type*} {C:Context Γ} {F:Γ->Frame} {U0:∀ i,Set (letters (F i)).Store} {G:∀ i,(letters (F i)).Guard} {V0:∀ i,V (F i)} {X:∀ i,Material (F i)} {Y:∀ i,Material (F i)} {P:∀ i,Assign (X i)} {Q:∀ i,Assign (Y i)}
   (hF:Val C z.f F) (hU:Val C U U0) (hg:Val C g G) (hv:Val C v V0) (hx:Val C x X) (hy:Val C y Y) (hp:Val C p P) (hq:Val C q Q):
   (EllipticRank.Engine.Op.load (cut U) g=g-> P2 ((join U p q).panel v g) ((p.panel v g).pull (.fst x y))) ∧
   (EllipticRank.Engine.Op.load (cut Uᶜ) g=g-> P2 ((join U p q).panel v g) ((q.panel v g).pull (.snd x y))) ∧
   P2 (p.panel v (EllipticRank.Engine.Op.load (cut U) g)) (((join U p q).panel v g).pull (.inl x y)):=by
 have hxy:Val C (x.prod y) (a:=λi=>Material (F i)) (λi=>(X i).prod (Y i)):=by
   (apply K1;(iterate 3 apply Y1);apply W1;exact hF;exact hx;exact hy;rfl;rfl)
 have hj:Val C (join U p q) (a:=λi=>Assign ((X i).prod (Y i))) (λi=>Assign.join (U0 i) (P i) (Q i)):=by
   (apply K1;(iterate 6 apply Y1);apply W1;exact hF;exact hx;exact hy;exact hU;exact hp;exact hq;rfl;rfl)
 refine ⟨?_,?_,?_⟩
 · intro e
   have hf:Val C (p.pre (Link.fst x y)) (a:=λi=>Assign ((X i).prod (Y i))) (λi=>(P i).pre (.fst _ _)):=by
    (apply K1;(iterate 5 apply Y1);apply W1;exact hF;exact hx;exact hxy;exact hp;(apply K1;(iterate 3 apply Y1);apply W1;exact hF;exact hx;exact hy;rfl;rfl);rfl;rfl)
   have t:=Kx hF hU hg hv hxy hj hf (λi=>Assign.cut_join _ _ _)
   rw [e,panel_pre] at t
   exact t
 · intro e
   have hC:Val C (Uᶜ) (a:=λi=>Set (letters (F i)).Store) (λi=>(U0 i)ᶜ):=by
    (apply K1;apply Y1;apply Y1;apply W1;exact u0 z hF;exact hU;rfl;rfl)
   have hf:Val C (q.pre (Link.snd x y)) (a:=λi=>Assign ((X i).prod (Y i))) (λi=>(Q i).pre (.snd _ _)):=by
    (apply K1;(iterate 5 apply Y1);apply W1;exact hF;exact hy;exact hxy;exact hq;(apply K1;(iterate 3 apply Y1);apply W1;exact hF;exact hx;exact hy;rfl;rfl);rfl;rfl)
   have t:=Kx hF hC hg hv hxy hj hf (λi=>Assign.cut_join' _ _ _)
   rw [e,panel_pre] at t
   exact t
 · have hf:Val C ((join U p q).pre (Link.inl x y)) (a:=λi=>Assign (X i)) (λi=>(Assign.join (U0 i) (P i) (Q i)).pre ((AddMonoidHom.id (X i).A).prod 0)):=by
    (apply K1;(iterate 5 apply Y1);apply W1;exact hF;exact hxy;exact hx;exact hj;(apply K1;(iterate 6 apply Y1);apply W1;exact hF;exact hx;exact hx;exact hy;(apply K1;apply Y1;apply Y1;apply W1;exact hF;exact hx;rfl;rfl);(apply K1;(iterate 3 apply Y1);apply W1;exact hF;exact hx;exact hy;rfl;rfl);rfl;rfl);rfl;rfl)
   rw [← panel_pre]
   exact qoE hF hU hg hv hx hp hf (λi=>(Assign.ziA _ _ _).symm)
private lemma joined (U:Region (abc z)) (g:Guard (abc z)):
  (EllipticRank.Engine.Op.load (cut U) g=g-> P2 ((join U p q).panel v g) ((p.panel v g).pull (.fst x y))) ∧
  (EllipticRank.Engine.Op.load (cut Uᶜ) g=g-> P2 ((join U p q).panel v g) ((q.panel v g).pull (.snd x y))) ∧
  P2 (p.panel v (EllipticRank.Engine.Op.load (cut U) g)) (((join U p q).panel v g).pull (.inl x y)):=by
 let C:=(GB (GB (GB (GB (GB (fgG z (fgU z (GB MB z.f C2) U UF) g L2) v (Q2 (Y1 W1 C3))) x (Q2 (Y1 W1 (KF C3)))) y (Q2 (Y1 W1 (KF (KF C3))))) p (Q2 (Y1 (Y1 W1 (KF (KF (KF C3)))) L2))) q (Q2 (Y1 (Y1 W1 (KF (KF (KF (KF C3))))) L2)))
 exact qK8 v p q (U:=U) (g:=g) (C:=C) (KF (KF (KF (KF (KF C3))))) (KF (KF (KF (KF C3)))) (KF (KF (KF C3))) (KF (KF C3)) (KF C3) C3 L2 UF
lemma qK7 (i:g.On U):
  P2 ((join U p q).panel v g) ((p.panel v g).pull (.fst x y)):=by
 exact(joined v p q U g).1 i.cut_eq
lemma join_panel' (i:g.On Uᶜ):
  P2 ((join U p q).panel v g) ((q.panel v g).pull (.snd x y)):=by
 exact(joined v p q U g).2.1 i.cut_eq
lemma qK4 (U:Region (abc z)) (g:Guard (abc z)):
  P2 (p.panel v (EllipticRank.Engine.Op.load (cut U) g)) (((join U p q).panel v g).pull (.inl x y)):=by
 exact(joined v p q U g).2.2
end OAI.NumberTheory.EllipticRank.Forge.Firing
end
noncomputable section
open OAI.NumberTheory.RankCircuits renaming NSA.Pin21.start-> MB,NSA.Pin21.extend-> GB,NSA.fixed-> ND,NSA.Legal-> LD,NSA.Plot-> AD,NSA.Testable-> ZF,NSA.Pin21.prev-> KF,NSA.Pin21.here-> UF
namespace OAI.NumberTheory
section
open RankCircuits.NSA.Pin21
namespace EllipticRank.Forge
open FQ Gems RankCircuits NSA Growth Flow Press Engine Classical
namespace Firing
variable{z:Input}{x y:Bed z}{ω:Oracle.Eye}{v:Mode z}{g h:Guard (abc z)}
section
variable{U:Region (abc z)}(p:Firing x)(q:Firing y)(v)
private lemma zK0 {p:Firing x} {v:Mode z} {a b:Song x v}
  {Γ:Type*} {C:Context Γ} {F:Γ->Frame} {V0:∀ i,V (F i)} {X:∀ i,Material (F i)} {G:∀ i,(letters (F i)).Guard} {H:∀ i,(letters (F i)).Guard} {P:∀ i,Assign (X i)} {A:∀ i,Test (Clock.ports (F i).K (V0 i)) (X i).A} {B:∀ i,Test (Clock.ports (F i).K (V0 i)) (X i).A}
  (hF:Val C z.f F) (hv:Val C v V0) (hx:Val C x X) (hg:Val C g G) (hh:Val C h H) (hp:Val C p P) (ha:Val C a A) (hb:Val C b B):
  P2 (p.panel v g) a-> P2 (p.panel v h) b-> P2 (p.panel v (g⊔h)) (a+b):=by
 (refine (askWire C _ (d := ?_)).use ?_;(constructor;(apply impV;(apply W4;(iterate 5 apply Y1);apply W1;exact hF;exact hv;exact hx;(apply K1;(iterate 5 apply Y1);apply W1;exact hF;exact hx;exact hp;exact hv;exact hg;rfl;rfl);exact ha);(apply impV;(apply W4;(iterate 5 apply Y1);apply W1;exact hF;exact hv;exact hx;(apply K1;(iterate 5 apply Y1);apply W1;exact hF;exact hx;exact hp;exact hv;exact hh;rfl;rfl);exact hb);(apply W4;(iterate 5 apply Y1);apply W1;exact hF;exact hv;exact hx;(apply K1;(iterate 5 apply Y1);apply W1;exact hF;exact hx;exact hp;exact hv;(apply K1;(iterate 3 apply Y1);apply W1;(apply Q2;apply Y1;apply W1;exact u0 z (hF));exact hg;exact hh;rfl;rfl);rfl;rfl);(apply K1;(iterate 5 apply Y1);apply W1;exact hF;exact hv;exact hx;exact ha;exact hb;rfl;rfl)))));intro i e d)
 exact(Assign.zdd _ _ _ _).trans (e.add d)
private lemma zK1 {p:Firing x} {v:Mode z} {a b:Song x v}
  {Γ:Type*} {C:Context Γ} {F:Γ->Frame} {V0:∀ i,V (F i)} {X:∀ i,Material (F i)} {G:∀ i,(letters (F i)).Guard} {H:∀ i,(letters (F i)).Guard} {P:∀ i,Assign (X i)}
  (hF:Val C z.f F) (hv:Val C v V0) (hx:Val C x X) (hg:Val C g G) (hh:Val C h H) (hp:Val C p P):
  P2 (p.panel v g) a-> P2 (p.panel v h) b-> P2 (p.panel v (g⊔h)) (a+b):=by
 let Z:=GB (GB C a (Q2 (Y1 (Y1 (Y1 W1 hF) hv) hx))) b (Q2 (Y1 (Y1 (Y1 W1 (KF hF)) (KF hv)) (KF hx)))
 exact zK0 (p:=p) (v:=v) (a:=a) (b:=b) (g:=g) (h:=h) (C:=Z) (KF (KF hF)) (KF (KF hv)) (KF (KF hx)) (KF (KF hg)) (KF (KF hh)) (KF (KF hp)) L2 UF
private lemma qK6 {p:Firing x} {v:Mode z} {a b:Song x v} (e:P2 (p.panel v g) a) (d:P2 (p.panel v h) b):
  P2 (p.panel v (g⊔h)) (a+b):=by
 let C:=(GB (fgG z (fgG z (GB (GB (GB MB z.f C2) v (Q2 (Y1 W1 UF))) x (Q2 (Y1 W1 L2))) g C3) h (KF C3)) p (Q2 (Y1 (Y1 W1 (KF (KF C3))) C3)))
 exact zK1 (z:=z) (x:=x) (g:=g) (h:=h) (p:=p) (v:=v) (a:=a) (b:=b) (C:=C) (KF (KF (KF C3))) (KF (KF C3)) (KF C3) C3 L2 UF e d
private lemma ztC {v:Mode z} (t:Song x v):P2 t t:=by
 (refine(ask (GB (GB (GB (GB MB z.f C2) v (Q2 (Y1 W1 UF))) x (Q2 (Y1 W1 L2))) t (Q2 (Y1 (Y1 (Y1 W1 C3) L2) UF))) _).use ?_;intro ρ);exact .refl _
end
variable(ω v)
lemma triangle (hg:(stock z).Ok g) (hh:(stock z).Ok h)
   {U} (i:g.On Uᶜ):
   charge ω v g+charge ω v ((EllipticRank.Engine.Op.load (cut U) h))<=charge ω v (g⊔h):=by
 let p:=back v ((EllipticRank.Engine.Op.load (cut U) h))
 let q:=back v g
 have hp:p.Ok ω v:=(j8 ω v (hh.cut U)).ok
 have hq:q.Ok ω v:=(j8 ω v hg).ok
 have r:=hp.join U hq
 have t:=n3 (join U p q) v r.1 hh
 have s:=n3 q v hq.1 hg
 rw [GV,sup_comm]
 refine le_trans ?_ (r.le (hh.sup hg))
 refine le_trans ?_ ((Song.triangle ω hp.1 t s).trans ?_)
 · refine CZ (le_of_eq ?_) AY
   refine price_eq ω (n3 p v hp.1 (hh.cut U)) (t.pull _ hp.1) ?_
   exact qK4 v p q U h
 · apply le_of_eq
   symm
   refine price_eq ω (n3 _ v r.1 (hh.sup hg)) (t.add (s.pull _ r.1)) ?_
   have e:=join_panel' v p q i
   exact qK6 (ztC _) e
lemma Sm (l:g<=h):root g<=root h:=by
 (revert l;refine(ask (fgG z (fgG z (GB MB z.f C2) g UF) h L2) _ (d := ?_)).use ?_;(constructor;(apply impV;(apply everyV;(case h=>(apply Q2;apply Y1;apply W1;exact u0 z C3));(case q=>exact λρ=>ρ.2∈ρ.1.1.2->ρ.2∈ρ.1.2);(case k=>intro;apply laterV;(apply impV;(apply W4;(iterate 3 apply Y1);apply W1;(apply Q2;apply Y1;apply W1;exact u0 z (KF C3));exact C3;exact UF);(apply W4;(iterate 3 apply Y1);apply W1;(apply Q2;apply Y1;apply W1;exact u0 z (KF C3));exact L2;exact UF));rfl));(apply everyV;(case h=>(apply Q2;apply Y1;apply W1;exact u0 z C3));(case q=>exact λρ=>ρ.2∈roots ρ.1.1.2->ρ.2∈roots ρ.1.2);(case k=>intro;apply laterV;(apply impV;(apply W4;(iterate 3 apply Y1);apply W1;(apply Q2;apply Y1;apply W1;exact u0 z (KF C3));(apply K1;apply Y1;apply Y1;apply W1;exact KF C3;exact C3;rfl;rfl);exact UF);(apply W4;(iterate 3 apply Y1);apply W1;(apply Q2;apply Y1;apply W1;exact u0 z (KF C3));(apply K1;apply Y1;apply Y1;apply W1;exact KF C3;exact L2;rfl;rfl);exact UF));rfl))));rintro⟨⟨⟨_,cap0⟩,g⟩,h⟩ l);exact λj m=>Finset.biUnion_subset_biUnion_of_subset_left _ (fun ⦃c⦄ h=>l c h) m
lemma separate (hg:(stock z).Ok g) (hh:(stock z).Ok h)
  {U} (i:g.On U) (j:h.On Uᶜ):
  charge ω v (g⊔h)=charge ω v g+charge ω v h:=by
 let p:=back v (g⊔h)
 have a:p.Free ω v _:=j8 ω v (hg.sup hh)
 have b:=a.join U a (r:=root (g⊔h)) (λ _ m=>⟨λ _=>m,λ _=>m⟩)
 have t:=n3 p v a.ok.1 hg
 have s:=n3 p v a.ok.1 hh
 rw [b.IF (hg.sup hh) AY,a.IF hg (Sm le_sup_left),
  a.IF hh (Sm le_sup_right), <- Song.price_prod ω t s]
 refine price_eq ω (n3 _ v b.ok.1 (hg.sup hh)) (t.prod s) ?_
 have e:=qK7 v p p i
 have d:=join_panel' v p p j
 exact qK6 e d
end EllipticRank.Forge.Firing
end
section
open RankCircuits.NSA Pin21 RankCircuits.Growth
namespace EllipticRank.Forge
open FQ Gems RankCircuits NSA Growth Flow Press Engine
def pW (F:Frame):FMeasure F.K.V :=
 (FMeasure.count Finset.univ).density F.K.wt (λv _=>F.wt_nn v)
@[simp] theorem qyG (F:Frame) (f):
 (pW F).eval f = ∑ v,F.K.wt v*f v:=by simp[pW]
def cloud(z:Input):HMeasure z.loc:=(by refine(im (GB MB z.2 C2) _).pick ?_;exact(λρ=>pW ρ.2))
variable{z:Input}
instance:z.G.ModMass (cloud z):=by
 have:0<=HMeasure.mass (cloud z)/\HMeasure.mass (cloud z)<=z.l:=by
  (refine (askWire (GB MB z.f C2) _ (d:=?_)).use ?_;(constructor;(apply andV;(apply leAt;exact C2;(apply K1;apply Y1;apply Y1;apply W1;(apply Q2;apply Y1;apply W1;exact UF);(apply K1;apply Y1;apply W1;exact UF;rfl;rfl);rfl;rfl));(apply leAt;(apply K1;apply Y1;apply Y1;apply W1;(apply Q2;apply Y1;apply W1;exact UF);(apply K1;apply Y1;apply W1;exact UF;rfl;rfl);rfl;rfl);(apply K1;apply Y1;apply W1;exact UF;rfl;rfl))));rintro ⟨_,F⟩);simp [FMeasure.mass];exact ⟨dd2 (λi _=>F.wt_nn i),F.wt_le⟩
 exact⟨by (apply dcL ((dbR z).2.2.2.2) <;> linarith only[this.2,(dbR z).2.2.2.1,this.1])⟩
instance:ZF (modes z):=by
 have:HFinite (modes z):=by (refine (askWire (GB MB z.f C2) _).use ?_;rintro ⟨_,cap0⟩);infer_instance
 apply (testable_iff_card _).mpr
 rw [show (hcard (modes z):(ND ℝ))=(hcard z.loc:(ND ℝ))+1 from by (refine (ask (GB MB z.f C2) _).use ?_;rintro ⟨_,cap0⟩);simp]
 (exact Grow.add (testable_card z.loc) Grow.rfl)
inductive Method (z:Input)
 | single (v:Mode z)
 | all
namespace Method
def apply (τ:Method z) (f:Mode z->z.G.R):z.G.R :=
 match τ with
 | .single v=>f v
 | .all=>reval (cloud z) λi=>f (hot z i)
variable(τ:Method z){f g:Mode z->z.G.R}
lemma zero:τ.apply (λ _=>0)=0:=by cases τ <;> simp[apply]
private lemma zgR {P:Probe} {i:P->z.loc} (hi:AD i):AD (λj=>hot z (i j)):=by
 apply M1;apply X1;apply X1
 exact constPlot;exact constPlot;exact hi
private lemma QJ (h:LD f):LD (λi=>f (hot z i)):=by
 exact T4 λP i hi=>h.map (zgR hi)
lemma mono (hf:LD f) (hg:LD g) (l:∀ v,f v<=g v):
   τ.apply f<=τ.apply g:=by
 cases τ with
 | single _=>exact l _
 | all=>unfold apply;exact reval_mono (cloud z) (QJ hf) (QJ hg) λ _=>l _
lemma add (hf:LD f) (hg:LD g):
  τ.apply (λv=>f v+g v)=τ.apply f+τ.apply g:=by
 cases τ
 · rfl
 ·exact reval_add (cloud z) (QJ hf) (QJ hg)
lemma sub (hf:LD f) (hg:LD g):
  τ.apply (λv=>f v - g v)=τ.apply f - τ.apply g:=by
 cases τ
 · rfl
 ·exact reval_sub (cloud z) (QJ hf) (QJ hg)
def source:(Arr (((Arr (modes z) Oracle.Read))) Oracle.Read) :=
 match τ with
 | .single v=>(by refine (im (GB (GB MB z.2 C2) v (Q2 (Y1 W1 UF))) _).pick ?_;exact (λρ r=>r ρ.2))
 | .all=>opack λr=>Oracle.blend (cloud z) (opack λi=>r (hot z i))
lemma reads {ω:Oracle.Eye} (r:(Arr (modes z) Oracle.Read))
   (h:∀ v,Reads z ω (r v) (f v)):
   Reads z ω (τ.source r) (τ.apply f):=by
 cases τ with
 | single v =>
   rw [show (single v).source r=r v from by unfold source;(refine (askWire (GB (GB (GB MB z.f C2) v (Q2 (Y1 W1 UF))) r (Q2 (Y1 (Y1 W1 (Q2 (Y1 W1 L2))) (Q2 (Y1 (Y1 W1 C2) C2))))) _).use ?_;rintro ⟨⟨⟨_,cap0⟩,v⟩,r⟩);rfl]
   exact h v
 | all =>
   let t:=opack λi=>r (hot z i)
   rw [show all.source r=Oracle.blend (cloud z) t from by unfold source;(refine (askWire (GB (GB MB z.f C2) r (Q2 (Y1 (Y1 W1 (Q2 (Y1 W1 UF))) (Q2 (Y1 (Y1 W1 C2) C2))))) _ (d := ?_)).use ?_;(constructor;(apply eqV;(apply K1;(iterate 4 apply Y1);apply W1;(apply Q2;apply Y1;apply Y1;apply W1;(apply Q2;apply Y1;apply W1;exact L2);(apply Q2;apply Y1;apply Y1;apply W1;apply C2;apply C2));(apply Q2;apply Y1;apply Y1;apply W1;apply C2;apply C2);(apply packInterD;(case hi=>(apply Q2;apply Y1;apply Y1;apply W1;(apply Q2;apply Y1;apply W1;exact L2);(apply Q2;apply Y1;apply Y1;apply W1;apply C2;apply C2)));(case hj=>(apply Q2;apply Y1;apply Y1;apply W1;apply C2;apply C2));(case k=>exact λρ=>Oracle.blendStd (pW ρ.1.1.2) (λi=>ρ.2 (some i)));(case hf=>intro;(apply K1;(iterate 4 apply Y1);apply W1;(apply Q2;apply Y1;apply Y1;apply W1;(apply Q2;apply Y1;apply W1;exact C3);(apply Q2;apply Y1;apply Y1;apply W1;apply C2;apply C2));(apply Q2;apply Y1;apply Y1;apply W1;apply C2;apply C2);(apply K1;(iterate 4 apply Y1);apply W1;(apply Q2;apply Y1;apply W1;(apply Q2;apply Y1;apply W1;exact C3));(apply Q2;apply Y1;apply Y1;apply W1;(apply Q2;apply Y1;apply Y1;apply W1;(apply Q2;apply Y1;apply W1;exact C3);(apply Q2;apply Y1;apply Y1;apply W1;apply C2;apply C2));(apply Q2;apply Y1;apply Y1;apply W1;apply C2;apply C2));(apply K1;apply Y1;apply W1;(apply Q2;apply Y1;apply W1;exact C3);rfl;rfl);(apply K1;apply Y1;apply W1;exact C3;rfl;rfl);rfl;rfl);(apply packInterD;(case hi=>(apply Q2;apply Y1;apply W1;exact C3));(case hj=>(apply Q2;apply Y1;apply Y1;apply W1;apply C2;apply C2));(case k=>exact λρ=>ρ.1.2 (some ρ.2));(case hf=>intro;(apply K1;(iterate 4 apply Y1);apply W1;(apply Q2;apply Y1;apply W1;exact KF C3);(apply Q2;apply Y1;apply Y1;apply W1;apply C2;apply C2);exact L2;(apply K1;apply Y1;apply Y1;apply W1;exact KF C3;exact UF;rfl;rfl);rfl;rfl));rfl;rfl);rfl;rfl));rfl;rfl);exact UF;rfl;rfl);(apply K1;(iterate 4 apply Y1);apply W1;(apply Q2;apply Y1;apply Y1;apply W1;(apply Q2;apply Y1;apply W1;exact L2);(apply Q2;apply Y1;apply Y1;apply W1;apply C2;apply C2));(apply Q2;apply Y1;apply Y1;apply W1;apply C2;apply C2);(apply K1;(iterate 4 apply Y1);apply W1;(apply Q2;apply Y1;apply W1;(apply Q2;apply Y1;apply W1;exact L2));(apply Q2;apply Y1;apply Y1;apply W1;(apply Q2;apply Y1;apply Y1;apply W1;(apply Q2;apply Y1;apply W1;exact L2);(apply Q2;apply Y1;apply Y1;apply W1;apply C2;apply C2));(apply Q2;apply Y1;apply Y1;apply W1;apply C2;apply C2));(apply K1;apply Y1;apply W1;(apply Q2;apply Y1;apply W1;exact L2);rfl;rfl);(apply K1;apply Y1;apply W1;exact L2;rfl;rfl);rfl;rfl);(apply packInterD;(case hi=>(apply Q2;apply Y1;apply W1;exact L2));(case hj=>(apply Q2;apply Y1;apply Y1;apply W1;apply C2;apply C2));(case k=>exact λρ=>ρ.1.2 (some ρ.2));(case hf=>intro;(apply K1;(iterate 4 apply Y1);apply W1;(apply Q2;apply Y1;apply W1;exact C3);(apply Q2;apply Y1;apply Y1;apply W1;apply C2;apply C2);exact L2;(apply K1;apply Y1;apply Y1;apply W1;exact C3;exact UF;rfl;rfl);rfl;rfl));rfl;rfl);rfl;rfl)));intro ρ);rfl]
   refine reads_blend _ _ (f:=λi=>f (hot z i)) (λi => ?_)
   rw [show t i=r (hot z i) from opack_apply (f:=λj=>r (hot z j)) (by exact T4 λP j hj=>(G4 r).map (zgR hj)) i]
   exact h _
end Method
structure Lab (z:Input) where
 ω:Oracle.Eye
 τ:Method z
open Firing
lemma zgM {P:Probe} {x y:P->Oracle.Read} (hx:AD x) (hy:AD y):
  AD (λi=>x i - y i):=by
 have h:IsInternal (λz:ProdObj Oracle.Read Oracle.Read=>ifst z - isnd z):=by
  refine fixed_internal (λj=>rep_prod (Oracle.rep_read j) (Oracle.rep_read j)) Oracle.rep_read
   _ (λz w=>z.1 w - z.2 w) ?_
  intro j z Z hz
  exact rep_arrLift (rep_std j Oracle.World) (λx y:ℝ=>x-y)
   (rep_ifst (Oracle.rep_read _) (Oracle.rep_read _) hz)
   (rep_isnd (Oracle.rep_read _) (Oracle.rep_read _) hz)
 simpa only[ifst_ipair,isnd_ipair] using h.legal.map (constMap₂ legal_ipair hx hy)
private lemma zg7 {P:Probe} {v:P->Mode z} {x:P->Bed z} {t:∀ i,Song (x i) (v i)}
  (hv:AD v) (hx:AD x) (ht:AD t):AD (λi=>(t i).reader):=by
 apply zgM
 · (apply M1;(iterate 4 apply X1);exact constPlot;exact constPlot;(apply M1;(iterate 2 apply X1);exact constPlot;exact constPlot;exact hx);exact hv;(apply M1;(iterate 4 apply X1);exact constPlot;exact constPlot;exact hv;exact hx;exact ht))
 · (apply M1;(iterate 4 apply X1);exact constPlot;exact constPlot;(apply M1;(iterate 2 apply X1);exact constPlot;exact constPlot;exact hx);exact hv;(apply M1;(iterate 4 apply X1);exact constPlot;exact constPlot;exact hv;exact hx;(apply M1;(iterate 3 apply X1);exact constPlot;exact constPlot;exact hv;exact hx)))
private lemma zg6 {P:Probe} {v:P->Mode z} {s:P->HFinset (keys (abc z))}
  (hv:AD v) (hs:AD s):AD (λi=>shelf (v i) (s i)):=by
 dsimp only [shelf,Pin21.Image.pick,GB,fgS]
 exact M1 _ _ _ (X1 _ _ (X1 _ _ (C4 _ P) hv) hs)
private lemma zgW {P:Probe} {v:P->Mode z} {s:P->HFinset (keys (abc z))}
  (hv:AD v) (hs:AD s):AD (λi=>rack (v i) (s i)):=by
 dsimp only [rack,Pin21.Image.pick,GB,fgS]
 exact M1 _ _ _ (X1 _ _ (X1 _ _ (C4 _ P) hv) hs)
private lemma zg5 {P:Probe} {v:P->Mode z} {s:P->HFinset (keys (abc z))}
  (hv:AD v) (hs:AD s):AD (λi=>room (v i) (s i)):=by
 (apply M1;(iterate 3 apply X1);exact constPlot;(apply Transfer.Prog.plot_readType;(iterate 2 apply X1);exact constPlot;exact constPlot;exact hs);exact constPlot;exact zg6 hv hs)
private lemma zgV {P:Probe} {v:P->Mode z} {x:P->Bed z} {g:P->Guard (abc z)} {p:∀ i,Firing (x i)}
  (hv:AD v) (hx:AD x) (hg:AD g) (hp:AD p):AD (λi=>(p i).panel (v i) (g i)):=by
 dsimp only [Firing.panel,Pin21.Image.pick,GB,fgG]
 exact M1 _ _ _ (X1 _ _ (X1 _ _ (X1 _ _ (X1 _ _ (C4 _ P) hx) hp) hv) hg)
lemma zP {P:Probe} {v:P->Mode z} {g:P->Guard (abc z)}
  (hv:AD v) (hg:AD g):AD (λi=>invoice (v i) (g i)):=by
 have hs:AD (λi=>root (g i)):=by (apply M1;(iterate 2 apply X1);exact constPlot;exact constPlot;exact hg)
 have hx:=zg5 hv hs
 exact zg7 hv hx (zgV hv hx hg (zgW hv hs))
namespace Lab
abbrev single(ω:Oracle.Eye) (v:Mode z):Lab z:=⟨ω,.single v⟩
abbrev cold(z:Input):=single Oracle.master (Press.cold z)
abbrev hot(z:Input):Lab z:=⟨Oracle.master,.all⟩
variable(L:Lab z)
def cost(g:Guard (abc z)):=L.τ.apply λv=>charge L.ω v g
end Lab
def Method.bill (τ:Method z) (g:Guard (abc z)) :=
 τ.source (opack λv=>invoice v g)
lemma Method.zgH (τ:Method z) {P:Probe} {g:P->Guard (abc z)} (hg:AD g):AD (λi=>τ.bill (g i)):=by
 apply (G4 τ.source).map
 apply plot_opack constPlot constPlot
 refine A4 λQ r v hv => ?_
 exact zP hv (hg.reindex r)
namespace Lab
variable(L:Lab z){g h:Guard (abc z)}
lemma reads (hg:(stock z).Ok g):
  Reads z L.ω (L.τ.bill g) (L.cost g):=by
 refine L.τ.reads _ (f:=λv=>charge L.ω v g) (λv => ?_)
 rw [opack_apply (f:=λv=>invoice v g) (by exact T4 λP u hu=>zP hu constPlot) v]
 exact Firing.reads _ _ hg
lemma legal_cost:LD (λg (_:(stock z).Ok g)=>L.cost g):=by
 refine T4 λP g hg => ?_
 refine A4 λJ s h hh => ?_
 have h':=hg.reindex s
 exact plot_reads (r:=λi=>L.τ.bill (g (s i))) (L.τ.zgH h') (λi=>L.reads (h i))
end Lab
lemma legal_charge (ω:Oracle.Eye) {g} (hg:(stock z).Ok g):
  LD λv=>charge ω v g:=by
 refine T4 λP v hv => ?_
 exact plot_reads (r:=λi=>invoice (v i) g) (zP hv constPlot) (λi=>Firing.reads ω _ hg)
namespace Lab
variable(L:Lab z){g h:Guard (abc z)}
lemma mono (hg:(stock z).Ok g) (hh:(stock z).Ok h)
  (l:∀ v,charge L.ω v g<=charge L.ω v h):
  L.cost g<=L.cost h :=
 L.τ.mono (legal_charge _ hg) (legal_charge _ hh) l
lemma compare (hg:(stock z).Ok g) (hh:(stock z).Ok h)
  (e:∀ v (x:Bed z) (p:Firing x),p.panel v g<=p.panel v h):
  L.cost g<=L.cost h :=
 L.mono hg hh λv=>Firing.compare _ _ hg hh (e v)
lemma cost_add (hg:(stock z).Ok g) (hh:(stock z).Ok h):
  L.cost g+L.cost h=L.τ.apply λv=>charge L.ω v g+charge L.ω v h :=
 (L.τ.add (legal_charge _ hg) (legal_charge _ hh)).symm
end EllipticRank.Forge.Lab
end
end OAI.NumberTheory
end
noncomputable section
open OAI.NumberTheory.RankCircuits renaming NSA.Obj-> SB,NSA.Pin21.ask-> AB,NSA.fixed-> ND,NSA.Legal-> LD,NSA.Plot-> AD,NSA.Scale-> TD
namespace OAI
namespace NumberTheory
section
open RankCircuits.NSA.Plot renaming reindex->qi
open RankCircuits.NSA.Plot renaming app->qa
open RankCircuits.NSA renaming plot_fun->qf
open RankCircuits.NSA.Transfer.Prog renaming plot_read->qr
open RankCircuits.NSA.Transfer.Prog renaming plot_push->qs
open RankCircuits.NSA.Transfer.Prog renaming empty->qe
open RankCircuits.NSA renaming legal_auto->ql
open RankCircuits.NSA renaming plot_proof->qp
section
open RankCircuits.NSA.Pin21 RankCircuits.NSA Pin21
namespace EllipticRank
namespace PlateBuild
open RankCircuits NSA Growth Engine HX Little Scale
variable{D G:TD}{kx:Sig G}{C:HX G kx}{h:D<=G}{X:C.Obj}{p:Plate h X}{A B R T:Wire D}
open scoped Classical
section
variable(I:Type)
def address(n:ℕ):qCx.Key:=⟨.unit,0,⟨⟨0,0,n,.inl 0⟩,.inl 0⟩⟩
def y9:I-> qCx.Key :=
 if h:Finite I then
  letI:=h;letI:=Fintype.ofFinite I
  λi=>address (Fintype.equivFin I i)
 else λ _=>address 0
lemma zz8 [Finite I]:Function.Injective (y9 I):=by
 let:=Fintype.ofFinite I
 intro i j e
 simp [y9,show Finite I from inferInstance,address] at e
 exact(Fintype.equivFin I).injective (Fin.ext (HY (λk:qCx.Key=>k.store.owner.nonce) e))
def plate:qCx.Expr I :=
 letI:∀ k:qCx.Key,Zero (qCx.Coef k.tag I):=λ _=>inferInstanceAs (Zero (I->ℤ))
 if h:Finite I then
  letI:=h;letI:=Fintype.ofFinite I
  ⟨λk i=>if y9 I i=k then 1 else 0,
   Trunc.mk ⟨Finset.univ.val.map (y9 I),by
    intro k
    simp
    apply or_iff_not_imp_left.mpr;intro h
    funext i
    exact BJ (λe=>h ⟨i,e⟩)⟩⟩
 else 0
end
def VJ(I:SB.{0}):(Arr I (keys letters)):=(by refine(im (ad start I) _).pick ?_;exact(λρ=>y9 ρ.2))
def stamp(I:SB.{0}):Expr (tgt I):=(by refine(im (ad start I) _).pick ?_;exact(λρ=>plate ρ.2))
variable{I:SB.{0}}
lemma zDu [hi:HFinite I] (k t j) (i:I):
  dot ((stamp I).row k t j) i∈D.intRing:=by
 have e:dot ((stamp I).row k t j) i=0\/dot ((stamp I).row k t j) i=1:=by
  (have hf:IsHFinite I:=hi.out;revert hf;refine (AB (ad (ad (ad (ad (ad start I) k) t) j) i) _).use ?_;rintro ⟨⟨⟨⟨⟨_,I⟩,k⟩,t⟩,j⟩,i⟩ hi)
  change Finite I at hi
  change (plate I ⟨k,t,j⟩ i=0\/plate I ⟨k,t,j⟩ i=1)
  simp only [plate,dif_pos hi]
  change (if _ then _ else _)=_\/(if _ then _ else _)=_
  split <;> simp
 rcases e with h|h <;> simp[h]
lemma zDv [hi:HFinite I] (k:Key letters) (i:I):
   dot ((stamp I).row k.tag k.time k.store) i =
    if VJ I i=k then 1 else 0:=by
 have hf:IsHFinite I:=hi.out
 split
 · rename_i e
   revert hf e
   refine (AB (ad (ad (ad start I) k) i) _).use ?_
   rintro ⟨⟨⟨_,I⟩,k⟩,i⟩ h e
   change Finite I at h
   change y9 I i=k at e
   change plate I k i=1
   simp only [plate,dif_pos h]
   change (if y9 I i=k then (1:ℤ) else 0)=_
   simp [e]
 · rename_i e
   revert hf e
   refine (AB (ad (ad (ad start I) k) i) _).use ?_
   rintro ⟨⟨⟨_,I⟩,k⟩,i⟩ h e
   change Finite I at h
   change y9 I i≠k at e
   change plate I k i=0
   simp only [plate,dif_pos h]
   change (if y9 I i=k then (1:ℤ) else 0)=_
   simp[e]
lemma zDx [HFinite I] (k:Key letters) (m:k∈(stamp I).support):
  ∃ i,VJ I i=k:=by
 by_contra! e
 apply Expr.mem_support.mp m
 exact RM (λi=>by simp[zDv,e])
lemma zIc (i:I):Key.time (VJ I i)=0:=by
 (refine(AB (ad (ad start I) i) _).use ?_;rintro⟨⟨_,I⟩,i⟩);change(y9 I i).time=0;unfold y9;split <;> rfl
lemma qRv [hi:HFinite I]:Function.Injective (VJ I):=by
 intro x y e;(have hf:IsHFinite I:=hi.out;revert hf e;refine(AB (ad (ad (ad start I) x) y) _).use ?_;rintro⟨⟨⟨_,I⟩,x⟩,y⟩ e hi);change Finite I at hi;exact zz8 I e
def trays (I:SB.{0}):(Arr I (HFinset (keys letters))) :=
 (by refine(im (ad start I) _).pick ?_;exact(λρ i=>{y9 ρ.2 i}))
lemma zJW(i:I):trays I i = {VJ I i}:=by (refine(AB (ad (ad start I) i) _).use ?_;rintro⟨⟨_,I⟩,i⟩);rfl
lemma zDw [D.Small I]:D.Light (stamp I).support:=by
 have:=D.small_hFinite I
 refine light_mono (light_gather (f:=trays I) (λ _=>by rw [zJW];infer_instance)) ?_
 intro k m
 obtain ⟨i,rfl⟩:=zDx k m
 exact(mem_gather inferInstance).mpr ⟨i,by simp[zJW]⟩
def generic (p:Plate h X) (A:Wire D):W0 p A :=
 ⟨stamp A.ix,by
  have:=D.small_hFinite A.ix
  refine ⟨⟨zDw,?_⟩,λk t j=>z9.mpr (zDu k t j)⟩
  intro k m
  obtain ⟨i,rfl⟩:=zDx k m
  exact⟨trivial,by rw[zIc];(exact J2 _ _)⟩⟩
lemma qO2:LD (generic p):=by unfold generic;exact λI=>qf λJ r x a=>plot_subtype_mk (h:=λi=>(generic p (x i)).2) (qr ((_:PUnit.{1})×Type) (λρ=>Alphabet.Expr qCx ρ.2) (λρ=>plate ρ.2) (qs PUnit.{1} (λρ=>Type) (ql qe J) (qa (Wire.legal_ix J) ‹AD x›)))
abbrev rX(A:Wire D):Line A:=VJ A.ix
lemma zt9:
  scan (rX A) (generic p A)=Hom.id _:=by
 have:=D.small_hFinite A.ix
 suffices form (rX A) (generic p A)=Little.id A by rw [scan,this,run_id]
 refine MatZ.eq_of_entries λi j=>Subtype.ext ?_
 simp [kJ,rX,generic,zDv,qRv.eq_iff,Little.id,
  MatZ.id_entry,apply_ite]
end EllipticRank.PlateBuild
end
namespace EllipticRank.PlateBuild
open RankCircuits.NSA.Pin21 RankCircuits NSA Growth Engine HX Little Scale
variable{D G:TD}{kx:Sig G}{C:HX G kx}{h:D<=G}{X:C.Obj}{p:Plate h X}{A B R T:Wire D}
section
variable{I:SB.{0}}[D.Small I][G.Small I](u:I->(on h X R).Sub)
def inter:(on h X R).Sub :=
 (run h X (diag I R)).preimage
  ((onPi h X (λ _:I=>R) (by exact λI_1=>qf λJ r x a=>ql R J)).hom.preimage (.pi u))
lemma qPd:LD (@inter D G kx C h X):=by
 refine T4 λ _ R hR=>A4 λ _ r I hI=>A4 λ _ s m hm =>
  A4 λ _ t n hn=>A4 λT v U hU => ?_
 have a:=(((hR.reindex r).reindex s).reindex t).reindex v
 have b:=((hI.reindex s).reindex t).reindex v
 have c:=(hm.reindex t).reindex v
 have d:=hn.reindex v
 have w:AD (λi:T=>λ _:I (s (t (v i)))=>R (r (s (t (v i))))) :=
  A4 λ _ z _ _=>a.reindex z
 have lp:=((legal_on T).app (E5 (λ _:T=>h))).app (C4 X T)
 have pa:=lp.app a
 have pp:=((Little.legal_pi.map b).app c).app w
 have pb:=lp.app pp
 have piw:AD (λi:T=>λ _:I (s (t (v i)))=>on h X (R (r (s (t (v i)))))) :=
  A4 λ _ z _ _=>pa.reindex z
 have pc:=((Obj.legal_pi.map b).app d).app piw
 have rr:=(((((legal_run T).app (E5 (λ _:T=>h))).app (C4 X T)).app a).app pp).app
  (((legal_diag.map b).app c).app a)
 have hp:=(((((legal_onPi.map b).app (E5 (λ _:T=>h))).app
  (C4 X T)).app c).app d).app w
 have ir:=((Obj.Iso.legal_hom.map pb).app pc).app (hp.app
  (E5 (λi:T=>(PW (X:= (I (s (t (v i)))).El) (R (r (s (t (v i)))))))))
 exact (((Hom.legal_preimage.map pa).app pb).app rr).app
  ((((Hom.legal_preimage.map pb).app pc).app ir).app
   ((((Obj.Sub.legal_pi.map b).app d).app piw).app hU))
lemma zHN (t:∀ i,p.Tight (u i)) (hu:LD u):
  p.Tight (inter u) :=
 p.tight_preimage _ (p.tight_pi (by exact λI_1=>qf λJ r x a=>ql R J) hu t)
lemma mem_inter (a:(on h X R).El ⊤) (hu:LD u):
  ((inter u).contains a) ↔ ∀ i,((u i).contains a):=by
 rw [inter,G5,G5,Obj.Sub.mem_pi (hA:=PW (on h X R)) (hU:=hu)]
 apply forall_congr';intro i
 erw [←run_eval h X (W:=λ _:I=>R) (PW R), <-Hom.comp_apply,←run_comp,diag,eval_tuple,run_id,ddH]
 all_goals exact PW _
end
variable(l:Line R)
def sol (g:File p):(on h X R).Sub :=
 haveI:=OB g.prop.1
 haveI:=(OB g.prop.1).mono h
 inter λi=>test l ⟨PE g.val i,g.prop.2 _ (VW ..)⟩
private lemma zso {T:Probe} {z:T->File p} (hz:AD z):
   AD (λi=>Rows (z i).val):=by
 apply Transfer.Prog.plot_readType
 apply X1
 · exact C4 _ _
 · apply M1
   apply X1
   · exact C4 _ _
   ·exact plot_val hz
private lemma qSJ {T:Probe} {z:T->File p} (hz:AD z):
  AD (λi=>PE (z i).val):=by
 apply M1
 apply X1
 · exact C4 _ _
 ·exact plot_val hz
lemma qQl:LD (@sol D G kx C h X p):=by
 refine T4 λ _ _ hR=>A4 λ _ r _ hl=>A4 λT s g hg => ?_
 refine ((((qPd.map ((hR.reindex r).reindex s)).app (zso hg)).app
  (E5 (λi=>OB (g i).prop.1))).app
   (E5 (λi=>(OB (g i).prop.1).mono h))).app
    (A4 λU t _ hi => ?_)
 exact ((legal_test.map (((hR.reindex r).reindex s).reindex t)).app
  ((hl.reindex s).reindex t)).app (plot_subtype_mk
   ((((legal_ieval.map (zso (hg.reindex t))).app (C4 (claims letters) U)).app
    (qSJ (hg.reindex t))).app hi))
private lemma qNM (g:File p):
  LD (λi:Rows g.val=>test l ⟨PE g.val i,g.prop.2 _ (VW ..)⟩):=by
 exact T4 λT _ hi=>(((legal_test T).app (C4 R T)).app (C4 l T)).app
  (plot_subtype_mk ((G4 (PE g.val)).map hi))
lemma J8 (g:File p):p.Tight (sol l g):=by
 have:=OB g.prop.1
 have:=(OB g.prop.1).mono h
 unfold sol;exact zHN _ (λi=>zHV ..) (qNM l g)
lemma mem_sol {g:File p} {a:(on h X R).El ⊤}:
   ((sol l g).contains a) ↔ ∀ c:Safe p,c.val∈g.val->((test l c).contains a):=by
 have:=OB g.prop.1
 have:=(OB g.prop.1).mono h
 rw [sol,mem_inter _ _ (qNM l g)]
 constructor
 · rintro h ⟨c,_⟩ m
   obtain ⟨i,e⟩:=zsj m
   change _=c at e;subst c
   exact h i
 ·exact λh i=>h _ (VW ..)
def sV(p:Plate h X):File p:=⟨⊥,(budget p).OG⟩
def merge(g k:File p):File p:=⟨_,g.prop.sup k.prop⟩
def unit(c:Safe p):File p:=⟨_,((budget p).zai _).mpr c.prop⟩
lemma sol_anti {g k:File p} (e:g<=k):sol l k <= sol l g:=by
 rw [Obj.Sub.le_iff]
 intro x hx
 rw [mem_sol] at hx ⊢
 exact λc h=>hx c (e h)
lemma zAK:sol l (sV p) = ⊤ := by
 apply Obj.Sub.ext;intro a;simp[mem_sol,sV]
lemma AH (g k:File p):sol l (merge g k)=sol l g⊓sol l k:=by
 apply Obj.Sub.ext;intro a;simp[mem_sol,merge,or_imp,forall_and]
lemma BQ (c:Safe p):sol l (unit c)=test l c:=by
 apply Obj.Sub.ext;intro a;simp[mem_sol,unit,Subtype.val_inj]
lemma Rh (a:(on h X R).El ⊤) (c:Safe p)
  (x:W0 p A) {r:Sensor (port A)} {d}
  (e:see r d x.val=c.val):
  ((test l c).contains a)↔((qjk p A r).contains (scan l x a)):=by
 rw[EL _ _ _ e,G5]
lemma seen {a:(on h X R).El ⊤} {g:File p}
  (x:W0 p A) {r:Sensor (port A)} {d}
  (s:see r d x.val∈g.val) (ha:((sol l g).contains a)):
  ((qjk p A r).contains (scan l x a)) :=
 (Rh l a ⟨_,g.prop.2 _ s⟩ x rfl).mp ((mem_sol l).mp ha _ s)
lemma zAM (m:Line T) (g:File p) (f:(HX.Hom (on h X T) (on h X R)))
  (nat:∀ c:Safe p,c.val∈g.val->scan m (parse c)=(scan l (parse c)).comp f):
  sol m g=f.preimage (sol l g):=by
 apply Obj.Sub.ext;intro a
 rw [G5,mem_sol,mem_sol]
 apply forall_congr';intro c
 apply imp_congr_right;intro s
 rw[test,test,nat c s,G5,G5,Hom.comp_apply]
end EllipticRank.PlateBuild
section
open RankCircuits.NSA.Pin21
namespace EllipticRank.PlateBuild
open RankCircuits.NSA.Pin21 RankCircuits NSA Growth Engine HX Little Scale
variable{D G:TD}{kx:Sig G}{C:HX G kx}{h:D<=G}{X:C.Obj}{p:Plate h X}{A B R T:Wire D}
open scoped Classical
lemma zsg {I:SB} (S:HFinset I):Function.Injective (PE S):=by
 intro i j e
 (revert e;refine(AB (ad (ad (ad (ad start I) S) i) j) _).use ?_;rintro⟨⟨⟨⟨_,I⟩,S⟩,i⟩,j⟩ e);exact S.equivFin.symm.injective (Subtype.ext e)
lemma qmH (x:W0 p A) (i) (k:Key letters) (g:k∉x.val.support):
  cell x i k=0:=by
 simp [Expr.mem_support] at g
 exact Subtype.ext (by simp[cell,g])
def rJ (t:Rack D) (m:Line T) (P:T.ix->Prop) (hq:LD P):
  Arr T (span t) :=
 ⟨λi j=>if P j/\line t i=m j then 1 else 0,by exact λI=>qf λJ r x a=>qf λJ_1 r x_1 a=>plot_ite (qa (qa (legal_and J_1) (qa (hq J_1) ‹AD x_1›)) (qa (qa (qa (legal_internal_eq J_1) (ql (keys letters) J_1)) (qa (G4 (line t) J_1) (qi ‹AD x› r))) (qa (G4 m J_1) ‹AD x_1›))) (ql 1 J_1) (ql 0 J_1)⟩
lemma qD0 (t:Rack D) (m:Line T) (P:T.ix->Prop)
   (x:W0 p A) (h:x.val.support<=t.val)
   (i j) (y:P j) (hq:LD P):
   ((form (line t) x).comp (rJ t m P hq)) i j=cell x i (m j):=by
 rw [MatZ.comp_entry]
 by_cases e:m j∈t.val
 · obtain ⟨k,w⟩:∃ k,line t k=m j:=zsj e
   rw [Integer.sum_eq_single k _ ?_ ?_]
   · simp [rJ,y,w,form]
   · intro k' g
     have u:line t k'≠m j:=λe=>g (zsg _ (e.trans w.symm))
     simp [rJ,u]
   · exact λI=>qf λJ r x_1 a=>qa (qa (Integer.legal_mul J) (qa (qa (qa (qa (qa (qa (qa (MatZ.legal_entry J) (ql A.ix J)) (ql (span t).ix J)) (qp λi=>A.small)) (qp λi=>(span t).small)) (ql (form (line t) x) J)) (ql i J)) ‹AD x_1›)) (qa (qa (qa (qa (qa (qa (qa (MatZ.legal_entry J) (ql (span t).ix J)) (ql T.ix J)) (qp λi=>(span t).small)) (qp λi=>T.small)) (ql (rJ t m P hq) J)) ‹AD x_1›) (ql j J))
 · rw [qmH _ _ _ (λs=>e (h s))]
   have u (k):line t k≠m j:=λz=>e (by rw [←z];exact VW ..)
   simp[rJ,u]
abbrev qU(t:Rack D) (m:Line T):Arr T (span t):=rJ t m (λ _=>True) (PW True)
lemma iX (m:Line T) {t:Rack D} (x:W0 p A)
  (s:x.val.support<=t.val):
  scan m x=(scan (line t) x).comp (run h X (qU t m)):=by
 unfold scan;rw [←run_comp]
 exact HY _ (MatZ.eq_of_entries λi j=>(qD0 _ m (λ _=>True) _ s i j trivial (PW True)).symm)
instance:SemilatticeSup (Rack D):=Subtype.semilatticeSup λ _ _=>light_sup
def e5(x:W0 p A):Rack D:=⟨_,x.prop.1.1⟩
lemma qPj:LD (@e5 D G kx C h X p):=by unfold e5;exact λI=>qf λJ r x a=>qf λJ_1 r x_1 a=>plot_subtype_mk (qr ((ρ:(ρ:(_:PUnit.{1})×Alphabet)×ρ.2.Target)×Alphabet.Expr ρ.1.2 ρ.2) (λρ=>Finset (Alphabet.Key ρ.1.1.2)) (λρ=>DFinsupp.support ρ.2) (qs ((ρ:(_:PUnit.{1})×Alphabet)×ρ.2.Target) (λρ=>Alphabet.Expr ρ.1.2 ρ.2) (qs ((_:PUnit.{1})×Alphabet) (λρ=>ρ.2.Target) (ql _ J_1) (qa (qPP J_1) (qi ‹AD x› r))) (plot_val ‹AD x_1›)))
def uses:(Arr (claims letters) (HFinset (keys letters))) :=
 (by refine(im start _).pick ?_;exact(λρ c=>DFinsupp.support c.expr))
lemma zLs (c:Safe p):uses c.val=(e5 (parse c)).val:=by
 change _=(cx c.val).support
 generalize c.val=b;(refine(AB (ad start b) _).use ?_;rintro⟨_,b⟩);rfl
def spine (g:File p):Rack D :=
 ⟨splice g.val uses,light_splice g.prop.1 (λc s=>by
  let k:Safe p:=⟨c,g.prop.2 _ s⟩
  change D.Light (uses k.val)
  rw[zLs];exact(e5 (parse k)).prop)⟩
lemma MU:LD (@spine D G kx C h X p):=by unfold spine;exact λI=>qf λJ r x a=>plot_subtype_mk (qr ((ρ:(ρ:(_:(_:PUnit.{1})×Type 1)×Type 1)×Finset ρ.1.2)×(ρ.1.1.2->Finset ρ.1.2)) (λρ=>Finset ρ.1.1.2) (λρ=>Finset.biUnion ρ.1.2 ρ.2) (qs ((ρ:(_:(_:PUnit.{1})×Type 1)×Type 1)×Finset ρ.1.2) (λρ=>ρ.1.1.2->Finset ρ.1.2) (qs ((_:(_:PUnit.{1})×Type 1)×Type 1) (λρ=>Finset ρ.1.2) (ql _ J) (plot_val ‹AD x›)) (ql uses J)))
lemma leg {g:File p} (c:Safe p) (s:c.val∈g.val):e5 (parse c) <= spine g:=by
 intro j m;exact mem_splice.mpr ⟨_,s,by rw[zLs];exact m⟩
lemma qPV:LD (λr s:Rack D=>r⊔s):=by
 refine T4 λ _ r0 h=>A4 λP t s hs => ?_
 let r:=λi=>r0 (t i)
 have hr:AD r:=h.reindex t
 change AD (λi=>(r i).val⊔(s i).val)
 exact M1 ((ρ:(ρ:(_:Unit)×Type 1)×Finset ρ.2)×Finset ρ.1.2)
  (λρ=>Finset ρ.1.1.2) (λρ=>ρ.1.2 ∪ ρ.2)
  (X1 _ _ (X1 _ _
   (C4 (Transfer.Prog.push Unit (λ _=>Type 1) (ND (Type 1))
    Transfer.Prog.empty (keys letters)) P) (plot_val hr)) (plot_val hs))
lemma zAG (m:Line T) {g:File p} {t:Rack D}
  (s:spine g<=t):
  sol m g=(run h X (qU t m)).preimage (sol (line t) g) :=
 zAM _ _ _ _ (λc i=>iX m _ ((leg c i).trans s))
end EllipticRank.PlateBuild
end
namespace EllipticRank.PlateBuild
open RankCircuits.NSA.Pin21 RankCircuits NSA Growth Engine HX Little Scale
variable{D G:TD}{kx:Sig G}{C:HX G kx}{h:D<=G}{X:C.Obj}{p:Plate h X}{A B R T:Wire D}
section
variable{U V W:(on h X A).Sub}
lemma qJn (u:p.Tight U) (v:p.Tight V) (w:p.Tight W) (i:V<=W):
  p.length (U⊓W) - p.length (U⊓V)<=p.length W - p.length V:=by
 linarith only [p.length_modular u w,p.length_modular u v,
  p.length_mono (p.tight_sup u v) (p.tight_sup u w) (sup_le_sup_left i _)]
lemma qxY (f:Arr B A) (u:p.Tight U):
  p.length ((run h X f).preimage U) =
   p.length (run h X f).ker+p.length ((run h X f).range⊓U):=by
 have g:=p.length_split f (p.tight_preimage f u)
 rw [inf_eq_right.mpr ((run h X f).ker_le_preimage U),Hom.image_preimage] at g
 exact g.symm
lemma qJo (f:Arr B A) (v:p.Tight V) (w:p.Tight W) (i:V<=W):
  p.length ((run h X f).preimage W) - p.length ((run h X f).preimage V)<=p.length W - p.length V:=by
 rw [qxY f w,qxY f v,add_sub_add_left_eq_sub]
 exact qJn (p.tight_image _ (p.tight_top _)) v w i
end
def rank(p:Plate h X) {A:Wire D} (U:(on h X A).Sub) (_:p.Tight U):=p.length U
lemma legal_rank:LD (@rank D G kx C h X p):=p.legal_length
variable(l:Line R)
def height (g:File p):D.R :=
 p.length (A:=R) ⊤ - p.length (sol l g)
def reach (g:File p) (x:W0 p A):(on h X A).Sub :=
 (scan l x).image (sol l g)
lemma legal_height:LD (@height D G kx C h X p) :=
 show LD (λ(R:Wire D) (l:Line R) (g:File p) =>
  rank _ _ (p.tight_top R) - rank _ _ (J8 l g)) from by exact λI=>qf λJ r x a=>qf λJ_1 r x_1 a=>qf λJ_2 r_1 x_2 a=>qa (qa (Scale.legal_sub J_2) (qa (qa (qa (legal_rank J_2) (qi (qi ‹AD x› r) r_1)) (qa (Obj.Sub.legal_top J_2) (qa (qa (qa (legal_on J_2) (qp λi=>h)) (ql X J_2)) (qi (qi ‹AD x› r) r_1)))) (qp λi=>p.tight_top (x (ieval r (ieval r_1 i)))))) (qa (qa (qa (legal_rank J_2) (qi (qi ‹AD x› r) r_1)) (qa (qa (qa (qQl J_2) (qi (qi ‹AD x› r) r_1)) (qi ‹AD x_1› r_1)) ‹AD x_2›)) (qp λi=>J8 (x_1 (ieval r_1 i)) (x_2 i)))
lemma legal_reach:LD (@reach D G kx C h X p):=by unfold reach;exact λI=>qf λJ r x a=>qf λJ_1 r x_1 a=>qf λJ_2 r_1 x_2 a=>qf λJ_3 r_2 x_3 a=>qf λJ_4 r_3 x_4 a=>qa (qa (qa (qa (Hom.legal_image J_4) (qa (qa (qa (legal_on J_4) (qp λi=>h)) (ql X J_4)) (qi (qi (qi ‹AD x_1› r_1) r_2) r_3))) (qa (qa (qa (legal_on J_4) (qp λi=>h)) (ql X J_4)) (qi (qi (qi (qi ‹AD x› r) r_1) r_2) r_3))) (qa (qa (qa (qa (qQb J_4) (qi (qi (qi (qi ‹AD x› r) r_1) r_2) r_3)) (qi (qi (qi ‹AD x_1› r_1) r_2) r_3)) (qi (qi ‹AD x_2› r_2) r_3)) ‹AD x_4›)) (qa (qa (qa (qQl J_4) (qi (qi (qi ‹AD x_1› r_1) r_2) r_3)) (qi (qi ‹AD x_2› r_2) r_3)) (qi ‹AD x_3› r_3))
lemma zHR (g:File p) (x:W0 p A):p.Tight (reach l g x) :=
 p.tight_image _ (J8 ..)
lemma qHp (m:Line T) (g k:File p) (f:Arr R T)
  (e:sol l g=(run h X f).preimage (sol m k)):
  height l g<=height m k:=by
 simpa[height,e] using qJo f (J8 m k) (p.tight_top _) le_top
lemma zm4 (m:Line T) (g k:File p) (f:Arr R T) (x y:W0 p A)
  (e:sol l g=(run h X f).preimage (sol m k))
  (n:scan l x=(scan m y).comp (run h X f)):
  reach l g x<=reach m k y:=by
 rw [reach,reach,n,e,J5]
 exact Hom.image_mono _ (Hom.image_le.mpr AY)
def price(g:File p):=height (line (spine g)) g
def scope(g:File p) (x:W0 p A):=reach (line (spine g⊔e5 x)) g x
set_option synthInstance.maxSize 2048 in
lemma legal_price:LD (@price D G kx C h X p):=by unfold price;exact λI=>qf λJ r x a=>qa (qa (qa (legal_height J) (qa (legal_span J) (qa (MU J) ‹AD x›))) (qa (legal_line J) (qa (MU J) ‹AD x›))) ‹AD x›
lemma qQc:LD (@scope D G kx C h X p):=by unfold scope;exact λI=>qf λJ r x a=>qf λJ_1 r x_1 a=>qf λJ_2 r_1 x_2 a=>qa (qa (qa (qa (qa (legal_reach J_2) (qi (qi ‹AD x› r) r_1)) (qa (legal_span J_2) (qa (qa (qPV J_2) (qa (MU J_2) (qi ‹AD x_1› r_1))) (qa (qa (qPj J_2) (qi (qi ‹AD x› r) r_1)) ‹AD x_2›)))) (qa (legal_line J_2) (qa (qa (qPV J_2) (qa (MU J_2) (qi ‹AD x_1› r_1))) (qa (qa (qPj J_2) (qi (qi ‹AD x› r) r_1)) ‹AD x_2›)))) (qi ‹AD x_1› r_1)) ‹AD x_2›
lemma zHT(g:File p) (x:W0 p A):p.Tight (scope g x):=zHR ..
variable{g:File p}{x:W0 p A}{t:Rack D}
lemma qHl (s:spine g<=t):height l g<=height (line t) g :=
 qHp _ _ _ _ _ (zAG l s)
lemma DJ:height l g<=price g:=qHl l AY
lemma iW (s:spine g<=t):price g=height (line t) g :=
 UJ (qHl _ s) (DJ _)
lemma zmY (s:spine g<=t) (q:e5 x<=t):
  reach l g x<=reach (line t) g x :=
 zm4 _ _ _ _ _ _ _ (zAG l s) (iX l _ q)
lemma eH:reach l g x<=scope g x:=zmY l le_sup_left le_sup_right
lemma Qn (s:spine g<=t) (q:e5 x<=t):
  scope g x=reach (line t) g x :=
 UJ (zmY _ s q) (eH _)
lemma zi0:price (sV p)=0:=by
 simp[price,height,zAK]
lemma price_le {k:File p}
  (s:∀ {R:Wire D} (l:Line R),sol l k <= sol l g):price g<=price k :=
 (sub_le_sub_left (p.length_mono (J8 _ k) (J8 _ g) (s (line (spine g)))) _).trans (DJ _)
lemma price_mono:Monotone (@price D G kx C h X p) :=
 λ _ _ e=>price_le (λ _=>sol_anti _ e)
lemma ziZ (g k:File p):price (merge g k)<=price g+price k:=by
 let l:=line (spine (merge g k))
 refine le_trans ?_ (CZ (DJ l) (DJ l))
 rw [price]
 change height l (merge g k)<=_
 simp only [height,AH]
 linarith only [p.length_modular (J8 l g) (J8 l k),
  p.length_mono (p.tight_sup (J8 l g) (J8 l k)) (p.tight_top _) le_top]
lemma price_width (g:File p) (c:Safe p) (x:W0 p A) {d}
  (e:see (eye A) d x.val=c.val):
  price (merge g (unit c))=price g+p.length (scope g x):=by
 let k:=merge g (unit c)
 let t:=spine k⊔(spine g⊔e5 x)
 have s:spine g<=t:=le_sup_of_le_right le_sup_left
 have q:e5 x<=t:=le_sup_of_le_right le_sup_right
 rw [Qn s q,iW s,
  iW (show spine (merge g (unit c))<=t from le_sup_left),
  height,height,AH,BQ,EL _ _ _ e,qjl]
 let l:=line t
 have h:p.length (sol l g⊓(scan l x).preimage ⊥)+p.length (reach l g x) =
   p.length (sol l g):=p.length_split (form l x) (J8 ..)
 rw [←h]
 abel
lemma zuy (g:File p) (x:W0 p A) (f:Arr A B):
  scope g (via f x)=(run h X f).image (scope g x):=by
 let t:=spine g⊔(e5 x⊔e5 (via f x))
 have s:spine g<=t:=le_sup_left
 have a:e5 x<=t:=le_sup_of_le_right le_sup_left
 have b:e5 (via f x)<=t:=le_sup_of_le_right le_sup_right
 rw[Qn s b,Qn s a,reach,reach,zug,J5]
end EllipticRank.PlateBuild
end
end OAI.NumberTheory
end
noncomputable section
open OAI.NumberTheory.RankCircuits renaming NSA.Obj.El-> UB,NSA.Obj-> SB,NSA.Pin21.start-> MB,NSA.Pin21.extend-> GB,NSA.fixed-> ND,NSA.Legal-> LD,NSA.Plot-> AD,NSA.Scale-> TD,NSA.Testable-> ZF,NSA.Pin21.prev-> KF,NSA.Pin21.here-> UF
namespace OAI.NumberTheory
open RankCircuits.NSA Pin21
namespace EllipticRank.Forge
open FQ Gems RankCircuits NSA Growth Flow Press Engine Classical
namespace Assign
variable{F:Frame}{X:Material F}
lemma tZ (p:Assign X) (v:V F) (g:(letters F).Guard) (c)
  (h:p.probe v c<=p.panel v g):
  p.panel v (g ∪ {c})<=p.panel v g :=
 (p.zdd v g {c}).le.trans (Test.add_le.mpr ⟨AY,by simpa⟩)
end Assign
variable{z:Input}{a:Target (abc z)}{r:Sensor a}
namespace Firing
variable(ω:Oracle.Eye)(v:Mode z)
private lemma qon {d:ND ℝ} {x:Expr a} {u:Bed z} {p:Firing u}
  (h:(p.panel v {see r 0 x}).Good) (k:(p.panel v {see r d x}).Good)
  (t:z.G.Tiny (gap v |d|)) (n:0<=gap v |d|)
  {Γ:Type*} {C:Context Γ} {F:Γ->Frame} {A:∀ i,(letters (F i)).Target} {R:∀ i,(letters (F i)).Sensor (A i)} {X:∀ i,(letters (F i)).Expr (A i)} {D:Γ->ℝ} {W:∀ i,V (F i)} {U:∀ i,Material (F i)} {P:∀ i,Assign (U i)}
  (hF:Val C z.f F) (ha:Val C a A) (hr:Val C r R) (hx:Val C x X) (hd:Val C d D) (hv:Val C v W) (hu:Val C u U) (hp:Val C p P):
  (p.panel v {see r 0 x}).price ω<=(p.panel v {see r d x}).price ω:=by
 refine Song.tiny ω h k t n ?_
 (refine (askWire C _ (d:=?_)).use ?_;(constructor;(apply W4;(iterate 6 apply Y1);apply W1;exact hF;exact hv;exact hu;(apply K1;(iterate 5 apply Y1);apply W1;exact hF;exact hu;exact hp;exact hv;(apply K1;apply Y1;apply Y1;apply W1;(apply Q2;apply Y1;apply W1;exact u0 z hF);(apply K1;(iterate 5 apply Y1);apply W1;exact u0 z hF;exact ha;exact hr;exact C2;exact hx;rfl;rfl);rfl;rfl);rfl;rfl);(apply K1;(iterate 5 apply Y1);apply W1;exact hF;exact hu;exact hp;exact hv;(apply K1;apply Y1;apply Y1;apply W1;(apply Q2;apply Y1;apply W1;exact u0 z hF);(apply K1;(iterate 5 apply Y1);apply W1;exact u0 z hF;exact ha;exact hr;exact hd;exact hx;rfl;rfl);rfl;rfl);rfl;rfl);(apply K1;(iterate 3 apply Y1);apply W1;exact hF;exact hv;(rw [internal_abs];apply mapV;exact hd);rfl;rfl)));intro i)
 simp only [Assign.zda,Assign.probe,Test.pull_shift,← ping_shift]
 exact Test.pull_mono (ping_mono _ _ (by grind)) _
private lemma qoo {d:ND ℝ} {x:Expr a} {u:Bed z} {p:Firing u}
  (h:(p.panel v {see r 0 x}).Good) (k:(p.panel v {see r d x}).Good)
  (t:z.G.Tiny (gap v |d|)) (n:0<=gap v |d|):
  (p.panel v {see r 0 x}).price ω<=(p.panel v {see r d x}).price ω:=by
 let C:=(GB (GB (GB (GB (adB1 (adB1 (fgA z (GB MB z.f C2) a UF) r (by constructor;(apply Q2;apply Y1;apply Y1;apply W1;(exact u0 z (L2));exact UF))) x (by constructor;(apply Q2;apply Y1;apply Y1;apply W1;(exact u0 z (C3));exact L2))) d C2) v (Q2 (Y1 W1 (KF (KF C3))))) u (Q2 (Y1 W1 (KF (KF (KF C3)))))) p (Q2 (Y1 (Y1 W1 (KF (KF (KF (KF C3))))) UF)))
 exact qon ω v (C:=C) h k t n (KF (KF (KF (KF (KF C3))))) (KF (KF (KF (KF C3)))) (KF (KF (KF C3))) (KF (KF C3)) (KF C3) C3 L2 UF
lemma close (hr:(stock z).sense r)
  {d} (hd:z.G.Tiny d) {x:Expr a} (hx:(stock z).Good x):
  charge ω v {see r 0 x}<=charge ω v {see r d x}:=by
 have h:=Budget.P4 hr z.G.mod_zero hx
 have k:=Budget.P4 hr hd.mod hx
 have hp:=(j8 ω v h).ok
 refine le_trans ?_ (hp.le k)
 have t:z.G.Tiny (gap v |d|) :=
  Grow.trans_much (ddf (by simpa only [abs_abs] using qEj v |d|)) hd
 have n:0<=gap v |d| := by (refine (askWire (GB (GB (GB MB z.f C2) v (Q2 (Y1 W1 UF))) d C2) _ (d:=?_)).use ?_;(constructor;(apply leAt;apply C2;(apply K1;(iterate 3 apply Y1);apply W1;exact C3;exact L2;(rw [internal_abs];apply mapV;exact UF);rfl;rfl)));rintro ⟨⟨⟨_,cap0⟩,v⟩,d⟩);exact δ_nn _ (deM _)
 exact qoo ω v (p:=back v {see r 0 x}) (n3 _ _ hp.1 h) (n3 _ _ hp.1 k) t n
end Firing
namespace Lab
variable(L:Lab z)
private lemma Ek {Γ:Type*} {C:Context Γ} {I:SB} {a:Γ->Type _} {x:I} {h:Val C I a}
  {θ:Prop} {Θ:Γ->Prop} (v:Pin21.Rel C θ Θ):Pin21.Rel (GB C x h) θ (λt=>Θ t.1) :=
 ⟨λg=>v.get g.1⟩
private lemma ES {g:Guard (abc z)} {c:Claim (abc z)} {θ:Prop}
  {Γ:Type*} {C:Context Γ} {F:Γ->Frame} {G:∀ i,(letters (F i)).Guard} {Y:∀ i,(letters (F i)).Claim} {Θ:Γ->Prop}
  (hF:Val C z.f F) (hg:Val C g G) (hc:Val C c Y) (ht:Pin21.Rel C θ Θ) (h:θ)
  (e:∀ i,Θ i -> ∀ (v:V (F i)) (u:Material (F i)) (p:Assign u),p.probe v (Y i)<=p.panel v (G i)):
  ∀ v (u:Bed z) (p:Firing u),p.panel v (g ⊔ {c})<=p.panel v g:=by
 intro v u p
 let D:=GB (GB (GB C v (Q2 (Y1 W1 hF))) u (Q2 (Y1 W1 (KF hF)))) p (Q2 (Y1 (Y1 W1 (KF (KF hF))) UF))
 (revert h;refine (askWire D _ (d:=?_)).use ?_;(constructor;(apply impV;exact Ek (Ek (Ek ht));(apply W4;(iterate 5 apply Y1);apply W1;exact KF (KF (KF hF));exact C3;exact L2;(apply K1;(iterate 5 apply Y1);apply W1;exact KF (KF (KF hF));exact L2;exact UF;exact C3;(apply K1;(iterate 3 apply Y1);apply W1;(apply Q2;apply Y1;apply W1;exact u0 z (KF (KF (KF hF))));exact KF (KF (KF hg));(apply K1;apply Y1;apply Y1;apply W1;(apply Q2;apply Y1;apply W1;exact u0 z (KF (KF (KF hF))));exact KF (KF (KF hc));rfl;rfl);rfl;rfl);rfl;rfl);(apply K1;(iterate 5 apply Y1);apply W1;exact KF (KF (KF hF));exact L2;exact UF;exact C3;exact KF (KF (KF hg));rfl;rfl))));intro i h)
 exact Assign.tZ _ _ _ _ (e i.1.1.1 h i.1.1.2 i.1.2 i.2)
private lemma qoI {g:Guard (abc z)} {a:Target (abc z)} {r:Sensor a} {d:ND ℝ}
  {Γ:Type*} {C:Context Γ} {F:Γ->Frame} {G:∀ i,(letters (F i)).Guard} {A:∀ i,(letters (F i)).Target} {R:∀ i,(letters (F i)).Sensor (A i)} {D:Γ->ℝ}
  (hF:Val C z.f F) (hg:Val C g G) (ha:Val C a A) (hr:Val C r R) (hd:Val C d D):
  ∀ v (u:Bed z) (p:Firing u),p.panel v (g ⊔ {see r d 0})<=p.panel v g:=by
 refine ES (C:=C) (θ:=(g=g)) hF hg (by (apply K1;(iterate 5 apply Y1);apply W1;(exact u0 z hF);exact ha;exact hr;exact hd;(apply K1;apply Y1;apply Y1;apply W1;(exact u0 z hF);exact ha;rfl;rfl);rfl;rfl)) (by (apply eqV;exact hg;exact hg)) rfl ?_
 rintro t _ v u p
 unfold Assign.probe;simp
 exact Test.pull_const ..
private lemma qua {F:Frame} {U:Material F} (p:Assign U) (v:V F)
  {a:(letters F).Target} {r:(letters F).Sensor a} (d:ℝ) (x y:(letters F).Expr a) (s:SensorOk r)
  {w:Test (F.K.ports v) U.A}
  (i:(ping r d v).pull (p.render x)<=w) (j:(ping r d v).pull (p.render y)<=w):
  (ping r d v).pull (p.render (x-y))<=w:=by
 rw [map_sub]
 exact(s.additive v).sub i j
private lemma qoG {g:Guard (abc z)} {a:Target (abc z)} {r:Sensor a} {d:ND ℝ} {x y:Expr a} (s:Safe r) (i:see r d x∈g) (j:see r d y∈g)
  {Γ:Type*} {C:Context Γ} {F:Γ->Frame} {G:∀ i,(letters (F i)).Guard} {A:∀ i,(letters (F i)).Target} {R:∀ i,(letters (F i)).Sensor (A i)} {D:Γ->ℝ} {X Y:∀ i,(letters (F i)).Expr (A i)}
  (hF:Val C z.f F) (hg:Val C g G) (ha:Val C a A) (hr:Val C r R) (hd:Val C d D) (hx:Val C x X) (hy:Val C y Y):
  ∀ v (u:Bed z) (p:Firing u),p.panel v (g ⊔ {see r d (x-y)})<=p.panel v g:=by
 refine ES (C:=C) (θ:=(Safe r/\see r d x∈g/\see r d y∈g)) hF hg (by (apply K1;(iterate 5 apply Y1);apply W1;(exact u0 z hF);exact ha;exact hr;exact hd;(apply K1;(iterate 4 apply Y1);apply W1;(exact u0 z hF);exact ha;exact hx;exact hy;rfl;rfl);rfl;rfl)) (by (apply andV;(apply W4;(iterate 3 apply Y1);apply W1;exact hF;exact ha;exact hr);(apply andV;(apply W4;(iterate 3 apply Y1);apply W1;(apply Q2;apply Y1;apply W1;(exact u0 z hF));exact hg;(apply K1;(iterate 5 apply Y1);apply W1;(exact u0 z hF);exact ha;exact hr;exact hd;exact hx;rfl;rfl));(apply W4;(iterate 3 apply Y1);apply W1;(apply Q2;apply Y1;apply W1;(exact u0 z hF));exact hg;(apply K1;(iterate 5 apply Y1);apply W1;(exact u0 z hF);exact ha;exact hr;exact hd;exact hy;rfl;rfl))))) ⟨s,i,j⟩ ?_
 rintro t ⟨s,i,j⟩ v u p
 exact qua p v (r:=R t) (D t) (X t) (Y t) s (p.zjy v (G t) i) (p.zjy v (G t) j)
private lemma qoH {g:Guard (abc z)} {a:Target (abc z)} {r:Sensor a} {d e:ND ℝ} {x:Expr a} (i:see r d x∈g) (l:e<=d)
  {Γ:Type*} {C:Context Γ} {F:Γ->Frame} {G:∀ i,(letters (F i)).Guard} {A:∀ i,(letters (F i)).Target} {R:∀ i,(letters (F i)).Sensor (A i)} {D:Γ->ℝ} {E:Γ->ℝ} {X:∀ i,(letters (F i)).Expr (A i)}
  (hF:Val C z.f F) (hg:Val C g G) (ha:Val C a A) (hr:Val C r R) (hd:Val C d D) (he:Val C e E) (hx:Val C x X):
  ∀ v (u:Bed z) (p:Firing u),p.panel v (g ⊔ {see r e x})<=p.panel v g:=by
 refine ES (C:=C) (θ:=(see r d x∈g/\e<=d)) hF hg (by (apply K1;(iterate 5 apply Y1);apply W1;(exact u0 z hF);exact ha;exact hr;exact he;exact hx;rfl;rfl)) (by (apply andV;(apply W4;(iterate 3 apply Y1);apply W1;(apply Q2;apply Y1;apply W1;(exact u0 z hF));exact hg;(apply K1;(iterate 5 apply Y1);apply W1;(exact u0 z hF);exact ha;exact hr;exact hd;exact hx;rfl;rfl));(apply leAt;exact he;exact hd))) ⟨i,l⟩ ?_
 rintro t ⟨i,l⟩ v u p
 exact(Test.pull_mono (ping_mono (R t) _ l) _).trans (p.zjy v (G t) i)
private lemma zOp {F:Frame} {U:Material F} (p:Assign U) (v:V F)
  {a b:Shape F.g} (f:a.Hom b) (x:(letters F).Expr (port F a)):
  (ping (eye F b) 0 v).pull (p.render (Alphabet.Expr.map (route F f) x)) ≤
  (ping (eye F a) 0 v).pull (p.render x):=by
 rw [Assign.render_map]
 have h:=Test.pull_mono (ping_wire v (d:=0) f) (p.render x)
 rw[Test.pull_pull] at h;exact h
private lemma qoJ {g:Guard (abc z)} {a b:z.Reg} {f:z.Map a b} {x:Expr (socket a)} (i:see (seeAll a) 0 x∈g)
  {Γ:Type*} {C:Context Γ} {F:Γ->Frame} {G:∀ i,(letters (F i)).Guard} {A B:∀ t,Shape (F t).g} {W:∀ t,(A t).Hom (B t)} {X:∀ t,(letters (F t)).Expr (port (F t) (A t))}
  (hF:Val C z.f F) (hg:Val C g G) (ha:Val C a.val A) (hx:Val C x X) (hb:Val C b.val B) (hf:Val C f W):
  ∀ v (u:Bed z) (p:Firing u),p.panel v (g ⊔ {see (seeAll b) 0 ((patch f).map x)})<=p.panel v g:=by
 refine ES (C:=C) (θ:=(see (seeAll a) 0 x∈g)) hF hg (by (apply K1;(iterate 5 apply Y1);apply W1;(exact u0 z hF);(apply K1;apply Y1;apply Y1;apply W1;exact hF;exact hb;rfl;rfl);(apply K1;apply Y1;apply Y1;apply W1;exact hF;exact hb;rfl;rfl);apply C2;(apply K1;(iterate 5 apply Y1);apply W1;(exact u0 z hF);(apply K1;apply Y1;apply Y1;apply W1;exact hF;exact ha;rfl;rfl);(apply K1;apply Y1;apply Y1;apply W1;exact hF;exact hb;rfl;rfl);(apply K1;(iterate 4 apply Y1);apply W1;exact hF;exact ha;exact hb;exact hf;rfl;rfl);exact hx;rfl;rfl);rfl;rfl)) (by (apply W4;(iterate 3 apply Y1);apply W1;(apply Q2;apply Y1;apply W1;(exact u0 z hF));exact hg;(apply K1;(iterate 5 apply Y1);apply W1;(exact u0 z hF);(apply K1;apply Y1;apply Y1;apply W1;exact hF;exact ha;rfl;rfl);(apply K1;apply Y1;apply Y1;apply W1;exact hF;exact ha;rfl;rfl);apply C2;exact hx;rfl;rfl))) i ?_
 rintro t i v u p
 exact(zOp p v (W t) (X t)).trans (p.zjy v (G t) i)
def market:Market (stock z) where
 cost:=L.cost
 legalCost:=L.legal_cost
 cost_empty:=by unfold cost;simp [Firing.empty,Method.zero]
 mono hh l:=L.mono (hh.down l) hh λ _=>Firing.mono _ _ hh l
 null:=by
  intro g hg a r hr d md
  apply L.compare (hg.sup (Budget.P4 hr md ((stock z).good_zero))) hg
  let C:=(GB (adB1 (fgA z (fgG z (GB MB z.f C2) g UF) a L2) r (by constructor;(apply Q2;apply Y1;apply Y1;apply W1;(exact u0 z (C3));exact UF))) d C2)
  exact qoI (C:=C) (g:=g) (a:=a) (r:=r) (d:=d) (KF (KF C3)) (KF C3) C3 L2 UF
 diff:=by
  intro g hg a r d x y i j
  obtain ⟨hr,md,hx⟩:=((stock z).V7 ..).mp (hg.2 _ i)
  obtain ⟨_,_,hy⟩:=((stock z).V7 ..).mp (hg.2 _ j)
  apply L.compare (hg.sup (Budget.P4 hr md (hx.sub hy))) hg
  have s:=hr.2
  let C:=(adB1 (adB1 (GB (adB1 (fgA z (fgG z (GB MB z.f C2) g UF) a L2) r (by constructor;(apply Q2;apply Y1;apply Y1;apply W1;(exact u0 z (C3));exact UF))) d C2) x (by constructor;(apply Q2;apply Y1;apply Y1;apply W1;(exact u0 z (KF (KF C3)));exact C3))) y (by constructor;(apply Q2;apply Y1;apply Y1;apply W1;(exact u0 z (KF (KF (KF C3))));exact KF C3)))
  exact qoG (C:=C) (g:=g) (a:=a) (r:=r) (d:=d) (x:=x) (y:=y) s i j (KF (KF (KF (KF C3)))) (KF (KF (KF C3))) (KF (KF C3)) (KF C3) C3 L2 UF
 earlier:=by
  intro g hg a r d e x i me l
  obtain ⟨hr,_,hx⟩:=((stock z).V7 ..).mp (hg.2 _ i)
  apply L.compare (hg.sup (Budget.P4 hr me hx)) hg
  let C:=(adB1 (GB (GB (adB1 (fgA z (fgG z (GB MB z.f C2) g UF) a L2) r (by constructor;(apply Q2;apply Y1;apply Y1;apply W1;(exact u0 z (C3));exact UF))) d C2) e C2) x (by constructor;(apply Q2;apply Y1;apply Y1;apply W1;(exact u0 z (KF (KF (KF C3))));exact KF C3)))
  exact qoH (C:=C) (g:=g) (a:=a) (r:=r) (d:=d) (e:=e) (x:=x) i l (KF (KF (KF (KF C3)))) (KF (KF (KF C3))) (KF (KF C3)) (KF C3) C3 L2 UF
 close:=by
  intro a r hr d hd x hx
  exact L.mono (Budget.P4 hr z.G.mod_zero hx) (Budget.P4 hr hd.mod hx)
   (λ _=>Firing.close _ _ hr hd hx)
 triangle:=by
  intro g h hg hh U i
  rw [cost_add L hg (hh.cut U)]
  apply Method.mono _ _ (legal_charge _ (hg.sup hh)) (λ _=>Firing.triangle _ _ hg hh i)
  have plus {f g:Mode z->z.G.R} (hf:LD f) (hg:LD g):
    LD (λv=>f v+g v):=by
   exact T4 λ _ _ h=>constMap₂ (Scale.legal_add (G:=z.G)) (hf.map h) (hg.map h)
  exact plus (legal_charge _ hg) (legal_charge _ (hh.cut U))
 separate:=by
  intro g h hg hh U i j
  rw [L.cost_add hg hh];unfold cost
  simp [Firing.separate _ _ hg hh i j]
 move:=by
  intro g hg f d md
  unfold cost;simp [Firing.move _ _ _ hg md]
 shear:=by
  intro g hg f i _ d md hd
  exact ⟨L.mono (Firing.zaj _ _ hg md) hg (λ _=>Firing.zxE _ _ f i hg md hd),
   L.mono (Firing.zah _ _ hg md) hg (λ _=>Firing.zxD _ _ f i hg md hd)⟩
abbrev motor:Motor (stock z) z.sig where
 toMarket:=L.market
 toLayout:=layout z
 wire:=by
  intro a b f g hg x i
  obtain ⟨_,_,hx⟩:=((stock z).V7 ..).mp (hg.2 _ i)
  apply L.compare (hg.sup (Budget.P4 ((layout z).sense_eye _) z.G.mod_zero
   (hx.map _ (λ _ _ _=>trivial)))) hg
  let C:=(GB (GB (adB1 (GB (fgG z (GB MB z.f C2) g UF) a.val (Q2 (Y1 W1 L2))) x (by constructor;(apply Q2;apply Y1;apply Y1;apply W1;(exact u0 z (C3));(apply K1;apply Y1;apply Y1;apply W1;exact C3;exact UF;rfl;rfl)))) b.val (Q2 (Y1 W1 (KF C3)))) f (Q2 (Y1 (Y1 (Y1 W1 (KF (KF C3))) C3) UF)))
  exact qoJ (C:=C) (g:=g) (a:=a) (x:=x) (b:=b) (f:=f) i (KF (KF (KF C3))) (KF (KF C3)) (KF C3) C3 L2 UF
end EllipticRank.Forge.Lab
namespace RankCircuits.XTR.Reef
open NSA Growth Tally
variable{G:TD}{κ:HX.Sig G}{C:HX G κ}{V:C.Obj}
open HX HX.Obj ScaleSeq EllipticRank.SAM Current Kayak
abbrev Pool (V:C.Obj) (I:SB.{0}) [ZF I] [Nonempty I] (m:G.R) :=
 Shoal V I m×OrderDual (Shoal V I m)
section
variable{I:SB.{0}}[ZF I][Nonempty I]
open Shoal
lemma A2 {X:I->V.Flag} (lx:LD X) (s:ND ℝ):
  LD (λi=>(X i).cut s):=T4 λQ _ hi =>
 ((Flag.legal_cut.map (C4 V Q)).app (lx.map hi)).app (C4 s Q)
lemma fG {X Y:I->V.Flag} (lx:LD X) (ly:LD Y):
  LD (λi=>X i+Y i):=T4 λQ _ hi =>
 ((Flag.legal_add.map (C4 V Q)).app (lx.map hi)).app (ly.map hi)
lemma kB {X Y:I->V.Sub} (lx:LD X) (ly:LD Y):
  LD (λi=>(X i).leak (Y i)):=T4 λQ _ hi =>
 ((Sub.legal_leak.map (C4 V Q)).app (lx.map hi)).app (ly.map hi)
lemma meetLeg {X Y:I->V.Sub} (lx:LD X) (ly:LD Y):
  LD (λi=>X i⊓Y i):=T4 λQ _ hi =>
 ((Sub.legal_inf.map (C4 V Q)).app (lx.map hi)).app (ly.map hi)
lemma qK5 {X Y:I->V.Sub} (lx:LD X) (ly:LD Y):
  LD (λi=>X i⊔Y i):=T4 λQ _ hi =>
 ((Sub.legal_sup.map (C4 V Q)).app (lx.map hi)).app (ly.map hi)
def mark (m:G.R) (X:I->V.Flag) (t:(ND ℝ)) (lx:LD X:=by exact J1 _):Pool V I m :=
 (emit m (λi=>(X i).cut t) (A2 lx t),
  OrderDual.toDual (emit m (λi=>(X i).cut (-t)) (A2 lx (-t))))
variable{X Y:I->V.Flag}{m:G.R}{t s:(ND ℝ)}{lx:LD X}{ly:LD Y}
lemma Jh (h:s<=t):mark m X t lx <= mark m X s lx:=by
 constructor
 · exact nN (λi=>(X i).antitone h)
 ·exact nN (λi=>(X i).antitone (neg_le_neg h))
lemma mark_le:
 mark m X t lx <= mark m Y s ly ↔
 Small G1 m (ravg λi=>((X i).cut t).leak ((Y i).cut s)) ∧
 Small G1 m (ravg λi=>((Y i).cut (-s)).leak ((X i).cut (-t))):=Iff.rfl
lemma qUv:
 mark m X t lx⊓mark m Y s ly <= ⊥ ↔
 Small G1 m (ravg λi=>((X i).cut t⊓(Y i).cut s).leak ⊥) ∧
 Small G1 m (ravg λi=>(⊤ : V.Sub).leak ((X i).cut (-t)⊔(Y i).cut (-s))):=Iff.rfl
lemma mark_bot:
 mark m X t lx <= ⊥ ↔
 Small G1 m (ravg λi=>((X i).cut t).leak ⊥) ∧
 Small G1 m (ravg λi=>(⊤ : V.Sub).leak ((X i).cut (-t))):=Iff.rfl
lemma oE {T:TD} {v:G.R} (sv:Small T m v)
  {a b:I->V.Sub} (h:(ravg λi=>(a i).leak (b i))<=v)
  (la:LD a:=by exact J1 _) (lb:LD b:=by exact J1 _):
  Small T m (ravg λi=>(a i).leak (b i)):=by
 have n:0<=ravg λi=>(a i).leak (b i):=by
  refine Sums.pointwise _ _ false (Display.probability _ _ _ rfl) (Sums.self _ _ (kB la lb)) True.intro ?_;intro;exact Sub.leak_nonneg ..
 exact Small.reduce sv n h
def strip:(ND ℝ):=1/1000
lemma ZU (h:s+strip<=t) (d:Small G1 m (d2 X Y)):
   mark m X t lx <= mark m Y s ly:=by
 have v:Small G1 m (1000000*d2 X Y):=by
   unfold Small;rw [mul_div_assoc,T2,Scale.R.val_ofNat]
   exact ddW d ((M4 (by norm_num)
     (show (1000000:ND ℝ)<=2^20 by norm_num)).trans ((Z5 _).powOne _))
 unfold strip at h
 rw [mark_le]
 refine ⟨oE v ?_ (A2 lx t) (A2 ly s),
   oE v ?_ (A2 ly (-s)) (A2 lx (-t))⟩
 all_goals unfold d2
 all_goals
   refine Sums.pointwise _ _ false
     (Sums.self _ _ (kB (A2 (by assumption) _) (A2 (by assumption) _)))
     (Sums.mul_left _ _ (Sums.self _ _ (legE lx ly))) True.intro ?_
   intro i
   unfold e <;> (first | (suffices q0:∀ (x:UB (ND ℝ)), ∀ (y:UB (ND ℝ)),(Scale.Mod G x)->(Scale.Mod G y) -> @LE.le (UB (ND ℝ)) _ (@ite (UB (ND ℝ)) (t<=x /\ ¬s<=y) (@instDecidableAnd (t<=x) (¬s<=y) (Classical.propDecidable (t<=x)) (@instDecidableNot (s<=y) (Classical.propDecidable (s<=y)))) 1 0) (1000000*(x - y)^2) from (by have q1 := @dbT G κ C V (X i) (Y i) (stageOf (X i) (Y i));have q2 := @Stage.Eval.y G κ C V (X i) (Y i) (stageOf (X i) (Y i));have q3:=Stage.Mark.leak (Stage.Eval.cut q1 t) (Stage.Eval.cut q2 s);have q5:=KX (dem q1 q2) (@C6 G 1000000);have q6 := @id (∀ (x:UB (ND ℝ)), ∀ (y:UB (ND ℝ)),(Scale.Mod G x)->(Scale.Mod G y) -> @LE.le (UB (ND ℝ)) _ (if t<=x /\ ¬s<=y then 1 else 0) (@HMul.hMul (UB (ND ℝ)) (UB (ND ℝ)) (UB (ND ℝ)) _ (@Scale.R.val G 1000000) ((x - y)^2)):) q0;exact C7 _ (Stage.le q3 q5) q6)) | (suffices q0:∀ (x:UB (ND ℝ)), ∀ (y:UB (ND ℝ)),(Scale.Mod G x)->(Scale.Mod G y) -> @LE.le (UB (ND ℝ)) _ (@ite (UB (ND ℝ)) (-s<=y /\ ¬-t<=x) (@instDecidableAnd (-s<=y) (¬-t<=x) (Classical.propDecidable (-s<=y)) (@instDecidableNot (-t<=x) (Classical.propDecidable (-t<=x)))) 1 0) (1000000*(x - y)^2) from (by have q1 := @Stage.Eval.y G κ C V (X i) (Y i) (stageOf (X i) (Y i));have q2 := @dbT G κ C V (X i) (Y i) (stageOf (X i) (Y i));have q3:=Stage.Mark.leak (Stage.Eval.cut q1 (-s)) (Stage.Eval.cut q2 (-t));have q5:=KX (dem q2 q1) (@C6 G 1000000);have q6 := @id (∀ (x:UB (ND ℝ)), ∀ (y:UB (ND ℝ)),(Scale.Mod G x)->(Scale.Mod G y) -> @LE.le (UB (ND ℝ)) _ (if -s<=y /\ ¬-t<=x then 1 else 0) (@HMul.hMul (UB (ND ℝ)) (UB (ND ℝ)) (UB (ND ℝ)) _ (@Scale.R.val G 1000000) ((x - y)^2)):) q0;exact C7 _ (Stage.le q3 q5) q6))) <;> intros <;> split_ifs <;> (first | (nlinarith;done) | (positivity;done))
lemma qUw (h:2*s<=t):
  mark m (λi=>X i+Y i) t (fG lx ly) <= mark m X s lx⊔mark m Y s ly:=by
 have a:∀ i,(X i+Y i).cut t<=(X i).cut s⊔(Y i).cut s:=by
  intro i;(suffices q0:∀ (x y:UB (ND ℝ)),Scale.Mod G x->Scale.Mod G y->t<=x+y->s<=x\/s<=y from (by have q1 := @dbT G κ C V (X i) (Y i) (stageOf (X i) (Y i));have q2 := @Stage.Eval.y G κ C V (X i) (Y i) (stageOf (X i) (Y i));have q3:=Stage.Mark.sup (Stage.Eval.cut q1 s) (Stage.Eval.cut q2 s);have q4:=Stage.Mark.le_iff (Stage.Eval.cut (dd5 q1 q2) t) q3;exact C7 _ (Stage.Two.goal q4) q0));intros;grind
 have b:∀ i,(X i).cut (-s)⊓(Y i).cut (-s)<=(X i+Y i).cut (-t):=by
  intro i;(suffices q0:∀ (x y:UB (ND ℝ)),Scale.Mod G x->Scale.Mod G y -> -s<=x /\ -s<=y -> -t<=x+y from (by have q1 := @dbT G κ C V (X i) (Y i) (stageOf (X i) (Y i));have q2 := @Stage.Eval.y G κ C V (X i) (Y i) (stageOf (X i) (Y i));have q3:=Stage.Mark.inf (Stage.Eval.cut q1 (-s)) (Stage.Eval.cut q2 (-s));have q4:=Stage.Mark.le_iff q3 (Stage.Eval.cut (dd5 q1 q2) (-t));exact C7 _ (Stage.Two.goal q4) q0));intros;linarith
 constructor
 · exact nN a
 ·exact nN b
lemma qUs (h:s+strip<=t) (n:strip<=t)
   (k:mark m X strip lx <= mark m Y (-strip) ly):
   mark m X t lx <= mark m (λi=>X i+Y i) s (fG lx ly):=by
 obtain ⟨a,b⟩:=mark_le.mp k
 rw [mark_le]
 have la:=fG lx ly
 refine ⟨oE a ?_ (A2 lx t) (A2 la s),
   oE b ?_ (A2 la (-s)) (A2 lx (-t))⟩
 all_goals refine Sums.pointwise _ _ false (Sums.self _ _ (kB (A2 (by assumption) _) (A2 (by assumption) _))) (Sums.self _ _ (kB (A2 (by assumption) _) (A2 (by assumption) _))) True.intro ?_;intro i;(first | (suffices q0:∀ (x:UB (ND ℝ)), ∀ (y:UB (ND ℝ)),(Scale.Mod G x)->(Scale.Mod G y) -> @LE.le (UB (ND ℝ)) _ (@ite (UB (ND ℝ)) (t<=x /\ ¬s<=x+y) (@instDecidableAnd (t<=x) (¬s<=x+y) (Classical.propDecidable (t<=x)) (@instDecidableNot (s<=x+y) (Classical.propDecidable (s<=x+y)))) 1 0) (@ite (UB (ND ℝ)) (strip<=x /\ ¬-strip<=y) (@instDecidableAnd (strip<=x) (¬-strip<=y) (Classical.propDecidable (strip<=x)) (@instDecidableNot (-strip<=y) (Classical.propDecidable (-strip<=y)))) 1 0) from (by have q1 := @dbT G κ C V (X i) (Y i) (stageOf (X i) (Y i));have q2 := @Stage.Eval.y G κ C V (X i) (Y i) (stageOf (X i) (Y i));have q3:=Stage.Mark.leak (Stage.Eval.cut q1 t) (Stage.Eval.cut (dd5 q1 q2) s);have q4:=Stage.Mark.leak (Stage.Eval.cut q1 strip) (Stage.Eval.cut q2 (-strip));exact C7 _ (Stage.le q3 q4) q0)) | (suffices q0:∀ (x:UB (ND ℝ)), ∀ (y:UB (ND ℝ)),(Scale.Mod G x)->(Scale.Mod G y) -> @LE.le (UB (ND ℝ)) _ (@ite (UB (ND ℝ)) (-s<=x+y /\ ¬-t<=x) (@instDecidableAnd (-s<=x+y) (¬-t<=x) (Classical.propDecidable (-s<=x+y)) (@instDecidableNot (-t<=x) (Classical.propDecidable (-t<=x)))) 1 0) (@ite (UB (ND ℝ)) (- -strip<=y /\ ¬-strip<=x) (@instDecidableAnd (- -strip<=y) (¬-strip<=x) (Classical.propDecidable (- -strip<=y)) (@instDecidableNot (-strip<=x) (Classical.propDecidable (-strip<=x)))) 1 0) from (by have q1 := @dbT G κ C V (X i) (Y i) (stageOf (X i) (Y i));have q2 := @Stage.Eval.y G κ C V (X i) (Y i) (stageOf (X i) (Y i));have q3:=Stage.Mark.leak (Stage.Eval.cut (dd5 q1 q2) (-s)) (Stage.Eval.cut q1 (-t));have q4:=Stage.Mark.leak (Stage.Eval.cut q2 (- -strip)) (Stage.Eval.cut q1 (-strip));exact C7 _ (Stage.le q3 q4) q0)));intros;split_ifs <;> grind
lemma qUy (h:s+strip<=t)
   (k:∀ i,(Y i).Within (-strip) strip) (ly:LD Y):
   mark m X t lx <= mark m (λi=>X i+Y i) s (fG lx ly) ∧
   mark m (λi=>X i+Y i) t (fG lx ly) <= mark m X s lx:=by
 constructor <;> constructor <;> apply nN <;> intro i <;>
   (first | (suffices q0:∀ (x y:UB (ND ℝ)),Scale.Mod G x->Scale.Mod G y -> -strip<=y/\y<=strip->t<=x->s<=x+y from (by have q1 := @dbT G κ C V (X i) (Y i) (stageOf (X i) (Y i));have q2 := @Stage.Eval.y G κ C V (X i) (Y i) (stageOf (X i) (Y i));have q3:=Stage.Mark.le_iff (Stage.Eval.cut q1 t) (Stage.Eval.cut (dd5 q1 q2) s);have q4:=Stage.usingHyp _ (Stage.Two.goal q3) (@Stage.Two.hyp G κ C V _ _ _ _ _ (@EW G κ C V _ _ _ _ _ q2 _ _)) (k i);exact C7 _ q4 q0)) | (suffices q0:∀ (x y:UB (ND ℝ)),Scale.Mod G x->Scale.Mod G y -> -strip<=y/\y<=strip -> -s<=x+y -> -t<=x from (by have q1 := @dbT G κ C V (X i) (Y i) (stageOf (X i) (Y i));have q2 := @Stage.Eval.y G κ C V (X i) (Y i) (stageOf (X i) (Y i));have q3:=Stage.Mark.le_iff (Stage.Eval.cut (dd5 q1 q2) (-s)) (Stage.Eval.cut q1 (-t));have q4:=Stage.usingHyp _ (Stage.Two.goal q3) (@Stage.Two.hyp G κ C V _ _ _ _ _ (@EW G κ C V _ _ _ _ _ q2 _ _)) (k i);exact C7 _ q4 q0)) | (suffices q0:∀ (x y:UB (ND ℝ)),Scale.Mod G x->Scale.Mod G y -> -strip<=y/\y<=strip->t<=x+y->s<=x from (by have q1 := @dbT G κ C V (X i) (Y i) (stageOf (X i) (Y i));have q2 := @Stage.Eval.y G κ C V (X i) (Y i) (stageOf (X i) (Y i));have q3:=Stage.Mark.le_iff (Stage.Eval.cut (dd5 q1 q2) t) (Stage.Eval.cut q1 s);have q4:=Stage.usingHyp _ (Stage.Two.goal q3) (@Stage.Two.hyp G κ C V _ _ _ _ _ (@EW G κ C V _ _ _ _ _ q2 _ _)) (k i);exact C7 _ q4 q0)) | (suffices q0:∀ (x y:UB (ND ℝ)),Scale.Mod G x->Scale.Mod G y -> -strip<=y/\y<=strip -> -s<=x -> -t<=x+y from (by have q1 := @dbT G κ C V (X i) (Y i) (stageOf (X i) (Y i));have q2 := @Stage.Eval.y G κ C V (X i) (Y i) (stageOf (X i) (Y i));have q3:=Stage.Mark.le_iff (Stage.Eval.cut q1 (-s)) (Stage.Eval.cut (dd5 q1 q2) (-t));have q4:=Stage.usingHyp _ (Stage.Two.goal q3) (@Stage.Two.hyp G κ C V _ _ _ _ _ (@EW G κ C V _ _ _ _ _ q2 _ _)) (k i);exact C7 _ q4 q0))) <;> intros <;> linarith
end
def cF (X Y:V.Flag) :=
 (X.cut strip⊓Y.cut strip).leak ⊥ + (Y.cut strip).leak (X.cut (-strip))
def SD (X Y:V.Flag) :=
 (X.cut strip).leak (Y.cut (-strip)) +
 (⊤ : V.Sub).leak (X.cut (-strip)⊔Y.cut (-strip))
lemma qQC:LD (@cF G κ C):=by unfold cF;exact λI=>A4 λJ r x a=>A4 λJ_1 r x_1 a=>A4 λJ_2 r_1 x_2 a=>B1 (B1 (Scale.legal_add J_2) (B1 (B1 (B1 (Sub.legal_leak J_2) (B1 (T3 ‹AD x› J_2) (B1 (G4 r J_2) (B1 (G4 r_1 J_2) (XX J_2))))) (B1 (B1 (B1 (Sub.legal_inf J_2) (B1 (T3 ‹AD x› J_2) (B1 (G4 r J_2) (B1 (G4 r_1 J_2) (XX J_2))))) (B1 (B1 (B1 (Flag.legal_cut J_2) (B1 (T3 ‹AD x› J_2) (B1 (G4 r J_2) (B1 (G4 r_1 J_2) (XX J_2))))) (B1 (T3 ‹AD x_1› J_2) (B1 (G4 r_1 J_2) (XX J_2)))) (C4 strip J_2))) (B1 (B1 (B1 (Flag.legal_cut J_2) (B1 (T3 ‹AD x› J_2) (B1 (G4 r J_2) (B1 (G4 r_1 J_2) (XX J_2))))) ‹AD x_2›) (C4 strip J_2)))) (B1 (Sub.legal_bot J_2) (B1 (T3 ‹AD x› J_2) (B1 (G4 r J_2) (B1 (G4 r_1 J_2) (XX J_2))))))) (B1 (B1 (B1 (Sub.legal_leak J_2) (B1 (T3 ‹AD x› J_2) (B1 (G4 r J_2) (B1 (G4 r_1 J_2) (XX J_2))))) (B1 (B1 (B1 (Flag.legal_cut J_2) (B1 (T3 ‹AD x› J_2) (B1 (G4 r J_2) (B1 (G4 r_1 J_2) (XX J_2))))) ‹AD x_2›) (C4 strip J_2))) (B1 (B1 (B1 (Flag.legal_cut J_2) (B1 (T3 ‹AD x› J_2) (B1 (G4 r J_2) (B1 (G4 r_1 J_2) (XX J_2))))) (B1 (T3 ‹AD x_1› J_2) (B1 (G4 r_1 J_2) (XX J_2)))) (C4 (-strip) J_2)))
lemma qOd:LD (@SD G κ C):=by unfold SD;exact λI=>A4 λJ r x a=>A4 λJ_1 r x_1 a=>A4 λJ_2 r_1 x_2 a=>B1 (B1 (Scale.legal_add J_2) (B1 (B1 (B1 (Sub.legal_leak J_2) (B1 (T3 ‹AD x› J_2) (B1 (G4 r J_2) (B1 (G4 r_1 J_2) (XX J_2))))) (B1 (B1 (B1 (Flag.legal_cut J_2) (B1 (T3 ‹AD x› J_2) (B1 (G4 r J_2) (B1 (G4 r_1 J_2) (XX J_2))))) (B1 (T3 ‹AD x_1› J_2) (B1 (G4 r_1 J_2) (XX J_2)))) (C4 strip J_2))) (B1 (B1 (B1 (Flag.legal_cut J_2) (B1 (T3 ‹AD x› J_2) (B1 (G4 r J_2) (B1 (G4 r_1 J_2) (XX J_2))))) ‹AD x_2›) (C4 (-strip) J_2)))) (B1 (B1 (B1 (Sub.legal_leak J_2) (B1 (T3 ‹AD x› J_2) (B1 (G4 r J_2) (B1 (G4 r_1 J_2) (XX J_2))))) (B1 (Sub.legal_top J_2) (B1 (T3 ‹AD x› J_2) (B1 (G4 r J_2) (B1 (G4 r_1 J_2) (XX J_2)))))) (B1 (B1 (B1 (Sub.legal_sup J_2) (B1 (T3 ‹AD x› J_2) (B1 (G4 r J_2) (B1 (G4 r_1 J_2) (XX J_2))))) (B1 (B1 (B1 (Flag.legal_cut J_2) (B1 (T3 ‹AD x› J_2) (B1 (G4 r J_2) (B1 (G4 r_1 J_2) (XX J_2))))) (B1 (T3 ‹AD x_1› J_2) (B1 (G4 r_1 J_2) (XX J_2)))) (C4 (-strip) J_2))) (B1 (B1 (B1 (Flag.legal_cut J_2) (B1 (T3 ‹AD x› J_2) (B1 (G4 r J_2) (B1 (G4 r_1 J_2) (XX J_2))))) ‹AD x_2›) (C4 (-strip) J_2))))
lemma zI8(X Y:V.Flag):0<= cF X Y:=NV (Sub.leak_nonneg ..) (Sub.leak_nonneg ..)
lemma qjC(X Y:V.Flag):0<= SD X Y:=NV (Sub.leak_nonneg ..) (Sub.leak_nonneg ..)
variable{I:SB.{0}}[ZF I][Nonempty I]{X Y:I->V.Flag}{m:G.R}
lemma Aq (lx:LD X) (ly:LD Y):
  LD (λi=>cF (X i) (Y i)):=T4 λQ _ hi =>
 ((qQC.map (C4 V Q)).app (lx.map hi)).app (ly.map hi)
lemma Aa (lx:LD X) (ly:LD Y):
  LD (λi=>SD (X i) (Y i)):=T4 λQ _ hi =>
 ((qOd.map (C4 V Q)).app (lx.map hi)).app (ly.map hi)
end OAI.NumberTheory.RankCircuits.XTR.Reef
end
noncomputable section
open OAI.NumberTheory.RankCircuits renaming NSA.Obj.El-> UB,NSA.Obj-> SB,NSA.Pin21.start-> MB,NSA.fixed-> ND,NSA.Legal-> LD,NSA.Plot-> AD,NSA.Scale-> TD,NSA.Testable-> ZF
namespace OAI.NumberTheory
section
open RankCircuits.NSA Pin21
namespace RankCircuits.XTR.Reef
open NSA Growth Tally
variable{G:TD}{κ:HX.Sig G}{C:HX G κ}{V:C.Obj}
open HX HX.Obj ScaleSeq EllipticRank.SAM Current Kayak
variable{I:SB.{0}}[ZF I][Nonempty I]{X Y:I->V.Flag}{m:G.R}
def Quiet (m:G.R) (X Y:I->V.Flag) :=
 Small G1 m (ravg λi=>cF (X i) (Y i)) ∧
 Small G1 m (ravg λi=>SD (X i) (Y i))
lemma Quiet.faces (q:Quiet m X Y) {lx:LD X} {ly:LD Y}:
  mark m X strip lx <= mark m Y (-strip) ly:=by
 rw [mark_le,neg_neg]
 refine ⟨oE q.2 ?_ (A2 lx strip) (A2 ly (-strip)),
  oE q.1 ?_ (A2 ly strip) (A2 lx (-strip))⟩
 · refine Sums.pointwise _ _ false (Sums.self _ _ (kB (A2 lx strip) (A2 ly (-strip)))) (Sums.self _ _ (Aa lx ly)) True.intro ?_;intro;exact YZ (Sub.leak_nonneg ..)
 ·refine Sums.pointwise _ _ false (Sums.self _ _ (kB (A2 ly strip) (A2 lx (-strip)))) (Sums.self _ _ (Aq lx ly)) True.intro ?_;intro;exact JU (Sub.leak_nonneg ..)
lemma Quiet.disj (q:Quiet m X Y) {lx:LD X} {ly:LD Y}:
  mark m X strip lx⊓mark m Y strip ly <= ⊥ := by
 rw [qUv]
 refine ⟨oE q.1 ?_ (meetLeg (A2 lx strip) (A2 ly strip)) (PW ⊥),
  oE q.2 ?_ (PW ⊤) (qK5 (A2 lx (-strip)) (A2 ly (-strip)))⟩
 · refine Sums.pointwise _ _ false (Sums.self _ _ (kB (meetLeg (A2 lx strip) (A2 ly strip)) (PW ⊥))) (Sums.self _ _ (Aq lx ly)) True.intro ?_;intro;exact YZ (Sub.leak_nonneg ..)
 ·refine Sums.pointwise _ _ false (Sums.self _ _ (kB (PW ⊤) (qK5 (A2 lx (-strip)) (A2 ly (-strip))))) (Sums.self _ _ (Aa lx ly)) True.intro ?_;intro;exact JU (Sub.leak_nonneg ..)
lemma Quiet.reindex (q:Quiet m X Y) (p:HPerm I)
  (lx:LD X:=by exact J1 _) (ly:LD Y:=by exact J1 _):
  Quiet m (λi=>X (p i)) (λi=>Y (p i)):=by
 unfold Quiet
 rw [ravg_equiv p (λi=>cF (X i) (Y i)) (Aq lx ly),ravg_equiv p (λi=>SD (X i) (Y i)) (Aa lx ly)]
 exact q
end XTR.Reef
end RankCircuits
end
end OAI.NumberTheory
end
noncomputable section
namespace OAI.NumberTheory
section
open RankCircuits.NSA Pin21
namespace RFS
namespace Activation.Scene
open RankCircuits EC Jets Param Stage Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable[TapeTheory][FlagTheory.{1}]{E:Geo}{u:Param}{d:ActData E u}(c:Scene d)(w:Workshop d (scale c.q))(N:ℕ)[NeZero N]
def work(Z:c.Flag):=cadd Z (c.depth N)
def ramp:=cadd (c.depth N) (c.offset w N)
def load(Z:c.Flag):=cadd (c.work N Z) (c.offset w N)
def g5(T:d.script.Bop) (Z:c.Flag):=unwarp (c.P.act T) (c.work N Z)
variable {c w} in
lemma Operator.Oq {T:d.script.Bop} (h:c.Operator w T) (Z:c.Flag):
  unwarp (c.P.act T) (c.load w N Z)=cadd (c.g5 N T Z) (c.offset w N):=by
 rw[load,unwarp_cadd,h.zLh N];rfl
abbrev Masked(x:c.Flag):=SimpleOn (c.S.masks c.slot) x
variable {c} in
lemma Masked.stock {x:c.Flag} (h:c.Masked x):SimpleOn c.critical.stock x :=
 ⟨h.1,λt=>(FinSum.Mask.good (h.mem t)).can _⟩
lemma qUT:c.Masked (c.offset w N):=by
 refine ⟨c.zzf .., λt => ?_⟩
 rw [cut_offset]
 exact FinSum.Mask.range (d.script.rat_lift (Op.rat_blocks ..))
lemma qUR:c.Masked (c.depth N):=by
 refine ⟨c.Ko .., λt => ?_⟩
 rw [PF]
 exact c.S.mask_suffix _ _
variable {c} in
lemma Masked.sum {x y:c.Flag} (hx:c.Masked x) (hy:c.Masked y):
  c.Masked (cadd x y) :=
 hx.cadd hy (c.S.basis_masks _).toIsSublattice
variable {c} in
lemma Masked.Qk {x:c.Flag} (hx:c.Masked x) {T:d.script.Bop} (r:T.Rat):
  c.Masked (warp (c.P.act T) x) :=
 hx.warp λ _ h=>FinSum.Mask.map h r
lemma qUV:c.Masked (c.ramp w N) :=
 (c.qUR N).sum (c.qUT w N)
lemma qlt:InCap (-r0) (1/u.L) (c.ramp w N):=by
 simpa[ramp] using cap_cadd (c.Ha N) (c.Ja w N)
lemma Nd:(c.BA w N).Fits (c.depth N) :=
 c.bG w N (c.Yd N w)
lemma zKW [PriceTheory] (I) (t):c.Uncolored I (c.S.suffix c.slot t):=by
 refine Uncolored.factor (λg _ =>
  c.S.act_suffix _ _ (d.script.rat_lift (Op.rat_gate g))) (Fee.keep c.S.menu c.slot.val t)
  (λZ => ?_)
 rw [inf_comm]
 exact c.S.len_suffix_inf _ _ _ ((c.S.good Z).resizes_view _)
lemma zKT [PriceTheory] (I) (t):c.Uncolored I (cut (c.depth N) t):=by
 rw [PF]
 exact c.zKW _ _
namespace Primer
variable{c w N}[PriceTheory]{J:ArchKit d.arena}{Y Z:c.Flag}(h:c.Primer w J N Y Z)
include h
lemma masked:c.Masked Z:=⟨h.simple,h.mask⟩
lemma qUW:c.Masked (c.work N Z):=h.masked.sum (c.qUR _)
lemma qUS:c.Masked (c.load w N Z):=h.qUW.sum (c.qUT ..)
lemma qUU {T:d.script.Bop} (r:T.Rat):c.Masked (c.g5 N T Z) :=
 h.qUW.unwarp λ _ hx=>FinSum.Mask.comap hx r
set_option maxRecDepth 4096 in
lemma Yv:InCap (-(2*C0)) (2*C0) (c.work N Z):=by
 have hh:=cap_cadd h.cap (c.Ha N)
 exact⟨(anchor_mono (by norm_num[C0])).trans hh.1,hh.2.trans (anchor_mono (by (simp only[C0];have:=u.L_pos;field_simp;nlinarith[u.ubL,u.L_pos])))⟩
lemma Ia:InCap (-(2*C0) - r0) (2*C0) (c.load w N Z):=by
 simpa only[load,add_zero,dcT] using cap_cadd h.Yv (c.Ja w N)
lemma qls(T):InCap (-(2*C0)) (2*C0) (c.g5 N T Z):=h.Yv.unwarp _
lemma TT (t):c.P.Fresh w.probe (cut (c.work N Z) t):=by
 have b:=(c.P.basis_fresh w.probe).toIsSublattice
 exact(SimpleOn.cadd ⟨h.simple,h.fresh⟩ ⟨c.Ko _,c.Yd _ w⟩ b).mem t
lemma qnH (T:c.Tensor):
  ∃ I:Finset ℕ,Disjoint I c.l.mark.bits /\ ∀ t,c.Uncolored I (cut (c.work N Z) t):=by
 obtain ⟨I,d,z⟩:=h.clean
 refine ⟨I,d,?_⟩
 exact (SimpleOn.cadd ⟨h.simple,z⟩ ⟨c.Ko _,c.zKT _ I⟩
  (Uncolored.basis T d).toIsSublattice).mem
lemma qSY:c.load w N Z=cadd Z (c.ramp w N):=by
 have k:=c.bG w N h.fresh
 have l:=c.Nd w N
 simpa only [load,ramp,work,offset,l.add_eq_cadd,(k.cadd l).add_eq_cadd]
  using(k.cadd_add_right l (tilt N)).symm
lemma qSW:c.load w N Z=cadd (cadd Z (c.offset w N)) (c.depth N):=by
 have k:=c.bG w N h.fresh
 have l:=c.Nd w N
 rw [load,work,cadd_comm Z,cadd_comm _ (c.depth N),offset, <- k.add_eq_cadd,
  l.cadd_add_right k,(l.cadd k).add_eq_cadd]
lemma zea {s:Switch d.arena c.M} {X X':d.script.Bop}
  (r:X.Rat) (p:∀ σ,Close w J c.l s (X σ) (X' σ)):
  gap (unwarp (c.P.act X) (c.load w N Z)) (unwarp (c.P.act X') (c.load w N Z)) ≤
   scale c.q/u.P^(2*A):=by
 rw [h.qSW,unwarp_cadd,unwarp_cadd (c.P.act X'),
  c.zLf _ r,c.zLf _ (λσ=>(p σ).finalEligible.rat)]
 refine le_trans ?_ (h.paths s X X' p)
 suffices ∀ x y z:c.Flag,gap (cadd x z) (cadd y z)<=gap x y from this _ _ _
 intro x y z
 have l:cadd (x⊓y) z<=cadd x z⊓cadd y z :=
  le_inf (cadd_mono inf_le_left AY) (cadd_mono inf_le_right AY)
 have g:=len_mono l
 rw [len_cadd] at g
 rw [gap_eq,gap_eq x,len_cadd]
 linarith only[g]
end Activation.Scene.Primer
end RFS
end
end OAI.NumberTheory
end
