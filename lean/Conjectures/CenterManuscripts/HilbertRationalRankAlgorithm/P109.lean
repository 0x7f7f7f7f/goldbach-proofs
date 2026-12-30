import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P107
/- SPDX-License-Identifier: Apache-2.0
Modified for this proof from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
CGandGameEngineLearner/goldbach-proofs@e1d01966a06688ad52742408695dc1c57c922722
and cadamcat/tate-shafarevich-finiteness-lean4@7f684fc5d47bc2c0db67b59a84d9485c237994bf.
https://www.apache.org/licenses/LICENSE-2.0 -/
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open OAI.NumberTheory.RankCircuits.NSA
namespace OAI.NumberTheory.EllipticRank.PlateBuild
open OAI.NumberTheory.RankCircuits NSA Growth Engine HX Little
def qCx:Alphabet where
 Tag:=PUnit
 Target:=Type
 Coef _ a:=a->ℤ
 Sensor _:=ULift (ℕ×ℕ)
def letters:=std qCx
def tgt (A:NSA.Obj.{0}):Target letters:=(by refine (im (ad start A) _).pick ?_;exact (λρ=>ρ.2))
def ix (a:Target letters):NSA.Obj.{0}:=(obj (ad start a) (λρ=>ρ.2))
@[simp] lemma qKE (A):ix (tgt A)=A:=by (refine (ask (ad start A) _).use ?_;rintro ⟨_,A⟩);rfl
@[simp] lemma zHl (a):tgt (ix a)=a:=by (refine (ask (ad start a) _).use ?_;rintro ⟨_,a⟩);rfl
lemma zHm:Function.Surjective tgt:=λa=>⟨_,zHl a⟩
lemma zHk:Function.Injective tgt:=λ _ _ e=>by simpa using congrArg ix e
def zw4 {a} (r:Sensor (s:=letters) a):(fixed ℕ):=(by refine (im (ad (ad start a) r) _).pick ?_;exact (λρ=>(ρ.2.down.1)))
def handle {a} (r:Sensor (s:=letters) a):(fixed ℕ):=(by refine (im (ad (ad start a) r) _).pick ?_;exact (λρ=>(ρ.2.down.2)))
def issue (a:Target letters) (n x:(fixed ℕ)):Sensor a:=(by refine (im (ad (ad (ad start a) n) x) _).pick ?_;exact (λρ=>{ down:=(ρ.1.2,ρ.2) }))
private lemma qKz {T:Probe} {a:T->Target letters} {n x:T->fixed ℕ}
  (ha:Plot a) (hn:Plot n) (hx:Plot x) :
  Plot (λi=>issue (a i) (n i) (x i)) :=
 Transfer.Prog.plot_read ((ρ:(ρ:(_:PUnit.{1})×Type)×ℕ)×ℕ)
  (λ _=>ULift.{1} (ℕ×ℕ)) (λρ=>⟨ρ.1.2,ρ.2⟩)
  (Transfer.Prog.plot_push _ (λ _=>ℕ) (Transfer.Prog.plot_push _ (λ _=>ℕ)
   (Transfer.Prog.plot_push _ (λ _=>Type) (legal_auto Transfer.Prog.empty T) ha) hn) hx)
@[simp] lemma zw5 (a n x):zw4 (issue a n x)=n:=by (refine (ask (ad (ad (ad start a) n) x) _).use ?_;rintro ⟨⟨⟨_,a⟩,n⟩,x⟩);rfl
@[simp] lemma qGH (a n x):handle (issue a n x)=x:=by (refine (ask (ad (ad (ad start a) n) x) _).use ?_;rintro ⟨⟨⟨_,a⟩,n⟩,x⟩);rfl
abbrev port {D} (A:Wire D):=tgt A.ix
lemma qPP {D}:Legal (@port D):=by unfold port;exact λI=>plot_fun λJ r x a=>Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto Transfer.Prog.empty J) (Plot.app (Wire.legal_ix J) ‹Plot x›))
variable {D G:Scale} {kx:Sig G} {C:HX G kx} {h:D<=G} {X:C.Obj}
variable (p:Plate h X)
def qKA:ℕ -> ∀ A:Wire D,(fixed ℕ)->(on h X A).Sub
| 0=>λ _ _=>⊥
| n+1=>p.browse n
def zHh (A:Wire D) (n x:(fixed ℕ)):=qKA p (Function.invFun std n) A x
lemma zHi (A:Wire D) (n:ℕ) (x):zHh p A (std n) x=qKA p n A x:=by
 rw [zHh,Function.leftInverse_invFun std_injective]
lemma qPf (n):Legal (qKA p n):=by
  cases n with
  | zero =>
    refine legal_fun λP A hA=>plot_fun λQ u _ _ => ?_
    exact Obj.Sub.legal_bot.map ((((legal_on Q).app (plot_proof λ _=>h)).app
      (legal_auto X Q)).app (hA.reindex u))
  | succ n=>exact p.legal_browse n
def qjk (A:Wire D) (r:Sensor (port A)) :=
 zHh p A (zw4 r) (handle r)
lemma qjm (A:Wire D) (n:ℕ) (x) :
  qjk p A (issue (port A) (std n) x)=qKA p n A x:=by
 simp [qjk,zHi]
def qck (I:NSA.Obj.{0}) (n x:(fixed ℕ)) :=
 (∃ k,n=std k) /\ ∃ _small:D.Small I,p.Tight (zHh p ⟨I⟩ n x)
def Valid {a:Target letters} (r:Sensor a):=qck p (ix a) (zw4 r) (handle r)
lemma zLG {I} {r:Sensor (tgt I)} (hr:Valid p r):D.Small I :=
 (show qck p I _ _ from by simpa only [Valid,qKE] using hr).2.choose
lemma zLB {A:Wire D} {r:Sensor (port A)} :
  Valid p r↔(∃ k,zw4 r=std k)/\p.Tight (qjk p A r):=by
 rw [Valid,show ix (port A)=A.ix from qKE _,qck]
 exact and_congr_right λ _ =>
  ⟨λ⟨_,h⟩=>h,λh=>⟨A.small,h⟩⟩
def zfp:ℕ -> ∀ (A:Wire D),(fixed ℕ)->(fixed ℕ)->(on h X A).Sub
| 0=>λA _=>qKA p 0 A
| k+1=>λA n x =>
 if n=std (k+1:ℕ) then qKA p (k+1) A x else zfp k A n x
lemma qPJ (k):Legal (zfp p k):=by
  induction k with
  | zero=>unfold zfp;exact λI=>plot_fun λJ r x a=>plot_fun λJ_1 r x_1 a=>Plot.app (qPf p 0 J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))
  | succ k ih =>
    unfold zfp
    generalize zfp p k=f at *
    exact λI=>plot_fun λJ r x a=>plot_fun λJ_1 r x_1 a=>plot_fun λJ_2 r_1 x_2 a=>plot_ite (Plot.app (Plot.app (Plot.app (legal_internal_eq J_2) (legal_auto (fixed ℕ) J_2)) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) (legal_auto (std (k+1)) J_2)) (Plot.app (Plot.app (qPf p (k+1) J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) ‹Plot x_2›) (Plot.app (Plot.app (Plot.app (ih J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) ‹Plot x_2›)
private lemma pick (A:Wire D) (k l:ℕ) (hl:l<=k) (x) :
    zfp p k A (std l) x=zHh p A (std l) x:=by
  induction k with
  | zero =>
    obtain rfl:=Nat.eq_zero_of_le_zero hl
    rw [zfp,zHi]
  | succ k ih =>
    simp only [zfp,std_inj]
    split
    · subst l;rw [zHi]
    · exact ih (by omega)
private lemma uniform (P:Probe) (n:P->(fixed ℕ)) (hn:∀ i, ∃ l,n i=std l)
  (pn:Plot n) :
  ∃ k:ℕ, ∀ i, ∃ l≤k,n i=std l:=by
 cases isEmpty_or_nonempty P
 · exact ⟨0,λi=>isEmptyElim i⟩
 rename_i ne
 have:HFinite P:=Testable.finite
 have q:Legal n:=by exact λI=>Plot.asLegal pn I
 obtain ⟨i,g⟩:∃ i, ∀ j,n j<=n i:=by
  obtain ⟨f,hf⟩:=q.internal
  rw [hf];(revert this ne;refine (askSt (adB1 (adB1 start P.obj) f) _).use ?_;rintro ⟨⟨_,cap0⟩,f⟩ ne this);exact Finite.exists_max _
 obtain ⟨k,e⟩:=hn i
 refine ⟨k,λj => ?_⟩
 obtain ⟨l,t⟩:=hn j
 exact ⟨l,by simpa [e,t] using g j,t⟩
def znl (A:Wire D) (r:Sensor (port A)) (_:Valid p r) :=
 qjk p A r
set_option maxHeartbeats 150000 in
lemma qPY:Legal (znl p):=by
 suffices p4h:∀ (I:Probe) (x:NSA.Obj.El ↑I->Little.Wire D),Plot x -> ∀ (x_1:(i:NSA.Obj.El ↑I)->Sensor (port (x i))),Plot x_1 -> ∀ (x_2:∀ (i:NSA.Obj.El ↑I),Valid p (x_1 i)),Plot x_2->Plot λi=>znl p (x i)
   (x_1 i) (x_2 i) from λI=>plot_fun λJ r x a=>plot_fun λJ_1 r x_1 a=>plot_fun λJ_2 r_1 x_2 a=>p4h J_2 (λj=>x (ieval r (ieval r_1 j))) (Plot.reindex (Plot.reindex ‹Plot x› r) r_1) (λj=>x_1 (ieval r_1 j))
   (Plot.reindex ‹Plot x_1› r_1) x_2 ‹Plot x_2›
 refine λT A hA r hr v hv=>(?_:Plot λi=>znl p (A i) (r i) (v i))
 obtain ⟨k,g⟩:=uniform T (λi=>zw4 (r i)) (λi=>(v i).1) (by exact Transfer.Prog.plot_read ((ρ:(_:PUnit.{1})×qCx.Target)×qCx.Sensor ρ.2) (λρ=>ℕ) (λρ=>ρ.2.down.1) (Transfer.Prog.plot_push
   ((_:PUnit.{1})×qCx.Target) (λρ=>qCx.Sensor ρ.2) (Transfer.Prog.plot_push PUnit.{1} (λρ=>qCx.Target) (legal_auto Transfer.Prog.empty T) (Plot.app (qPP T) hA)) hr))
 have e:(λi=>znl p (A i) (r i) (v i)) =
    λi=>zfp p k (A i) (zw4 (r i)) (handle (r i)):=by
   funext i
   obtain ⟨l,h,e⟩:=g i
   rw [znl,qjk,e,pick _ _ _ _ h]
 rw [e];exact Plot.app (Plot.app (Plot.app (qPJ p k T) hA) (Transfer.Prog.plot_read ((ρ:(_:PUnit.{1})×qCx.Target)×qCx.Sensor ρ.2) (λρ=>ℕ) (λρ=>ρ.2.down.1) (Transfer.Prog.plot_push
   ((_:PUnit.{1})×qCx.Target) (λρ=>qCx.Sensor ρ.2) (Transfer.Prog.plot_push PUnit.{1} (λρ=>qCx.Target) (legal_auto Transfer.Prog.empty T) (Plot.app (qPP T) hA)) hr))) (Transfer.Prog.plot_read
   ((ρ:(_:PUnit.{1})×qCx.Target)×qCx.Sensor ρ.2) (λρ=>ℕ) (λρ=>ρ.2.down.2) (Transfer.Prog.plot_push ((_:PUnit.{1})×qCx.Target) (λρ=>qCx.Sensor ρ.2) (Transfer.Prog.plot_push PUnit.{1} (λρ=>qCx.Target)
   (legal_auto Transfer.Prog.empty T) (Plot.app (qPP T) hA)) hr))
abbrev eye (A:Wire D):=issue (port A) (std (0:ℕ)) 0
lemma qOT:Legal (@eye D) :=
 legal_fun λJ A ha=>qKz (qPP.map ha) (legal_auto (std 0) J) (legal_auto 0 J)
lemma qjl (A:Wire D):qjk p A (eye A) = ⊥ := qjm p A 0 _
lemma zLA (A:Wire D):Valid p (eye A):=by
 rw [zLB,qjl]
 exact ⟨⟨_,zw5 ..⟩,p.tight_bot A⟩
lemma encode {P:Probe} (A:P->Wire D)
  {U:∀ i,(on h X (A i)).Sub} (t:∀ i,p.Tight (U i))
  (ha:Legal A:=by assumption) (hu:Legal U:=by assumption) :
  ∃ r:∀ i,Sensor (port (A i)),Legal r ∧
   (∀ i,Valid p (r i)) /\ ∀ i,qjk p (A i) (r i)=U i:=by
 obtain ⟨n,g⟩:=p.enum_all ha hu t
 obtain ⟨f,l⟩:=g n le_rfl
 have e (i):qjk p (A i) (issue _ (std (n+1)) (f i))=U i :=
  (qjm ..).trans (l i)
 refine ⟨λi=>issue (port (A i)) (std (n+1)) (f i), ?_,λi=>(zLB p).mpr ⟨⟨_,zw5 ..⟩,by rw [e];exact t i⟩,e⟩
 exact legal_fun λJ x hx=>qKz (qPP.map (ha.map hx))
  (legal_auto (std (n+1)) J) ((legal_ieval_const f).map hx)
end OAI.NumberTheory.EllipticRank.PlateBuild
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX.Dense
open NSA Growth Glaze Matrix
open scoped Classical
structure Mic (I:Type) where
 picks:I->Prop
 point:I->I
 inj {i j}:picks i->picks j->point i=point j->i=j
variable {I:Type}
namespace Mic
variable (m n:Mic I)
def mat:Matrix I I ℤ := .of λi j=>if m.picks i/\j=m.point i then 1 else 0
variable [Fintype I]
lemma left (A:Matrix I I ℤ) (i j) :
  (m.mat*A) i j=if m.picks i then A (m.point i) j else 0:=by
 by_cases h:m.picks i <;> (rw [Matrix.mul_apply];simp [mat,h])
lemma right (A:Matrix I I ℤ) (i j) :
  (A*m.matᵀ) i j=if m.picks j then A i (m.point j) else 0:=by
 by_cases h:m.picks j <;> (rw [Matrix.mul_apply];simp [mat,h])
lemma sandwich (A:Matrix I I ℤ) (i j) :
  (m.mat*A*n.matᵀ) i j=if m.picks i/\n.picks j then A (m.point i) (n.point j) else 0:=by
 rw [right,left];split_ifs <;> grind
lemma qVf:Guard 0 (pushZ m.mat):=by
 rw [Guard.iff];intro i
 by_cases h:m.picks i <;> simp [pushZ,mat,h]
 rw [Finset.sum_eq_single (m.point i)]
 · simp [weight]
 · intros;simp_all
 · simp
lemma mat_guard':Guard 0 (pushZ m.matᵀ):=by
 rw [Guard.iff];intro i
 simp only [pushZ,map_apply,transpose_apply,mat,of_apply]
 by_cases h:∃ j,m.picks j/\i=m.point j
 · obtain ⟨j,hj,rfl⟩:=h
   rw [Finset.sum_eq_single j]
   · simp [hj,weight]
   · intro k _ ne
     rw [ite_eq_right (λg=>ne (m.inj g.1 hj g.2.symm))];simp
   · simp
 · have n (j):¬(m.picks j/\i=m.point j):=λp=>h ⟨j,p⟩
   simp [n]
end Mic
structure Layout (I:Type) (k:ℕ) where
 side:I->Bool
 code:I->List Bool
 len (i):(code i).length=k
 inj {i j}:side i=side j->code i=code j->i=j
 find (w:List Bool):I
 found (w:List Bool):w.length=k->side (find w)=false/\code (find w)=w
namespace Layout
variable {k:ℕ}
lemma qy8 [Finite I] [Nonempty I] :
   Nonempty (Layout I (Nat.log 2 (Nat.card I))):=by
 let:=Fintype.ofFinite I
 rw [Nat.card_eq_fintype_card]
 generalize hk:Nat.log 2 (Fintype.card I)=k
 let W:=List.Vector Bool k
 have c:Fintype.card W=2^k:=by simp [W]
 have a:2^k<=Fintype.card I:=hk ▸ Nat.pow_log_le_self _ Fintype.card_ne_zero
 have b:Fintype.card I<2^k*2:=by
   rw [← pow_succ,← hk]
   exact Nat.lt_pow_succ_log_self (by decide) _
 let t:=Fintype.card I - 2^k
 let e:I ≃ W ⊕ Fin t:=Fintype.equivOfCardEq (by
   rw [Fintype.card_sum,c,Fintype.card_fin];omega)
 obtain ⟨f⟩:Nonempty (Fin t ↪ W):=Function.Embedding.nonempty_of_card_le (by
   rw [Fintype.card_fin,c];omega)
 refine ⟨⟨λi=>(e i).isRight,λi=>((e i).elim id f).1,
   λi=>((e i).elim id f).2, ?_,
   λw=>if h:w.length=k then e.symm (.inl ⟨w,h⟩) else Classical.ofNonempty, ?_⟩⟩
 · intro i j eq c
   apply e.injective
   revert eq c
   cases e i <;> cases e j <;> simp
   · exact λh=>Subtype.ext h
   · exact λh=>f.injective (Subtype.ext h)
 · intro w hw
   simp [hw];exact ⟨rfl,rfl⟩
variable (l:Layout I k)
def tone (d:ℕ) (i:I):=(l.code i)[d]?.getD false
def low (d:ℕ) (i:I):=((l.code i).take d).reverse
def high (d:ℕ) (i:I):=(l.code i).drop d
lemma qT4 {d} (hd:d<k) (i) :
  l.low (d+1) i=l.tone d i :: l.low d i:=by
 have h:d<(l.code i).length:=(l.len i).symm ▸ hd
 unfold low tone
 rw [List.take_succ_eq_append_getElem h,List.getElem?_eq_getElem h,List.reverse_append];rfl
def run (d:ℕ) (A:Letter):Matrix I I ℤ := .of λi j =>
 if l.side i=false/\l.side j=false/\l.high d i=l.high d j
 then A (l.low d i) (l.low d j) else 0
lemma run_add (d) (A B):l.run d (A+B)=l.run d A+l.run d B:=by
 ext;simp [run];split <;> simp
lemma zsO (d) (x:ℤ) (A):l.run d (x•A)=x•l.run d A:=by
 ext;simp [run]
def qxv (s:Bool):Mic I where
 picks i:=l.side i=s
 point i:=l.find (l.code i)
 inj {i j} hi hj eq:=l.inj (hi.trans hj.symm) (by
  rw [← (l.found _ (l.len i)).2,eq,(l.found _ (l.len j)).2])
lemma run_zero (A) :
   l.run 0 A=(A [] [])•(l.qxv false).mat:=by
 ext i j
 by_cases hi:l.side i=false
 · have f:l.find (l.code i)=i:=l.inj ((l.found _ (l.len i)).1.trans hi.symm)
    (l.found _ (l.len i)).2
   have:(l.side j=false/\l.code i=l.code j)↔j=i :=
    ⟨λh=>(l.inj (hi.trans h.1.symm) h.2).symm,by rintro rfl;exact ⟨hi,rfl⟩⟩
   simp [run,high,low,qxv,Mic.mat,hi,f,this]
 · simp [run,qxv,Mic.mat,hi]
def qBW (d:ℕ) (s a:Bool):Mic I where
  picks i:=l.side i=false/\l.tone d i=s
  point i:=l.find ((l.code i).set d a)
  inj {i j} hi hj eq:=by
    apply l.inj (hi.1.trans hj.1.symm)
    have g u:((l.code u).set d a).length=k:=by simp [l.len]
    have e:(l.code i).set d a=(l.code j).set d a:=by
      rw [← (l.found _ (g i)).2,eq,(l.found _ (g j)).2]
    have b u (hu:l.tone d u=s):((l.code u).set d a).set d s=l.code u:=by
      rw [List.set_set]
      rcases lt_or_ge d (l.code u).length with h | h
      · rw [← hu,tone,List.getElem?_eq_getElem h]
        exact List.set_getElem_self h
      · rw [List.set_eq_of_length_le h]
    rw [← b i hi.2,e,b j hj.2]
lemma qBY {d} (hd:d<k) (s a) (i) :
  let j:=(l.qBW d s a).point i
  l.side j=false/\l.high d j=a :: l.high (d+1) i/\l.low d j=l.low d i:=by
 have h:=l.found ((l.code i).set d a) (by simp [l.len])
 simp only [qBW,high,low,h.1,true_and,h.2]
 have n:d<((l.code i).set d a).length:=by simpa [l.len]
 rw [List.drop_eq_getElem_cons n,List.getElem_set_self,List.drop_set,List.take_set,
  List.set_eq_of_length_le (l:=(l.code i).take d) (by simp)]
 simp
variable [Fintype I]
lemma child {d} (hd:d<k) (s t a b) (A) (i j) :
  ((l.qBW d s a).mat*l.run d (bit A s t)*(l.qBW d t b).matᵀ) i j =
   if l.tone d i=s/\l.tone d j=t/\a=b then l.run (d+1) A i j else 0:=by
 rw [Mic.sandwich]
 simp only [run,of_apply,l.qT4 hd,l.qBY hd,List.cons.injEq,bit,true_and]
 simp only [qBW]
 split_ifs <;> grind
lemma recovery {d} (hd:d<k) (a b) (A) :
  let f:=λs t =>
   (l.qBW d s a).mat*l.run d (bit A s t)*(l.qBW d t b).matᵀ
  (f false false+f false true)+(f true false+f true true) =
   if a=b then l.run (d+1) A else 0:=by
 ext i j
 simp only [Matrix.add_apply,l.child hd]
 cases l.tone d i <;> cases l.tone d j <;> by_cases h:a=b <;> simp [h]
def input (s:Bool) (w:List Bool):I :=
 if h:∃ i,l.side i=s/\l.code i=w.reverse then h.choose else l.find []
lemma qJS (i):l.input (l.side i) (l.code i).reverse=i:=by
 rw [input];split_ifs with h
 · exact l.inj h.choose_spec.1 (h.choose_spec.2.trans (by simp))
 · exact (h ⟨i,rfl,by simp⟩).elim
def zBA (M:Matrix I I ℤ) (s t:Bool):Letter :=
 λu v=>M (l.input s u) (l.input t v)
lemma span (M:Matrix I I ℤ) :
  let f:=λs t =>
   (l.qxv s).mat*l.run k (l.zBA M s t)*(l.qxv t).matᵀ
  (f false false+f false true)+(f true false+f true true)=M:=by
 ext i j
 have take (i):(l.code i).take k=l.code i:=List.take_of_length_le (l.len i).le
 have drop (i):(l.code i).drop k = []:=List.drop_of_length_le (l.len i).le
 have g s t :
   ((l.qxv s).mat*l.run k (l.zBA M s t)*(l.qxv t).matᵀ) i j =
    if l.side i=s/\l.side j=t then M i j else 0:=by
  rw [Mic.sandwich];simp only [qxv]
  split <;> try rfl
  next h =>
   obtain ⟨rfl,rfl⟩:=h
   simp [run,l.found _ (l.len i),l.found _ (l.len j),low,high,drop,take,
    zBA,qJS]
  next h=>simp [h]
 simp only [Matrix.add_apply,g]
 cases l.side i <;> cases l.side j <;> simp
end Layout
end RankCircuits.HX.Dense
end OAI.NumberTheory
end
noncomputable section
open OAI.NumberTheory.RankCircuits renaming HX.Hom-> WD,NSA.fixed-> ND,NSA.Legal-> LD,NSA.Scale-> TD
section
open OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.NSA.Pin21
section
open OAI.NumberTheory.RankCircuits.Growth
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX ScaleSeq OAI.NumberTheory.RankCircuits.HX.Obj
namespace Span
variable{z:Plates true}[Rooted z](b:Span z)
lemma zlS {s p m} (hs:z.Live s) (hp:z.Has p)
   (hm:z.Valid m) (r:m.IsRatio)
   {e} (he:z.Seat e) :
   b.amount*z.G.res (z.fare p e*s.nu)<=b.spread (z.powY s p m e).range:=by
 have funds:=z.fare_nonneg p e
 have fd:=z.fare29 hp he
 have f:=fd.mono (by letI:PrismAPI:=prismAPI;exact z.dLeG)
 rw [L3 f ((z.nu29 hs).mono (by letI:PrismAPI:=prismAPI;exact z.dLeG)),← AK]
 have hl:LD (λt=>b.spread (z.powY t p m e).range):=by
   refine T4 λI t h => ?_
   have P:=C4 p I
   have M:=C4 m I
   have V:=((z.legal_Y.map h).app P).app M
   have f:=(((z.legal_powY.map h).app P).app M).app (C4 e I)
   exact ((((b.legal_spread.map h).app P).app M).app (((Hom.legal_range.map V).app V).app f))
 refine Slot.tighten (hs.mod.zn6 (by letI:PrismAPI:=prismAPI;exact z.dLeG)) (λt=>b.spread (z.powY t p m e).range)
   (TZ b.qfa (by (exact Scale.res_weak_pos z.G funds))) ?_ ?_
 · intro t l r i j
   have ht:=hs.mono i.le
   exact b.zCM ht hp hm j
     (z.res_pow ht hp hm j.left.le e) (z.res_pow ht hp hm j.right.le e)
 intro t i
 have ht:=hs.mono i.le
 have sfx:(z.powY t p m e).range ≤
     (z.Y t p m).rollIm (z.G.res (z.fare p e*t.b⁻¹)) :=
   z.powY_range_le ht hp hm (f.mul (ht.mod.zn2.mono (by letI:PrismAPI:=prismAPI;exact z.dLeG))) (by
     rw [Mode.flag,da5 r,mul_zero,sub_zero,AK,
      inv_mul_cancel₀ t.b_pos.ne',XU]
     (apply W5;linarith only []))
 rw [show b.amount*z.G.res (z.fare p e)*z.G.res (t.mu/t.b) =
     z.G.res (z.fare p e*t.b⁻¹)*(z.mass b.U*z.G.res t.mu - z.mass b.L*z.G.res t.mu) by
   rw [JJ,L3 (ht.mu.2.mono (by letI:PrismAPI:=prismAPI;exact z.dLeG)) (ht.mod.zn2.mono (by letI:PrismAPI:=prismAPI;exact z.dLeG)),L3 f (ht.mod.zn2.mono (by letI:PrismAPI:=prismAPI;exact z.dLeG))]
   unfold amount
   ring]
 exact zC0 (z.knot_mono b.le ..) (z.free_Y_mass ht hp hm)
   (b.syncL.qDg ht hp _) (b.syncU.qDg ht hp _)
   (GX (z.mass_mono b.le) (B35.nonneg (ht.mu.2.mono (by letI:PrismAPI:=prismAPI;exact z.dLeG)) t.mu_pos.le))
   (by linarith only[z.bar29 (fd.mul ht.mod.zn2),z.B_pos]) (inf_le_right.trans sfx)
end Span
namespace Sync
variable{z:Plates true}[Rooted z]{U}(u:Sync z U){s p m}(hs:z.Live s)(hp:z.Has p)(hm:z.Valid m)
include u hs hp hm
lemma bW {e} (he:z.Seat e) :
  (z.knot U s p m).leak (z.powY s p m e).range=z.mass U*z.G.res (z.fare p e*s.nu):=by
 have hr:=z.valid_ratio.twist (z.mod_gapBill hs hp z.valid_ratio hm)
 have j:=z.sub_gapBill s p .ratio m
 refine (tilt (z.free_Y_mass hs hp hr) (z.free_Y_mass hs hp hm)
  (u.qDg hs hp _) (u.qDg hs hp _)
  (z.powY_fly hs hp hr hm j e) (u.fly hs hp hr hm j)
  (u.fly hs hp hm hm (z.flies_pow ..))
  (z.cW hs hp hr he) (z.cW hs hp hm he) (z.Lw hs hp hr hm j)).trans ?_
 refine u.qyS (z.powY s p _ e).range ?_
  (λb=>b.zlS hs hp hr (by simp [Mode.IsRatio]) he)
 rw [Sub.top_leak,z.dim_powY hs hp hr he,(z.free_Y_mass hs hp hr).dim]
 ring
end OAI.NumberTheory.RankCircuits.Square.Sync
end
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX
section
open ScaleSeq OAI.NumberTheory.RankCircuits.HX.Obj
section
variable{G:TD}{κ:Sig G}{C:HX G κ}[C.Rolls]{X Y:C.Obj}{S L U:X.Sub}
lemma qqE
  {f:(WD X X)} {g:(WD Y Y)} {p:(WD S.obj Y)}
  (mount:Mounts f g p p)
  {d B k m} (e:S=X.rollIm d) (fx:X.Free B k) (fu:U.Free B m)
  (h:L<=U) :
  (drip p U).leak g.range - (drip p L).leak g.range ≤
   U.leak (L⊔f.range):=by
 have pre:S.inc.preimage (U.roll d)=S.inc.preimage U:=by
  rw [← fu.inf_rollIm fx, <- e]
  apply HX.Obj.Sub.ext;intro x
  simp
 have post :
   p.image (S.inc.preimage ((L⊔f.range).roll d))<=drip p L⊔g.range:=by
  apply Hom.image_le.mpr
  intro s a ha
  obtain ⟨_,v,av⟩:=Sub.mem_roll.mp (Hom.mem_preimage.mp ha)
  obtain ⟨x,xl,_,fy,rfl⟩:=Sub.mem_sup.mp v
  obtain ⟨y,rfl⟩:=Hom.mem_range.mp fy
  have v (z:X.El s):((S).contains (z.roll d)):=by rw [e];exact mem_rollIm.mpr ⟨_,rfl⟩
  obtain ⟨t,i,j⟩:=mount.lift (S.inObj _ (v y))
  have:a=S.inObj _ (v x)+t:=S.inc_injective (by simpa [i] using av.symm)
  rw [G5,this,Hom.apply_add,j]
  exact Sub.mem_sup.mpr ⟨_,Hom.mem_image.mpr ⟨_,Hom.mem_preimage.mpr
   (by simpa using L.roll_mem d xl),rfl⟩,_,Hom.mem_range.mpr ⟨_,rfl⟩,rfl⟩
 refine le_trans ?_ (Sub.leak_roll_le _ _ d)
 refine le_trans ?_ (S.inc.leak_preimage_le ..)
 rw [pre]
 refine le_trans ?_ (p.leak_image_le ..)
 refine le_trans ?_ (Sub.leak_anti_right _ post)
 change _<=(drip p U).leak _
 rw [Sub.leak_eq,Sub.leak_eq,Sub.leak_eq,← sup_assoc,
  sup_eq_left.mpr (drip_mono p h)]
 linarith
end
namespace Span
variable{z:Plates true}[Rooted z](b:Span z)
lemma zOc {s p} (hs:z.Live s) (hp:z.Has p) {e} (he:z.Seat e) :
  z.G.res (z.fare p e*s.nu)*b.amount ≤
   (z.knot₂ b.U s p).leak (z.knot₂ b.L s p⊔(z.wind₂ s p e).range):=by
 have h:Mounts (z.wind₂ s p e) (z.powY s p .canon e) _ _ :=
  z.pour_ver hs hp z.zOQ z.valid_canon z.valid_canon (z.ok_powMat p e) (z.flies_pow ..)
 unfold amount
 rw [WU,sub_mul, <- b.syncU.bW hs hp z.valid_canon he,
  <- b.syncL.bW hs hp z.valid_canon he]
 exact qqE h (z.zJU hs hp) (z.free_Y₂_mass hs hp)
  (b.syncU.free_knot₂ hs hp) (z.knot₂_mono b.le ..)
end Span
namespace Plates
variable(z:Plates true)[Rooted z]
omit [Rooted z] in
lemma zao {x p} (hp:z.Has p) {U V:(z.V x).Sub}
  (h:z.onDouble p (U⊓V)=z.onDouble p U⊓z.onDouble p V) :
  z.onDouble p (U⊔V)=z.onDouble p U⊔z.onDouble p V:=by
 symm
 apply Sub.eq_of_le_of_dim_ge (sup_le (z.zan p le_sup_left)
  (z.zan p le_sup_right))
 have d:=Sub.dim_inf_add_sup (z.onDouble p U) (z.onDouble p V)
 rw [← h,(z.qDi hp _).dim,(z.qDi hp _).dim,(z.qDi hp _).dim,
  <- MV,← Sub.dim_inf_add_sup,MV] at d
 rw [(z.qDi hp _).dim]
 exact(add_left_cancel d).ge
lemma zMB {x y A p} (hp:z.Has p) (t:z.Pass x y A)
  {U:(z.V x).Sub} {D S:(z.V y).Sub}
  (h:(z.vx x y A).image U⊔D=S) :
  (z.onDouble p S).leak ((z.vy₂ p x y A).image (z.onDouble p U)⊔z.onDouble p D) ≤
   (1+z.Q.δ)*(z.height U.zone+z.height D.zone):=by
 subst S
 rw [Sub.leak_eq,sup_eq_left.mpr (sup_le (z.zap t hp le_sup_left)
  (z.zan p le_sup_right))]
 have g :
   2*z.B*((z.vx x y A).image U).leak D -
    ((z.vy₂ p x y A).image (z.onDouble p U)).leak (z.onDouble p D) ≤
   (1+z.Q.δ)*(z.height U.zone+z.height D.zone):=by
  obtain ⟨i,xi⟩:=z.vx_desc t
  obtain ⟨j,yj⟩:=z.vy₂_desc hp t
  rw [← Sub.leak_zone,xi,i.zone_image,Zone.leak_eq,sup_assoc,
   sup_eq_right.mpr D.lo, <- Zone.leak_eq,
   <- Sub.leak_zone,yj,j.zone_image,Zone.leak_eq _ (z.onDouble p D).zone,sup_assoc,
   sup_eq_right.mpr (z.onDouble p D).lo, <- Zone.leak_eq,
   z.zPi,z.zPi]
  exact z.Q.rebate_one hp _ _ _
 rw [Sub.leak_eq,mul_sub,Sub.leak_eq,(z.qDi hp _).dim] at g
 rw [(z.qDi hp _).dim]
 linarith only[g]
end Plates
lemma Params.qDV (z:Params) (p e):z.Full (z.powMat p e):=by
 unfold powMat
 apply z.full_scalar
 (refine (askAt (ad (ad (ad start z.k) p) e) _).use ?_;rintro ⟨⟨⟨_,cap0⟩,p⟩,e⟩)
 exact zpow_ne_zero _ (by exact_mod_cast p.prop.ne_zero)
namespace Sync
variable{z:Plates true}[Rooted z]{U}(u:Sync z U)
include u
lemma iJ (x):z.height (z.restrict U x).zone=0:=by
 rw [z.zPo]
 exact z.Q.ht_zero_inf u.ht (z.ht_v x)
lemma qyx {s p y} (hs:z.Live s) (hp:z.Has p) (hy:z.Wide y) :
  z.onDouble p ((z.ev s y).preimage (z.restrict U s.mu)) =
   (z.ey₂ s p y).preimage (z.knot₂ U s p):=by
 rw [← u.qyu hs hy.width (W5 (hs.lt.le.trans hy.2)), <- u.ey₂_eq hs hp hy,
  Hom.preimage_image,Hom.preimage_image]
 have e:z.onDouble p (z.ev s y).ker=(z.ey₂ s p y).ker:=by
  rw [← Sub.zone_inj,z.zPi,(z.ey₂_wide hs hp hy).2]
 rw [sup_comm,z.zao hp (by rw [e];exact (u.qLJ hs hp hy).1.symm),e,sup_comm]
 rfl
end Sync
namespace Span
variable{z:Plates true}[Rooted z](b:Span z)
def guard (s y) :=
 (z.ev s y).preimage (z.restrict b.L s.mu)⊓z.restrict b.U y
lemma qGf {s y A} (hs:z.Live s) (hy:z.Width y)
  (t:z.Pass s.mu y A) (f:z.Full A) :
  (z.vx s.mu y A).image (z.restrict b.U s.mu)⊔b.guard s y=z.restrict b.U y:=by
 have j:=b.syncU.vx t
 have i:(z.ev s y).image ((z.vx s.mu y A).image (z.restrict b.U s.mu))=z.restrict b.U s.mu:=by
  refine Sub.eq_of_le_of_dim_ge ((Hom.image_mono _ j).trans (b.syncU.ev hs hy)) ?_
  rw [← J5,z.ev_vx hs t,z.ev_self hs,Hom.comp_id,
   (z.ver_full hs t.cheap f).1.dim_image]
 rw [guard, <- sup_inf_assoc_of_le _ j,inf_eq_right]
 have k:=Hom.image_le.mp (b.syncU.ev hs hy)
 rw [← i,Hom.preimage_image,sup_comm] at k
 exact k.trans (sup_le_sup AY (Hom.ker_le_preimage ..))
lemma qGe {s y} (hs:z.Live s) (hy:z.Wide y) :
   z.G.res ((y-s.mu)*s.nu)*b.amount<=(1+z.rate)*z.height (b.guard s y).zone:=by
 obtain ⟨p,hp⟩:∃ p,z.Has p:=⟨_,z.q_mem⟩
 let e:=z.step p (y-s.mu)
 have pos:=sub_nonneg.mpr (hs.lt.le.trans hy.2)
 have step:AlmostEq z.sharp.v (z.fare p e) (y-s.mu):=z.step_sharp hp pos
 have mu:=hy.width.2.sub hs.mu.2
 have fee:z.d.Mod (z.fare p e) :=
   AlmostEq.grow (Scale.Tiny.mono step.symm ((by letI:PrismAPI:=prismAPI;exact z.dLeG.trans z.sharp_ge))) mu
 have he:z.Seat e:=z.undo29 p fee
 have mv:=(z.nu29 hs).mono (by letI:PrismAPI:=prismAPI;exact z.dLeG)
 have mf:=fee.mono (by letI:PrismAPI:=prismAPI;exact z.dLeG)
 rw [L3 (mu.mono (by letI:PrismAPI:=prismAPI;exact z.dLeG)) mv,
   (Scale.res_eq_iff (mu.mono (by letI:PrismAPI:=prismAPI;exact z.dLeG)) mf).mpr (Scale.Tiny.mono step.symm z.sharp_ge),
   <- L3 mf mv]
 have t:z.Pass s.mu y (z.powMat p e) :=
   z.zdQ hs.mu hy.width (step.le.balance (by linarith only []))
 have r:=z.zMB hp t (b.qGf hs hy.width t (z.qDV ..))
 rw [b.syncU.iJ _,zero_add] at r
 apply le_trans (b.zOc hs hp he)
 refine le_trans ?_ r
 refine le_trans ?_ ((z.ey₂ s p y).leak_image_le ..)
 rw [← b.syncU.ey₂_eq hs hp hy]
 apply Sub.leak_anti_right
 rw [Hom.image_sup,← J5,z.ey₂_vy₂ hs hp t,J5]
 refine sup_le ((Hom.image_le_range ..).trans le_sup_right) (le_trans ?_ le_sup_left)
 rw [C9, <- b.syncL.qyx hs hp hy]
 exact z.zan p inf_le_left
end Span
namespace Plates
variable(z:Plates true){X Y Z:z.C.Obj}
lemma zB7 {f:(WD X Y)} (p:Spell f) (U:X.Sub) (V:Y.Sub) :
  z.height (U⊓f.preimage V).zone+z.height (f.image U⊔V).zone ≤
   z.height U.zone+z.height V.zone:=by
 obtain ⟨u,h,rfl⟩:=p
 rw [Sub.zone_inf,Sub.zone_sup,h.zone_image,h.zone_preimage]
 have e:U.zone⊓X.num.whereIn u V.zone=U.zone.whereIn u V.zone:=by
  apply HX.Zone.ext;intro x
  simp
  exact λhx _=>U.hi hx
 rw [sup_assoc,sup_eq_right.mpr V.lo,e]
 exact z.Q.ht_whereIn_plain ..
lemma uH {f:(WD X Z)} {g:(WD Y Z)} {i:(WD X Y)}
  (p:Spell i) (e:g.comp i=f) {L U:Z.Sub} (h:L<=U)
  {B:X.Sub} (r:f.image B=U) :
  z.height (f.preimage L⊓B).zone - z.height B.zone ≤
    z.height (g.preimage L).zone - z.height (g.preimage U).zone:=by
 have gen:i.image B⊔g.preimage L=g.preimage U:=by
  refine UJ (sup_le ?_ (g.preimage_mono h)) ?_
  · rw [← C9,← J5,e,r]
  · rw [← r,← e,J5,Hom.preimage_image,sup_comm g.ker]
    exact sup_le_sup AY (g.ker_le_preimage _)
 have s:=z.zB7 p B (g.preimage L)
 rw [gen, <- L9,e,inf_comm] at s
 linarith
lemma qps {f:(WD X Z)} {g:(WD X Z)} {i:(WD X X)}
  (p:Spell i) (e:g.comp i=f) (r:f.Surjective) {L U:Z.Sub}
  (w:Z.Sub) (h:w<=L) :
  z.height (g.preimage L).zone - z.height (g.preimage U).zone ≤
   z.height (f.preimage L).zone - z.height (f.preimage U).zone +
   (z.height (g.preimage w).zone - z.height (f.preimage w).zone):=by
 have a:=z.uH p e h (r.image_preimage L)
 rw [inf_eq_left.mpr (f.preimage_mono h)] at a
 have b:=z.uH p e (le_top (a:=U)) (r.image_preimage _)
 rw [Hom.preimage_top,Hom.preimage_top,inf_top_eq] at b
 linarith
variable[z.G.Small Quota](c:Quote)(f:z.Cart)
abbrev N7:=z.emitCols c.s c.x c.y f
lemma qxf :
  (z.N7 c f).comp (Hom.inr ..)=z.ev c.s c.y:=by
 apply HX.Hom.ext;intro x
 simp[N7,emitCols]
lemma yT [Rooted z] (hs:z.Live c.s) (hy:z.Wide c.y) :
  (z.N7 c f).Surjective:=by
 intro _ x
 obtain ⟨y,rfl⟩:=z.ev_surj hs hy.width (W5 (hs.lt.le.trans hy.2)) x
 rw [← z.qxf c f]
 exact⟨_,(Hom.comp_apply ..).symm⟩
end Plates
namespace Span
variable{z:Plates true}[z.G.Small Quota][Rooted z](b:Span z)
lemma qGd {c:Quote} (hs:z.Live c.s) (hy:z.Wide c.y) (f:z.Cart) :
  z.height (b.guard c.s c.y).zone<=z.costCart c f b.L - z.costCart c f b.U:=by
 have s:=z.uH (Spell.ofDesc (Descends.inr ..)) (z.qxf c f)
  (z.zqe b.le _) (b.syncU.qyu hs hy.width (W5 (hs.lt.le.trans hy.2)))
 rw [b.syncU.iJ,sub_zero] at s
 exact s
end Span
end
section
open HX.Obj
section
variable{G:TD}{κ:Sig G}{C:HX G κ}{o:Obs G}{X Y Z X' Y' Z':C.Obj}{r:Trace X X'}{s:Trace Y Y'}{t:Trace Z Z'}{L U:X.Sub}{K V:Y.Sub}{f:(WD X Y)}{f':(WD X' Y')}[C.Rolls]
lemma Mounts.cost {S T:X.Sub} {p:(WD S.obj Y)} {q:(WD T.obj Z)} {g}
  (h:Mounts (Hom.id X) g p q)
  {B} (a:Wrap p B) (b:Wrap q B) :
  Z.dim - g.range.dim=T.dim - S.dim:=by
 have i:S<=T:=λ _ _ k=>h.moves (Hom.mem_image.mpr ⟨_,k,by simp⟩)
 have range:g.range=q.image (T.inc.preimage S):=by
  apply HX.Obj.Sub.ext;intro z
  rw [Hom.mem_range,W6]
  constructor
  · rintro ⟨y,rfl⟩
    obtain ⟨x,rfl⟩:=a.onto y
    obtain ⟨t,e,k⟩:=h.lift x
    exact ⟨_,by simp [e],k⟩
  rintro ⟨t,s,rfl⟩
  obtain ⟨w,e,k⟩:=h.lift (S.inObj _ (Hom.mem_preimage.mp s))
  obtain rfl:w=t:=T.inc_injective (by simp [e])
  exact ⟨_,k.symm⟩
 have ker:q.ker<=T.inc.preimage S:=by
  rw [b.ker]
  intro _ x k
  exact Hom.mem_preimage.mpr (a.swells (T.inc.apply_mem_rollIm k))
 have d:=q.dim_inf_ker_add_image (T.inc.preimage S)
 rw [inf_eq_right.mpr ker,← range,← T.inc_injective.dim_image (T.inc.preimage S),
  Hom.image_preimage,T.inc_range,inf_eq_right.mpr i] at d
 have e:=q.dim_ker_add_range
 rw [b.onto.range,Sub.dim_top] at e
 change _=T.dim at e
 linarith
end
namespace Span
variable{z:Plates true}[Rooted z](b:Span z)
instance flight:FlightPage b.paper :=
 ⟨z.flies_zero,z.flies_add,z.flies_neg,z.flies_mul,z.flies_res,z.flies_ok,
  z.flies_sep,z.flies_coherent,z.flies_twist,z.sub_shape,z.sub_sep,z.sub_ratio⟩
variable{s p}(hs:z.Live s)(hp:z.Has p)
include hs hp
lemma TF :
  (b.paper.Y₂ s p).Free (show b.paper.G.R from (2*z.B:z.G.R)) (b.amount*z.G.res s.mu):=by
 rw [amount,sub_mul]
 exact(b.fy₂ hs hp).free (z.free_Y₂_mass hs hp) (b.syncL.free_knot₂ hs hp) (b.syncU.free_knot₂ hs hp)
lemma wraps (q m):Wrap (b.paper.pour s p q m) z.B :=
 (b.ziq hs hp q m).wrap (b.fy₂ hs hp)
  (by
   rw [oT b.syncL hs hp,oT b.syncU hs hp]
   exact b.fy hs hp m)
  (z.zOx hs hp (qeV ..) m)
  (z.free_Y₂_mass hs hp) (b.syncU.free_knot₂ hs hp)
lemma IU (m) :
  b.paper.cost s p m =
   (b.paper.tray s p 0 m).dim -
    (show b.paper.G.R from ((3*z.B/2)*(b.amount*z.G.res s.mu):z.G.R)):=by
 change b.flood _ _ _=(b.mI _ _ _ _).dim - _
 have d:(b.hot₂ s p).dim=_:=(b.TF hs hp).dim
 rw [flood,da5 (And.intro hs hp),d]
 congr 1
 change (3/4:z.G.R)*((2*z.B)*(b.amount*z.G.res s.mu)) =
  (3*z.B/2)*(b.amount*z.G.res s.mu)
 ring
variable{q m n}(hq:b.paper.Seat q)(hm:b.paper.Valid m)(hn:b.paper.Valid n)
include hm
lemma Bo :
  (b.paper.Y s p m).Free z.B (b.amount*z.G.res s.mu):=by
 rw [amount,sub_mul]
 exact (b.fy hs hp m).free (z.free_Y_mass hs hp (b.valid hm))
  (b.syncL.qDg hs hp m) (b.syncU.qDg hs hp m)
include hn
lemma zwC (j:z.Sub s p m n) :
  Sends (b.ry s p m) (b.ry s p n) (z.changeY s p m n) (b.paper.changeY s p m n) :=
 b.U4 hs hp hm hn j
include hq
lemma zB9 (j:z.Sub s p m n) :
  Mounts (Hom.id _) (b.paper.changeY s p m n)
   (b.paper.pour s p q m) (b.paper.pour s p q n) :=
 (b.port hs hp hq hm).mount (b.port hs hp hq hn)
  (Sends.id (b.fy₂ hs hp).toPartial) (b.zwC hs hp hm hn j)
  (z.pour_sub hs hp (b.seat hq) (b.valid hm) (b.valid hn) j)
lemma fee (j:z.Sub s p m n) :
  (b.paper.Y s p n).dim - (b.paper.changeY s p m n).range.dim =
   (b.paper.tray s p q n).dim - (b.paper.tray s p q m).dim :=
 (b.zB9 hs hp hq hm hn j).cost (b.wraps hs hp ..) (b.wraps hs hp ..)
omit hq
lemma invoice (j:z.Sub s p m n) :
  (b.paper.Y s p n).dim - (b.paper.changeY s p m n).range.dim =
   b.paper.cost s p n - b.paper.cost s p m:=by
 rw [b.fee hs hp b.paper.zOQ hm hn j,b.IU hs hp,b.IU hs hp]
 ring
lemma qmY (j:z.Sub s p m n) :
  (b.paper.changeY s p m n).range=(b.ry s p n).down (z.changeY s p m n).range:=by
 have h:=b.zwC hs hp hm hn j
 have r:=b.fy hs hp m
 have v:=b.fy hs hp n
 exact h.range_down r v <| Hom.saturation
  (z.free_Y_mass hs hp (b.valid hm)) (z.free_Y_mass hs hp (b.valid hn))
  (b.syncU.qDg hs hp _) (b.syncU.qDg hs hp _)
  (half_lt_self z.B_pos) (z.Lw hs hp (b.valid hm) (b.valid hn) j) (h.high r v)
include hq
lemma zJV :
  (b.paper.tray s p q n).dim - (b.paper.tray s p q m).dim =
   b.paper.cost s p n - b.paper.cost s p m:=by
 have e {a d} (ha:b.paper.Valid a) (hd:b.paper.Valid d) (j:z.Sub s p a d) :
   (b.paper.tray s p q d).dim - (b.paper.tray s p q a).dim =
    b.paper.cost s p d - b.paper.cost s p a :=
  (b.fee hs hp hq ha hd j).symm.trans (b.invoice hs hp ha hd j)
 have hr:=hm.twist (b.paper.mod_gapBill hs hp hm hn)
 linarith[e hr hn (z.sub_gapBill ..),e hr hm (z.sub_twist ..)]
end Span
end
open ScaleSeq
namespace Params
variable(z:Params)
lemma Uh (e):z.d.Mod (z.load (-e))↔z.d.Mod (z.load e):=by
 rw [show z.load (-e) = -(z.load e) by unfold load;(refine (askAt (ad (ad start e) z.n) _).use ?_;rintro ⟨⟨_,e⟩,cap1⟩);simp [neg_div]]
 exact⟨λh=>by simpa only[neg_neg] using h.neg,λh=>h.neg⟩
lemma qYR (p e):z.fare p (-e) = -(z.fare p e):=by
 unfold fare;(refine(askAt (ad (ad (ad start e) p) z.n) _).use ?_;rintro⟨⟨⟨_,e⟩,p⟩,cap2⟩);simp[neg_div]
lemma ztd (p) {q} (hq:z.Seat q):z.Valid (z.unwind p q .canon):=by
 rw [unwind];split
 · exact z.valid_canon.twist ((z.Uh _).mpr hq)
 ·exact z.valid_canon
end Params
open HX.Obj
namespace Span
variable{z:Plates true}[Rooted z](b:Span z)
section
variable{s p}(hs:z.Live s)(hp:z.Has p)
include hs hp
lemma positive {m e} (hm:b.paper.Valid m) (he:b.paper.Seat e) :
  b.paper.cost s p m - b.paper.cost s p (m.twist e) =
   b.amount*z.G.res (z.fare p e*s.nu):=by
 have j:=z.sub_twist s p m e
 rw [← b.invoice hs hp (hm.twist he) hm j,b.qmY hs hp (hm.twist he) hm j,
  <- z.range_powY hs hp (b.valid hm) (b.valid (hm.twist he))]
 exact ((b.fy hs hp m).cost _).trans (by
  rw [b.syncU.bW hs hp (b.valid hm) (b.seat he),
   b.syncL.bW hs hp (b.valid hm) (b.seat he), <- sub_mul];rfl)
lemma negative {m e} (hm:b.paper.Valid m) (he:b.paper.Seat e) :
  b.paper.cost s p (m.twist (-(e:(ND ℤ)))) =
   b.paper.cost s p m+(show b.paper.G.R from b.amount*z.G.res (z.fare p e*s.nu)):=by
 have i:=b.positive hs hp (hm.twist ((b.paper.Uh _).mpr he)) he
 rw [← Mode.twist_add,neg_add_cancel,Mode.twist_zero] at i
 exact sub_eq_iff_eq_add'.mp i
lemma zKN {m e} (hm:b.paper.Valid m) (he:b.paper.d.Mod (b.paper.load e)) :
    b.paper.cost s p (m.twist e) =
      b.paper.cost s p m - (show b.paper.G.R from b.amount*z.G.res (z.fare p e*s.nu)):=by
  rcases le_total 0 e with l | l
  · obtain ⟨a,rfl⟩:=B35.natOfInt l
    exact (eq_sub_iff_add_eq.mpr (by rw [GV];exact (sub_eq_iff_eq_add.mp (b.positive hs hp hm (show b.paper.Seat a from he))).symm))
  · obtain ⟨a,ha⟩:=B35.natOfInt (neg_nonneg.mpr l)
    have ee:e = -(a:ND ℤ):=by rw [← ha,neg_neg]
    subst e
    have t:b.paper.Seat a:=(b.paper.Uh _).mp he
    rw [b.negative hs hp hm t,z.qYR,neg_mul,Scale.res_neg]
    ·rw[mul_neg];dsimp only;exact(sub_neg_eq_add (b.paper.cost s p m) (b.amount*z.G.res (z.fare p a*s.nu):b.paper.G.R)).symm
variable{q}(hq:b.paper.Seat q)
include hq
lemma loose :
  b.paper.tray s p q (z.unwind p q .canon)=(b.paper.Y₂ s p).rollIm (show b.paper.G.R from (z.B/2:z.G.R)):=by
 refine (b.port hs hp hq (show b.paper.Valid (z.unwind p q .canon) from
  b.paper.ztd p hq)).tray.symm.trans ?_
 rw [z.tray_unwind hs hp (b.seat hq)]
 exact (b.fy₂ hs hp).roll_down
  ((b.syncU.free_knot₂ hs hp).inf_rollIm (z.free_Y₂_mass hs hp) _)
lemma qTE :
  (b.paper.tray s p q (z.unwind p q .canon)).dim =
   (show b.paper.G.R from (3*z.B/2*(b.amount*z.G.res s.mu):z.G.R)):=by
 rw [b.loose hs hp hq]
 have bp:=z.B_pos
 exact ((b.TF hs hp).dim_rollIm _).trans (by
  erw [max_eq_left (show 0<=z.B/2 by linarith),max_eq_left (show 0<=2*z.B-z.B/2 by linarith)]
  change (2*z.B-z.B/2)*(b.amount*z.G.res s.mu)=(3*z.B/2)*(b.amount*z.G.res s.mu)
  ring)
omit hq in
lemma cost_zero:b.paper.cost s p .canon=0:=by
 have i:=b.qTE hs hp b.paper.zOQ
 rw [z.zLi] at i
 rw[b.IU hs hp,i,sub_self]
open Classical in
lemma qhF {m} (hm:b.paper.Valid m) :
   (b.paper.tray s p q m).dim =
    (show b.paper.G.R from (3*z.B/2*(b.amount*z.G.res s.mu):z.G.R))+b.paper.cost s p m -
     (if p=z.q then (show b.paper.G.R from b.amount*z.G.res (z.fare z.q q*s.nu)) else 0):=by
 have d:=b.zJV hs hp hq
   (show b.paper.Valid (z.unwind p q .canon) from b.paper.ztd p hq) hm
 rw [b.qTE hs hp hq,Params.unwind] at d
 by_cases e:p=z.q
 · subst p
   rw [da5 rfl,b.negative hs hp b.paper.valid_canon hq,b.cost_zero hs hp] at d
   rw [da5 rfl]
   dsimp only at d ⊢
   let G:=b.paper.G
   exact (show ∀ a b c e:G.R,a - b=c - (0+e)->a=b+c-e from by intro a b c e h;linear_combination h) _ _ _ _ d
 · rw [BJ e,b.cost_zero hs hp] at d
   rw [BJ e]
   dsimp only at d ⊢
   let G:=b.paper.G
   exact(show ∀ a b c e:G.R,a - b=c - 0->a=b+c-0 from by intro a b c e h;linear_combination h) _ _ _ 0 d
end
end OAI.NumberTheory.RankCircuits.Square.Span
end
end
noncomputable section
open OAI.NumberTheory.RankCircuits renaming NSA.Rep-> XB,NSA.Pin21.extend-> GB,HX.Hom-> WD,NSA.fixed-> ND,NSA.Pin21.prev-> KF,NSA.Pin21.here-> UF
namespace OAI.NumberTheory
namespace EllipticRank.Casting.Performance
open RankCircuits.NSA.Pin21 RankCircuits NSA Growth Gate Gems Arrow HX Obj
variable(z:Performance)[z.Airy](m:FQ.Mill z.input)
abbrev Tune:=z.input.qba z.padWire
section
variable{Γ:Type*}{D:Context Γ}{P:Γ->Production}
private lemma OD (hp:Val D z.p (a:=λ _=>Production) P) :
  Val D z.Table (a:=λ _=>Type) (λt=>(P t).stock.Table):=by
 have he:Val D z.env (a:=λ _=>Housing.Env) (λt=>(P t).dial.toEnv):=by
  apply K1
  · exact Y1 W1 hp
  all_goals rfl
 have hs:Val D z.stock (a:=λt=>Housing.Stock (P t).dial.d) (λt=>(P t).stock):=by
  apply K1
  · exact Y1 W1 hp
  all_goals rfl
 exact Q2 (A:=λ(t:(u:(_:PUnit.{1})×Housing.Env)×Housing.Stock u.2.d)=>t.2.Table)
  (Y1 (Y1 W1 he) hs)
private lemma RR (hp:Val D z.p (a:=λ _=>Production) P) :
  Val D z.Mark (a:=λ _=>Type) (λt=>Script.Mark (P t).script):=by
 exact Q2 (A:=λ(t:(_:PUnit.{1})×Production)=>Script.Mark t.2.script) (Y1 W1 hp)
private lemma Kt (hp:Val D z.p (a:=λ _=>Production) P) :
  Val D z.Tune (a:=λ _=>Type) (λt=>Lyric ((P t).Stereo (P t).shard)):=by
 have hf:Val D z.input.f (a:=λ _=>FQ.Frame) (λt=>(P t).frame):=by
  apply K1
  · exact Y1 W1 hp
  all_goals rfl
 have ha:Val D z.padWire.val (a:=λt=>Shape (P t).frame.g) (λt=>(P t).Stereo (P t).shard):=by
  apply K1
  · exact Y1 W1 hp
  all_goals rfl
 exact Q2 (A:=λ(t:(u:(_:PUnit.{1})×FQ.Frame)×Shape u.2.g)=>Lyric t.2)
  (Y1 (Y1 W1 hf) ha)
end
private abbrev qcH:=(ρ:(ρ:(ρ:(ρ:(ρ:(ρ:(_:(_:(ρ:(_:Unit)×Production)×Lyric (ρ.2.Stereo ρ.2.shard))×Oracle.World)×ℝ)×Script.Mark ρ.1.1.1.2.script)×Script.Mark ρ.1.1.1.1.2.script)×ρ.1.1.1.1.1.2.stock.Table)×ρ.1.1.1.1.1.1.2.stock.Table)×ρ.1.1.1.1.1.1.1.2.stock.Table)×ρ.1.1.1.1.1.1.1.1.2.stock.Table
private def Pn:qcH->Prop:=(λρ=>Lyric.Echo (g:=(Production.frame ρ.1.1.1.1.1.1.1.1.1.2).g) ρ.1.1.1.1.1.1.1.1.2 (Production.db ρ.1.1.1.1.1.1.1.1.1.2 ρ.1.1.1.1.1.1.1.2) ρ.1.1.1.1.1.1.2 ρ.1.1.1.1.1.2 ρ.1.1.1.1.2 (Script.Mark.gate ρ.1.1.1.2) (Script.Mark.gate ρ.1.1.2) (Script.Mark.gate ρ.1.2) (Script.Mark.gate ρ.2))
def Echo (w:Oracle.Worlds) (l:z.Tune) (x y:z.Mark)
  (a b c d:z.Table) (e:(ND ℝ)):Prop:=by
 let d1:=GB start z.p C2
 let d2:=GB d1 l (z.Kt UF)
 let d3:=GB d2 w C2
 let d4:=GB d3 e C2
 let d5:=GB d4 x (z.RR (KF (KF (KF UF))))
 let d6:=GB d5 y (z.RR (KF (KF (KF (KF UF)))))
 let d7:=GB d6 a (z.OD (KF (KF (KF (KF (KF UF))))))
 let d8:=GB d7 b (z.OD (KF (KF (KF (KF (KF (KF UF)))))))
 let d9:=GB d8 c (z.OD (KF (KF (KF (KF (KF (KF (KF UF))))))))
 let d10:=GB d9 d (z.OD (KF (KF (KF (KF (KF (KF (KF (KF UF)))))))))
 exact pred d10 Pn
abbrev tune(L:Chime (z.hall m)):z.Tune:=z.input.tune (C:=m.C) (V:=z.hall m) L
abbrev choir:=z.input.choir z.padWire
abbrev chord(l:z.Tune):=z.input.chord l
lemma tune_chord (L:Chime (z.hall m)) :
 L.matrix=z.chord (z.tune m L):=z.input.tune_chord (C:=m.C) (V:=z.hall m) L
end EllipticRank.Casting.Performance
open RankCircuits.NSA.Pin21 RankCircuits.Growth
namespace EllipticRank.Casting.Performance
open RankCircuits NSA Growth Gate Gems Arrow HX Obj
variable(z:Performance)[z.Airy](m:FQ.Mill z.input){x y:z.Mark}{a b c d:z.Table}
private def chorus (x y:z.Mark) (a b c d:z.Table):z.input.Ore z.choir :=
 let j u v:=z.input.prodOre (z.note u) (z.note v)
 z.input.prodOre (j x y)
  (z.input.prodOre (j (z.gate a) (z.gate b)) (j (z.gate c) (z.gate d)))
private lemma qAJ:z.input.Fine (z.chorus x y a b c d):=by
 unfold chorus;dsimp only
 with_reducible_and_instances repeat' first | apply z.input.fine_prodOre | apply qAL
private lemma qR6 (ha:z.Valid a) (hb:z.Valid b)
   (hc:z.Valid c) (hd:z.Valid d) :
   (Chime.lines (z.line m x) (z.line m y) (z.play m a) (z.play m b)
     (z.play m c) (z.play m d)).zone =
     m.ingot (z.chorus x y a b c d):=by
 unfold Chime.lines chorus
 rw [z.oG m ha,z.oG m hb,z.oG m hc,z.oG m hd]
 dsimp only
 rw [m.prod_ingot,m.prod_ingot,m.prod_ingot,m.prod_ingot,m.prod_ingot]
 · rfl
 all_goals with_reducible_and_instances repeat' first | apply z.input.fine_prodOre | apply qAL
def pulse(w:Oracle.Worlds) (x:z.Mark):(ND ℝ):=(by refine(imB1 (adB1 (adB1 (adB1 start z.1) w) x) _).pick ?_;exact(λρ=>Db.rate (Production.db ρ.1.1.2 ρ.1.2) ρ.2))
omit [z.Airy] in
lemma zkh (w x):(AlmostLE z.G.v (z.pulse w x) (z.rate x)):=by
 have:z.pulse w x<=z.rate x+z.input.M⁻¹:=by
  (refine (askSt (adB1 (adB1 (adB1 start z.p) w) x) _).use ?_;rintro ⟨⟨⟨_,P⟩,w⟩,x⟩);exact P.zaz ..
 exact(C5 (Press.maxPress z.input).invTiny).le.balance (by linarith only[this])
section
open NSA.ShelfModel NSA.Tiny NSA.Transfer
variable{j:NSA.ShelfModel.Stage}{P:Sample->Production}{L:∀ i,Lyric ((P i).Stereo (P i).shard)}{X Y:∀ i,Script.Mark (P i).script}{A B C D:∀ i,(P i).stock.Table}{E:Sample->ℝ}{W:Sample->Oracle.World}
private lemma mQ {F:Sample->FQ.Frame}
  {A B:∀ i,Shape (F i).g} {u v:z.input.Reg}
  (hf:Rep j z.input.f F) (hu:Rep j u.val A) (hv:Rep j v.val B) :
  Rep j (z.input.pair u v).val (λi=>(A i).prod (B i)):=by
 refine zr (Γ:=(ρ:(ρ:(_:Unit)×FQ.Frame)×Shape ρ.2.g)×Shape ρ.1.2.g)
  (s:=λi=>⟨⟨⟨(),F i⟩,A i⟩,B i⟩) ?_
 exact zm (zm (zm zk hf) hu) hv
private lemma nQ {F:Sample->FQ.Frame}
  {A B:∀ i,Shape (F i).g} {u v:z.input.Reg}
  {U:∀ i,Bundle (F i).C (A i)} {V:∀ i,Bundle (F i).C (B i)}
  {x:z.input.Ore u} {y:z.input.Ore v}
  (hf:Rep j z.input.f F) (hu:Rep j u.val A) (hv:Rep j v.val B)
  (hx:Rep j x U) (hy:Rep j y V):Rep j (z.input.prodOre x y) (λi=>(U i).prod (V i)):=by
 refine zr (Γ:=(ρ:(ρ:(ρ:(ρ:(_:Unit)×FQ.Frame)×Shape ρ.2.g)×Shape ρ.1.2.g) ×
   Bundle ρ.1.1.2.C ρ.1.2)×Bundle ρ.1.1.1.2.C ρ.1.2)
  (s:=λi=>⟨⟨⟨⟨⟨(),F i⟩,A i⟩,B i⟩,U i⟩,V i⟩) ?_
 exact zm (zm (zm (zm (zm zk hf) hu) hv) hx) hy
set_option maxHeartbeats 489000 in
private lemma zul {l:z.Tune}
  (hp:Rep j z.p P) (hl:Rep j l L)
  (hx:Rep j x X) (hy:Rep j y Y)
  (ha:Rep j a A) (hb:Rep j b B) (hc:Rep j c C) (hd:Rep j d D) :
  Rep j (z.input.feeMap (z.chorus x y a b c d) (z.chord l))
   (λi=>(P i).frame.feeMap
    ((P i).script.chorus (P i).shard (X i) (Y i) (.gate (A i)) (.gate (B i)) (.gate (C i)) (.gate (D i)))
    (L i).chord):=by
 let F:=λi=>(P i).frame
 let S0:=λi=>(P i).Stereo (P i).shard
 let V0:=z.padWire
 have hf:Rep j z.input.f F:=zr (zm zk hp)
 have h0:Rep j V0.val S0:=zr (zm zk hp)
 let V1:=z.input.pair V0 V0
 let S1:=λi=>(S0 i).prod (S0 i)
 have h1:XB j V1.val S1:=z.mQ (u:=V0) (v:=V0) hf h0 h0
 let V2:=z.input.pair V1 V1
 let S2:=λi=>(S1 i).prod (S1 i)
 have h2:XB j V2.val S2:=z.mQ (u:=V1) (v:=V1) hf h1 h1
 let V3:=z.input.pair V2 V2
 let S3:=λi=>(S2 i).prod (S2 i)
 have h3:XB j V3.val S3:=z.mQ (u:=V2) (v:=V2) hf h2 h2
 let V4:=z.input.pair V2 V3
 let S4:=λi=>(S2 i).prod (S3 i)
 have h4:XB j V4.val S4:=z.mQ (u:=V2) (v:=V3) hf h2 h3
 let V5:=z.input.pair V2 V1
 let S5:=λi=>(S2 i).prod (S1 i)
 have h5:XB j V5.val S5:=z.mQ (u:=V2) (v:=V1) hf h2 h1
 have ht:XB j (z.chord l) (λi=>(L i).chord):=by
  refine zr (Γ:=((ρ:(ρ:(_:Unit)×FQ.Frame)×Shape ρ.2.g)×Lyric ρ.2))
   (s:=λi=>⟨⟨⟨(),F i⟩,S0 i⟩,L i⟩) ?_
  exact zm (zm (zm zk hf) h0) hl
 let note:=λi x=>(P i).script.note (P i).shard x
 have nn:∀ {u:z.Mark} {U:∀ i,Script.Mark (P i).script},Rep j u U →
   Rep j (z.note u) (λi=>note i (U i)) :=
  λh=>zr (zm (zm zk hp) h)
 have gg:∀ {u:z.Table} {U:∀ i,(P i).stock.Table},Rep j u U →
   Rep j (z.gate u) (λi=>(Script.Mark.gate (U i):Script.Mark (P i).script)) :=
  λh=>zr (zm (zm zk hp) h)
 let jn u v:=z.input.prodOre (z.note u) (z.note v)
 let p:=jn x y
 let q:=jn (z.gate a) (z.gate b)
 let t:=jn (z.gate c) (z.gate d)
 let pq:=λi=>(note i (X i)).prod (note i (Y i))
 let ab:=λi=>(note i (.gate (A i))).prod (note i (.gate (B i)))
 let cd:=λi=>(note i (.gate (C i))).prod (note i (.gate (D i)))
 let tt:=λi=>(ab i).prod (cd i)
 have hxy:Rep j p pq:=z.nQ (u:=V1) (v:=V1) hf h1 h1 (nn hx) (nn hy)
 have hab:Rep j q ab:=z.nQ (u:=V1) (v:=V1) hf h1 h1 (nn (gg ha)) (nn (gg hb))
 have hcd:Rep j t cd:=z.nQ (u:=V1) (v:=V1) hf h1 h1 (nn (gg hc)) (nn (gg hd))
 have hu:Rep j (z.input.prodOre q t) tt:=z.nQ (u:=V2) (v:=V2) hf h2 h2 hab hcd
 have hv:Rep j (z.chorus x y a b c d) (λi=>(pq i).prod (tt i)) :=
  z.nQ (u:=V2) (v:=V3) hf h2 h3 hxy hu
 refine zr (Γ:=((ρ:(ρ:(ρ:(ρ:(_:Unit)×FQ.Frame)×Shape ρ.2.g)×Shape ρ.1.2.g) ×
   Bundle ρ.1.1.2.C ρ.1.2)×ρ.1.1.2.Hom ρ.1.2))
  (s:=λi=>⟨⟨⟨⟨⟨(),F i⟩,S4 i⟩,S5 i⟩,(pq i).prod (tt i)⟩,(L i).chord⟩) ?_
 exact zm (zm (zm (zm (zm zk hf) h4) h5) hv) ht
private lemma zuk {l:z.Tune} {w:Oracle.Worlds} {e:ND ℝ}
  (hp:Rep j z.p P) (hl:Rep j l L) (hw:Rep j w W) (he:Rep j e E)
  (hx:Rep j x X) (hy:Rep j y Y)
  (ha:Rep j a A) (hb:Rep j b B) (hc:Rep j c C) (hd:Rep j d D)
  (hh:Tr j (z.Echo w l x y a b c d e) (λi =>
   Lyric.Echo (g:=(P i).frame.g) (L i) ((P i).db (W i)) (E i) (X i) (Y i)
   (.gate (A i)) (.gate (B i)) (.gate (C i)) (.gate (D i))))
  (h:z.Echo w l x y a b c d e) :
  z.input.feeMap (z.chorus x y a b c d) (z.chord l) w ≤
   4*z.volume+z.pulse w y+e:=by
 have hm:=z.zul hp hl hx hy ha hb hc hd
 have hfee:=P8 (rep_std _ Oracle.World) (rep_std _ ℝ) hm hw
 have hv:Rep j z.volume (λi=>((P i).Stereo (P i).shard).vol):=zr (zm zk hp)
 have ht:Rep j (z.pulse w y) (λi=>((P i).db (W i)).rate (Y i)):=zr (zm (zm (zm zk hp) hw) hy)
 apply (ple hfee (pa (pa (pm (zs (4:ℝ)) hv) ht) he)).mpr
 exact (hh.mp h).mono λi hi =>
  le_of_eq_of_le ((P i).zau (W i) (X i) (Y i)
   (.gate (A i)) (.gate (B i)) (.gate (C i)) (.gate (D i)) (L i)) hi
end
set_option maxHeartbeats 510000 in
private lemma qz8 {l:z.Tune} {w e}
  (h:z.Echo w l x y a b c d e) :
  z.input.feeMap (z.chorus x y a b c d) (z.chord l) w ≤
   4*z.volume+z.pulse w y+e:=by
 let d1:=GB start z.p C2
 let d2:=GB d1 l (z.Kt UF)
 let d3:=GB d2 w C2
 let d4:=GB d3 e C2
 let d5:=GB d4 x (z.RR (KF (KF (KF UF))))
 let d6:=GB d5 y (z.RR (KF (KF (KF (KF UF)))))
 let d7:=GB d6 a (z.OD (KF (KF (KF (KF (KF UF))))))
 let d8:=GB d7 b (z.OD (KF (KF (KF (KF (KF (KF UF)))))))
 let d9:=GB d8 c (z.OD (KF (KF (KF (KF (KF (KF (KF UF))))))))
 let d10:=GB d9 d (z.OD (KF (KF (KF (KF (KF (KF (KF (KF UF)))))))))
 obtain ⟨j,t,r⟩:=d10.ok
 have hr:NSA.Transfer.Tr j (z.Echo w l x y a b c d e) (λi=>Pn (t i)) :=
  NSA.Tiny.zq (F:=Pn) (e:=d10.e) (s:=t) (d10.sound r)
 exact z.zuk (j:=j) (P:=λi=>(t i).1.1.1.1.1.1.1.1.1.2) (L:=λi=>(t i).1.1.1.1.1.1.1.1.2) (W:=λi=>(t i).1.1.1.1.1.1.1.2) (E:=λi=>(t i).1.1.1.1.1.1.2) (X:=λi=>(t i).1.1.1.1.1.2) (Y:=λi=>(t i).1.1.1.1.2) (A:=λi=>(t i).1.1.1.2) (B:=λi=>(t i).1.1.2) (C:=λi=>(t i).1.2) (D:=λi=>(t i).2)
  r.1.1.1.1.1.1.1.1.1.2 r.1.1.1.1.1.1.1.1.2 r.1.1.1.1.1.1.1.2 r.1.1.1.1.1.1.2 r.1.1.1.1.1.2 r.1.1.1.1.2 r.1.1.1.2 r.1.1.2 r.1.2 r.2 hr h
lemma ensemble {L:Chime (z.hall m)} (ha:z.Valid a) (hb:z.Valid b)
  (hc:z.Valid c) (hd:z.Valid d)
  (h:∀ w,z.input.Good w →
   ∃ e,(AlmostLE z.G.v (z.pulse w y+e) (z.rate y))/\z.Echo w (z.tune m L) x y a b c d e) :
  L.Echo (z.line m x) (z.line m y) (z.play m a) (z.play m b) (z.play m c) (z.play m d):=by
 unfold Chime.Echo
 rw [z.qR6 m ha hb hc hd,tune_chord,gN]
 apply m.dim_image_le (z.qAJ)
 intro w hw
 obtain ⟨e,hp,he⟩:=h w hw
 have four:z.G.Mod 4:=(4:z.G.R).mod
 have vol:=(A1 z.quS.2.2.2).mul_left four
 refine dd3 ?_ ((vol.add (z.Ec m y)).le)
 apply hp.balance
 have hk:=z.qz8 he
 rw [ddv] at hk
 exact (sub_le_sub hk (le_refl (4*z.volume+z.rate y))).trans_eq
  (add_sub_add_left_eq_sub _ _ _)
lemma Yk {L:Chime (z.hall m)} (ha:z.Valid a) (hb:z.Valid b)
  (hc:z.Valid c) (hd:z.Valid d)
  (h:∀ w,z.input.Good w →
   z.Echo w (z.tune m L) (z.gate a) (z.gate a) a b c d z.s) :
  L.Echo (z.play m a).graph (z.play m a).graph
   (z.play m a) (z.play m b) (z.play m c) (z.play m d):=by
 rw [z.oG m ha]
 apply z.ensemble m ha hb hc hd
 exact λw hw=>⟨z.s,by (apply AlmostLE.absorb (zkh z w (z.gate a)) (AlmostEq.le (C5 ((zs2 z).2)));linarith only[]),h w hw⟩
end OAI.NumberTheory.EllipticRank.Casting.Performance
end
noncomputable section
open OAI.NumberTheory.RankCircuits renaming NSA.Rep-> XB,NSA.Pin21.extend-> GB,HX.Hom-> WD,NSA.fixed-> ND,NSA.Pin21.prev-> KF,NSA.Pin21.here-> UF
namespace OAI.NumberTheory
section
open RankCircuits.NSA.Pin21 RankCircuits.Growth
namespace EllipticRank.Casting.Performance
open RankCircuits NSA Growth Gate Gems Arrow HX Obj
variable(z:Performance)[z.Airy](m:FQ.Mill z.input)
section
open NSA.ShelfModel NSA.Tiny
variable{j:NSA.ShelfModel.Stage}{P:Sample->Production}
set_option maxHeartbeats 300000 in
private lemma jX {L:Chime (z.hall m)}
  {F:Sample->FQ.Frame} {S:∀ i,Shape (F i).g} {ell:∀ i,Lyric (S i)}
  (hf:Rep j z.input.f F) (h0:Rep j z.padWire.val S)
  (hua:Rep j L.ua (λi=>(ell i).ua))
  (hub:Rep j L.ub (λi=>(ell i).ub))
  (huc:Rep j L.uc (λi=>(ell i).uc))
  (hac:Rep j L.ac (λi=>(ell i).ac))
  (hx:Rep j L.x (λi=>(ell i).x))
  (ha:Rep j L.a (λi=>(ell i).a))
  (hb:Rep j L.b (λi=>(ell i).b))
  (hc:Rep j L.c (λi=>(ell i).c))
  (hd:Rep j L.d (λi=>(ell i).d))
  : Rep j (z.tune m L) ell:=by
 let L0:∀ i,Lyric (S i):=λi=>⟨(ell i).ua,(ell i).ub,(ell i).uc,(ell i).ac,(ell i).x,(ell i).a,(ell i).b,(ell i).c,(ell i).d⟩
 have h:Rep j (z.tune m L) L0:=zr (zm (zm (zm (zm (zm (zm (zm (zm (zm (zm (zm zk hf) h0) hua) hub) huc) hac) hx) ha) hb) hc) hd)
 exact h
private def Sc:z.Tune:=by
 refine (imB1 (adB1 start z.p) _).pick ?_
 exact λρ=>Lyric.mask (ρ.2.Stereo ρ.2.shard)
set_option maxHeartbeats 300000 in
private lemma zKi :
  z.tune m (Chime.mask (z.hall m))=z.Sc:=by
 obtain ⟨j,T,h⟩:=(adB1 start z.p).ok
 let P:=λi=>(T i).2
 have hp:Rep j z.p P:=h.2
 let F:=λi=>(P i).frame
 let S:∀ i,Shape (F i).g:=λi=>(P i).Stereo (P i).shard
 have hf:Rep j z.input.f F:=zr (zm zk hp)
 have hs:Rep j z.padWire.val S:=zr (zm zk hp)
 let S1:=λi=>(S i).prod (S i)
 have h1:Rep j (z.input.pair z.padWire z.padWire).val S1:=by
  refine zr (Γ:=(ρ:(ρ:(_:Unit)×FQ.Frame)×Shape ρ.2.g)×Shape ρ.1.2.g)
   (s:=λi=>⟨⟨⟨(),F i⟩,S i⟩,S i⟩) ?_
  exact zm (zm (zm zk hf) hs) hs
 let ly:=λi=>Lyric.mask (S i)
 have he:Rep j (z.Sc) ly:=zr (zm zk hp)
 have hfst:XB j (@Knobs.fst z.input.knobs z.padWire z.padWire) (λi=>Lyric.fst (S:=S i)):=zr (zm (zm (zm zk hf) hs) hs)
 have hsnd:XB j (@Knobs.snd z.input.knobs z.padWire z.padWire) (λi=>Lyric.snd (S:=S i)):=zr (zm (zm (zm zk hf) hs) hs)
 have hinl:XB j (@Knobs.inl z.input.knobs z.padWire z.padWire) (λi=>Lyric.inl (S:=S i)):=zr (zm (zm (zm zk hf) hs) hs)
 have hinr:XB j (@Knobs.inr z.input.knobs z.padWire z.padWire) (λi=>Lyric.inr (S:=S i)):=zr (zm (zm (zm zk hf) hs) hs)
 let v01:=(0:z.input.Map z.padWire (z.input.pair z.padWire z.padWire))
 let m01:=λi=>(0:(S i).Hom (S1 i))
 have h01:XB j v01 m01:=zr (zm (zm (zm zk hf) hs) h1)
 let v00:=(0:z.input.Map z.padWire z.padWire)
 let m00:=λi=>(0:(S i).Hom (S i))
 have h00:XB j v00 m00:=zr (zm (zm (zm zk hf) hs) hs)
 let v11:=(0:z.input.Map (z.input.pair z.padWire z.padWire) (z.input.pair z.padWire z.padWire))
 let m11:=λi=>(0:(S1 i).Hom (S1 i))
 have h11:XB j v11 m11:=zr (zm (zm (zm zk hf) h1) h1)
 let v10:=(0:z.input.Map (z.input.pair z.padWire z.padWire) z.padWire)
 let m10:=λi=>(0:(S1 i).Hom (S i))
 have h10:XB j v10 m10:=zr (zm (zm (zm zk hf) h1) hs)
 exact Rep.unique (z.jX m (L:=Chime.mask (z.hall m)) (ell:=ly) hf hs
  hfst hsnd h10 h00 h11 hinl hinr h01 h01) he
def Rc:z.Tune:=by
 refine (imB1 (adB1 start z.p) _).pick ?_
 exact λρ=>Lyric.add (ρ.2.Stereo ρ.2.shard)
set_option maxHeartbeats 300000 in
lemma zKh :
  z.tune m (Chime.add (z.hall m))=z.Rc:=by
 obtain ⟨j,T,h⟩:=(adB1 start z.p).ok
 let P:=λi=>(T i).2
 have hp:Rep j z.p P:=h.2
 let F:=λi=>(P i).frame
 let S:∀ i,Shape (F i).g:=λi=>(P i).Stereo (P i).shard
 have hf:Rep j z.input.f F:=zr (zm zk hp)
 have hs:Rep j z.padWire.val S:=zr (zm zk hp)
 let S1:=λi=>(S i).prod (S i)
 have h1:Rep j (z.input.pair z.padWire z.padWire).val S1:=by
  refine zr (Γ:=(ρ:(ρ:(_:Unit)×FQ.Frame)×Shape ρ.2.g)×Shape ρ.1.2.g)
   (s:=λi=>⟨⟨⟨(),F i⟩,S i⟩,S i⟩) ?_
  exact zm (zm (zm zk hf) hs) hs
 let ly:=λi=>Lyric.add (S i)
 have he:Rep j (z.Rc) ly:=zr (zm zk hp)
 have hfst:XB j (@Knobs.fst z.input.knobs z.padWire z.padWire) (λi=>Lyric.fst (S:=S i)):=zr (zm (zm (zm zk hf) hs) hs)
 have hinr:XB j (@Knobs.inr z.input.knobs z.padWire z.padWire) (λi=>Lyric.inr (S:=S i)):=zr (zm (zm (zm zk hf) hs) hs)
 let v01:=(0:z.input.Map z.padWire (z.input.pair z.padWire z.padWire))
 let m01:=λi=>(0:(S i).Hom (S1 i))
 have h01:XB j v01 m01:=zr (zm (zm (zm zk hf) hs) h1)
 let v00:=(0:z.input.Map z.padWire z.padWire)
 let m00:=λi=>(0:(S i).Hom (S i))
 have h00:XB j v00 m00:=zr (zm (zm (zm zk hf) hs) hs)
 let v11:=(0:z.input.Map (z.input.pair z.padWire z.padWire) (z.input.pair z.padWire z.padWire))
 let m11:=λi=>(0:(S1 i).Hom (S1 i))
 have h11:XB j v11 m11:=zr (zm (zm (zm zk hf) h1) h1)
 have hn:XB j (-(@Knobs.inr z.input.knobs z.padWire z.padWire)) (λi => -(Lyric.inr (S:=S i))):=by
  refine zr (Γ:=((ρ:(ρ:(ρ:(_:Unit)×FQ.Frame)×Shape ρ.2.g)×Shape ρ.1.2.g)×ρ.1.2.Hom ρ.2)) (s:=λi=>⟨⟨⟨⟨(),F i⟩,S i⟩,S1 i⟩,Lyric.inr (S:=S i)⟩) ?_
  exact zm (zm (zm (zm zk hf) hs) h1) hinr
 exact Rep.unique (z.jX m (L:=Chime.add (z.hall m)) (ell:=ly) hf hs
  hfst hfst hfst h00 h11 hinr hinr hn h01) he
def Tc:z.Tune:=by
 refine (imB1 (adB1 start z.p) _).pick ?_
 exact λρ=>Lyric.square (ρ.2.Stereo ρ.2.shard)
set_option maxHeartbeats 300000 in
lemma zKk :
  z.tune m (Chime.square (z.hall m))=z.Tc:=by
 obtain ⟨j,T,h⟩:=(adB1 start z.p).ok
 let P:=λi=>(T i).2
 have hp:Rep j z.p P:=h.2
 let F:=λi=>(P i).frame
 let S:∀ i,Shape (F i).g:=λi=>(P i).Stereo (P i).shard
 have hf:Rep j z.input.f F:=zr (zm zk hp)
 have hs:Rep j z.padWire.val S:=zr (zm zk hp)
 let S1:=λi=>(S i).prod (S i)
 have h1:Rep j (z.input.pair z.padWire z.padWire).val S1:=by
  refine zr (Γ:=(ρ:(ρ:(_:Unit)×FQ.Frame)×Shape ρ.2.g)×Shape ρ.1.2.g)
   (s:=λi=>⟨⟨⟨(),F i⟩,S i⟩,S i⟩) ?_
  exact zm (zm (zm zk hf) hs) hs
 let ly:=λi=>Lyric.square (S i)
 have he:Rep j (z.Tc) ly:=zr (zm zk hp)
 have hfst:XB j (@Knobs.fst z.input.knobs z.padWire z.padWire) (λi=>Lyric.fst (S:=S i)):=zr (zm (zm (zm zk hf) hs) hs)
 have hinr:XB j (@Knobs.inr z.input.knobs z.padWire z.padWire) (λi=>Lyric.inr (S:=S i)):=zr (zm (zm (zm zk hf) hs) hs)
 let v01:=(0:z.input.Map z.padWire (z.input.pair z.padWire z.padWire))
 let m01:=λi=>(0:(S i).Hom (S1 i))
 have h01:XB j v01 m01:=zr (zm (zm (zm zk hf) hs) h1)
 let v00:=(0:z.input.Map z.padWire z.padWire)
 let m00:=λi=>(0:(S i).Hom (S i))
 have h00:XB j v00 m00:=zr (zm (zm (zm zk hf) hs) hs)
 let v11:=(0:z.input.Map (z.input.pair z.padWire z.padWire) (z.input.pair z.padWire z.padWire))
 let m11:=λi=>(0:(S1 i).Hom (S1 i))
 have h11:XB j v11 m11:=zr (zm (zm (zm zk hf) h1) h1)
 let v10:=(0:z.input.Map (z.input.pair z.padWire z.padWire) z.padWire)
 let m10:=λi=>(0:(S1 i).Hom (S i))
 have h10:XB j v10 m10:=zr (zm (zm (zm zk hf) h1) hs)
 have hn:XB j (-(@Knobs.inr z.input.knobs z.padWire z.padWire)) (λi => -(Lyric.inr (S:=S i))):=by
  refine zr (Γ:=((ρ:(ρ:(ρ:(_:Unit)×FQ.Frame)×Shape ρ.2.g)×Shape ρ.1.2.g)×ρ.1.2.Hom ρ.2)) (s:=λi=>⟨⟨⟨⟨(),F i⟩,S i⟩,S1 i⟩,Lyric.inr (S:=S i)⟩) ?_
  exact zm (zm (zm (zm zk hf) hs) h1) hinr
 have hid:XB j (@Knobs.id z.input.knobs z.padWire) (λi=>(Lyric.square (S i)).ac):=zr (zm (zm zk hf) hs)
 exact Rep.unique (z.jX m (L:=Chime.square (z.hall m)) (ell:=ly) hf hs
  hfst hfst h10 hid h11 h01 h01 hinr hn) he
def sT (s t:z.input.sig.Arr z.padWire z.padWire):z.Tune:=by
 refine (imB1 (adB1 (adB1 (adB1 start z.p) s) t) _).pick ?_
 exact λρ=>Lyric.slide ρ.1.2 ρ.2
set_option maxHeartbeats 300000 in
lemma zKj (s t:z.input.sig.Arr z.padWire z.padWire) :
  z.tune m (Chime.slide (z.hall m) s t)=z.sT s t:=by
 obtain ⟨j,T,h⟩:=(adB1 (adB1 (adB1 start z.p) s) t).ok
 let P:=λi=>(T i).1.1.2
 have hp:Rep j z.p P:=h.1.1.2
 let R:=λi=>(T i).1.2
 let U:=λi=>(T i).2
 have hr:Rep j s R:=h.1.2
 have hu:Rep j t U:=h.2
 let F:=λi=>(P i).frame
 let S:∀ i,Shape (F i).g:=λi=>(P i).Stereo (P i).shard
 have hf:Rep j z.input.f F:=zr (zm zk hp)
 have hs:Rep j z.padWire.val S:=zr (zm zk hp)
 let S1:=λi=>(S i).prod (S i)
 have h1:Rep j (z.input.pair z.padWire z.padWire).val S1:=by
  refine zr (Γ:=(ρ:(ρ:(_:Unit)×FQ.Frame)×Shape ρ.2.g)×Shape ρ.1.2.g)
   (s:=λi=>⟨⟨⟨(),F i⟩,S i⟩,S i⟩) ?_
  exact zm (zm (zm zk hf) hs) hs
 let ly:=λi=>Lyric.slide (R i) (U i)
 have he:Rep j (z.sT s t) ly:=zr (zm (zm (zm zk hp) hr) hu)
 have hfst:XB j (@Knobs.fst z.input.knobs z.padWire z.padWire) (λi=>Lyric.fst (S:=S i)):=zr (zm (zm (zm zk hf) hs) hs)
 have hinr:XB j (@Knobs.inr z.input.knobs z.padWire z.padWire) (λi=>Lyric.inr (S:=S i)):=zr (zm (zm (zm zk hf) hs) hs)
 let v01:=(0:z.input.Map z.padWire (z.input.pair z.padWire z.padWire))
 let m01:=λi=>(0:(S i).Hom (S1 i))
 have h01:XB j v01 m01:=zr (zm (zm (zm zk hf) hs) h1)
 let v00:=(0:z.input.Map z.padWire z.padWire)
 let m00:=λi=>(0:(S i).Hom (S i))
 have h00:XB j v00 m00:=zr (zm (zm (zm zk hf) hs) hs)
 let v11:=(0:z.input.Map (z.input.pair z.padWire z.padWire) (z.input.pair z.padWire z.padWire))
 let m11:=λi=>(0:(S1 i).Hom (S1 i))
 have h11:XB j v11 m11:=zr (zm (zm (zm zk hf) h1) h1)
 let v10:=(0:z.input.Map (z.input.pair z.padWire z.padWire) z.padWire)
 let m10:=λi=>(0:(S1 i).Hom (S i))
 have h10:XB j v10 m10:=zr (zm (zm (zm zk hf) h1) hs)
 have hn:XB j (-(@Knobs.inr z.input.knobs z.padWire z.padWire)) (λi => -(Lyric.inr (S:=S i))):=by
  refine zr (Γ:=((ρ:(ρ:(ρ:(_:Unit)×FQ.Frame)×Shape ρ.2.g)×Shape ρ.1.2.g)×ρ.1.2.Hom ρ.2)) (s:=λi=>⟨⟨⟨⟨(),F i⟩,S i⟩,S1 i⟩,Lyric.inr (S:=S i)⟩) ?_
  exact zm (zm (zm (zm zk hf) hs) h1) hinr
 have hub:XB j (@Knobs.Arr.comp z.input.knobs _ _ _ t (@Knobs.fst z.input.knobs z.padWire z.padWire)) (λi=>(U i).comp (Lyric.fst (S:=S i))):=by
  refine zr (Γ:=((ρ:(ρ:(ρ:(ρ:(ρ:(_:Unit)×FQ.Frame)×Shape ρ.2.g)×Shape ρ.1.2.g)×Shape ρ.1.1.2.g)×ρ.1.2.Hom ρ.2)×ρ.1.1.1.2.Hom ρ.1.1.2)) (s:=λi=>⟨⟨⟨⟨⟨⟨(),F i⟩,S1 i⟩,S i⟩,S i⟩,U i⟩,Lyric.fst (S:=S i)⟩) ?_
  exact (zm (zm (zm (zm (zm (zm zk hf) h1) hs) hs) hu) hfst)
 have ha:XB j (@Knobs.Arr.comp z.input.knobs _ _ _ (@Knobs.inr z.input.knobs z.padWire z.padWire) s) (λi=>(Lyric.inr (S:=S i)).comp (R i)):=by
  refine zr (Γ:=((ρ:(ρ:(ρ:(ρ:(ρ:(_:Unit)×FQ.Frame)×Shape ρ.2.g)×Shape ρ.1.2.g)×Shape ρ.1.1.2.g)×ρ.1.2.Hom ρ.2)×ρ.1.1.1.2.Hom ρ.1.1.2)) (s:=λi=>⟨⟨⟨⟨⟨⟨(),F i⟩,S i⟩,S i⟩,S1 i⟩,Lyric.inr (S:=S i)⟩,R i⟩) ?_
  exact (zm (zm (zm (zm (zm (zm zk hf) hs) hs) h1) hinr) hr)
 exact Rep.unique (z.jX m (L:=Chime.slide (z.hall m) s t) (ell:=ly) hf hs
  hfst hub h10 h00 h11 ha hn h01 h01) he
end
private abbrev Vr:=(ρ:(ρ:(ρ:(ρ:(ρ:(ρ:(_:(_:(ρ:(_:Unit)×Production)×Lyric (ρ.2.Stereo ρ.2.shard))×Oracle.World)×ℝ)×Script.Mark ρ.1.1.1.2.script)×Script.Mark ρ.1.1.1.1.2.script)×ρ.1.1.1.1.1.2.stock.Table)×ρ.1.1.1.1.1.1.2.stock.Table)×ρ.1.1.1.1.1.1.1.2.stock.Table)×ρ.1.1.1.1.1.1.1.1.2.stock.Table
private def qk4:Vr->Prop:=(λρ=>Lyric.Echo (g:=(Production.frame ρ.1.1.1.1.1.1.1.1.1.2).g) ρ.1.1.1.1.1.1.1.1.2 (Production.db ρ.1.1.1.1.1.1.1.1.1.2 ρ.1.1.1.1.1.1.1.2) ρ.1.1.1.1.1.1.2 ρ.1.1.1.1.1.2 ρ.1.1.1.1.2 (Script.Mark.gate ρ.1.1.1.2) (Script.Mark.gate ρ.1.1.2) (Script.Mark.gate ρ.1.2) (Script.Mark.gate ρ.2))
section
variable{Γ:Type*}{d:Context Γ}{P:Γ->Production}{L:∀ i,Lyric ((P i).Stereo (P i).shard)}{X Y:∀ i,Script.Mark (P i).script}{A B C D:∀ i,(P i).stock.Table}{E:Γ->ℝ}{W:Γ->Oracle.World}
lemma tT {l:z.Tune} {w:Oracle.Worlds} {e:ND ℝ}
  {x y:z.Mark} {a b c t:z.Table}
  (hp:Val d z.p (a:=λ _=>Production) P)
  (hl:Val d l (a:=λi=>Lyric ((P i).Stereo (P i).shard)) L)
  (hw:Val d w (a:=λ _=>Oracle.World) W)
  (he:Val d e (a:=λ _=>ℝ) E)
  (hx:Val d x (a:=λi=>Script.Mark (P i).script) X)
  (hy:Val d y (a:=λi=>Script.Mark (P i).script) Y)
  (ha:Val d a (a:=λi=>(P i).stock.Table) A)
  (hb:Val d b (a:=λi=>(P i).stock.Table) B)
  (hc:Val d c (a:=λi=>(P i).stock.Table) C)
  (hd:Val d t (a:=λi=>(P i).stock.Table) D) :
  Rel d (z.Echo w l x y a b c t e) (λi =>
   Lyric.Echo (g:=(P i).frame.g) (L i) ((P i).db (W i)) (E i) (X i) (Y i)
   (.gate (A i)) (.gate (B i)) (.gate (C i)) (.gate (D i))):=by
 refine W4 (Δ:=Vr) (p:=qk4)
  (s:=λi=>⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(),P i⟩,L i⟩,W i⟩,E i⟩,X i⟩,Y i⟩,A i⟩,B i⟩,C i⟩,D i⟩) ?_
 exact Y1 (Y1 (Y1 (Y1 (Y1 (Y1 (Y1 (Y1 (Y1 (Y1 W1 hp) hl) hw) he) hx) hy) ha) hb) hc) hd
end
set_option maxHeartbeats 305000 in
lemma zgm (a) {u} (sharp:z.Sharp u) :
   let X:=z.line m (z.mask u)
   ((z.play m a).prod (z.play m a)).image X<=X:=by
 dsimp only
 by_cases ha:z.Valid a
 swap
 · rw [G6,z.Vj m ha]
   intro x _
   have h :
     (0:(WD (z.hall m) (z.hall m))).prod (0:(WD (z.hall m) (z.hall m)))=0:=by apply Hom.ext;intro xx;simp
   simp [h]
 have:=z.instWholeHall m
 obtain ⟨b,hb,le⟩:=sharp
 apply Chime.keeps (c:=z.play m a) (d:=z.play m a)
 apply z.ensemble m ha ha ha ha
 intro w hw
 refine ⟨b - z.pulse w (z.mask u)+z.s,by (apply AlmostLE.absorb le (AlmostEq.le (C5 ((zs2 z).2)));linarith only []), ?_⟩
 erw [z.zKi m]
 revert hw;revert hb;revert ha
 let d:=adB1 (adB1 (adB1 (adB1 (adB1 start z.p) a) b) u) w
 have hp:Val d z.p (a:=λ _=>Production) (λq=>q.1.1.1.1.2):=KF (KF (KF (KF UF)))
 have hx:Val d (z.mask u) (a:=λq=>Script.Mark q.1.1.1.1.2.script)
    (λq=>.mask (some q.1.2)):=by
   apply K1
   · exact Y1 (Y1 W1 hp) (KF UF)
   all_goals rfl
 have ht:Val d z.Sc (a:=λq=>Lyric (q.1.1.1.1.2.Stereo q.1.1.1.1.2.shard))
    (λq=>Lyric.mask _):=by
   apply K1
   · exact Y1 W1 hp
   all_goals rfl
 have hs:Val d z.s (a:=λ _=>ℝ) (λq=>q.1.1.1.1.2.dial.s):=by
   apply K1
   · exact Y1 W1 hp
   all_goals rfl
 have hr:Val d (z.pulse w (z.mask u)) (a:=λ _=>ℝ)
    (λq=> (q.1.1.1.1.2.db q.2).rate (.mask (some q.1.2))):=by
   apply K1
   · exact Y1 (Y1 (Y1 W1 hp) UF) hx
   all_goals rfl
 have he:Val d (b - z.pulse w (z.mask u)+z.s) (a:=λ _=>ℝ)
    (λq=>q.1.1.2 - (q.1.1.1.1.2.db q.2).rate (.mask (some q.1.2))+q.1.1.1.1.2.dial.s) :=
   mapV₂ (u:=λx y:ℝ=>x+y) (mapV₂ (u:=λx y:ℝ=>x-y) (KF (KF UF)) hr) hs
 have hA:Val d a (a:=λq=>q.1.1.1.1.2.stock.Table) (λq=>q.1.1.1.2):=KF (KF (KF UF))
 have hv:=z.tT hp ht (w:=w) UF he hx hx hA hA hA hA
 refine Claim.use (C:=d) ⟨_,impV (askSt d (z.Valid a)).val (impV (askSt d (z.Limit u b)).val (impV (askSt d (z.input.Good w)).val hv))⟩ ?_
 rintro ⟨⟨⟨⟨⟨_,P⟩,a⟩,b⟩,u⟩,w⟩ ha hb hw
 exact(P.voice hw).keeps a ha u b hb
section
open NSA.ShelfModel NSA.Tiny
def OV (a:z.Scalar):z.input.Map (z.input.pair z.zcm z.zcm) z.zcm:=by
 refine (imB1 (adB1 (adB1 start z.p) a) _).pick ?_
 exact λρ=>ρ.1.2.script.gong ρ.1.2.shard ρ.2
end
end Performance
end Casting
end EllipticRank
end
end NumberTheory
end OAI
end
noncomputable section
open OAI.NumberTheory.RankCircuits renaming NSA.Rep-> XB,NSA.Pin21.extend-> GB,HX.Hom-> WD,NSA.Pin21.prev-> KF,NSA.Pin21.here-> UF
namespace OAI
namespace NumberTheory
section
open RankCircuits.NSA.Pin21 RankCircuits.Growth
namespace EllipticRank
namespace Casting
namespace Performance
open RankCircuits NSA Growth Gate Gems Arrow HX Obj
variable(z:Performance)[z.Airy](m:FQ.Mill z.input)
section
open NSA.ShelfModel NSA.Tiny
set_option maxHeartbeats 355000 in
private lemma zKE {j:NSA.ShelfModel.Stage} {F:Sample->FQ.Frame}
  {S0:∀ i,Shape (F i).g} {t0:∀ i,(S0 i).Hom (S0 i)} {a:z.Scalar}
  (hf:XB j z.input.f F) (h0:XB j z.padWire.val S0)
  (r0:XB j (z.slot a) t0) :
  XB j (Chime.twice (z.hall m) (z.slot a)) (λi =>
   Lyric.snd (S:=(S0 i).prod (S0 i))+((t0 i).prodMap (t0 i)).comp (Lyric.fst (S:=(S0 i).prod (S0 i)))):=by
 let V0:=z.padWire
 let V1:=z.zcm
 let S1:=λi=>(S0 i).prod (S0 i)
 have h1:XB j V1.val S1:=by
  refine zr (Γ:=(ρ:(ρ:(_:Unit)×FQ.Frame)×Shape ρ.2.g)×Shape ρ.1.2.g)
   (s:=λi=>⟨⟨⟨(),F i⟩,S0 i⟩,S0 i⟩) ?_
  exact zm (zm (zm zk hf) h0) h0
 let V2:=z.input.pair V1 V1
 let S2:=λi=>(S1 i).prod (S1 i)
 have h2:XB j V2.val S2:=by
  refine zr (Γ:=(ρ:(ρ:(_:Unit)×FQ.Frame)×Shape ρ.2.g)×Shape ρ.1.2.g)
   (s:=λi=>⟨⟨⟨(),F i⟩,S1 i⟩,S1 i⟩) ?_
  exact zm (zm (zm zk hf) h1) h1
 let v0:=z.slot a
 let v1 := @Knobs.fst z.input.knobs V0 V0
 let t1:=λi=>LinearMap.fst (F i).g.𝕜 (S0 i).Sig (S0 i).Sig
 have r1:XB j v1 t1:=zr (zm (zm (zm zk hf) h0) h0)
 let v2 := @Knobs.snd z.input.knobs V0 V0
 let t2:=λi=>LinearMap.snd (F i).g.𝕜 (S0 i).Sig (S0 i).Sig
 have r2:XB j v2 t2:=zr (zm (zm (zm zk hf) h0) h0)
 let v3 := @Knobs.fst z.input.knobs V1 V1
 let t3:=λi=>LinearMap.fst (F i).g.𝕜 (S1 i).Sig (S1 i).Sig
 have r3:XB j v3 t3:=zr (zm (zm (zm zk hf) h1) h1)
 let v4 := @Knobs.snd z.input.knobs V1 V1
 let t4:=λi=>LinearMap.snd (F i).g.𝕜 (S1 i).Sig (S1 i).Sig
 have r4:XB j v4 t4:=zr (zm (zm (zm zk hf) h1) h1)
 let v5 := @Knobs.Arr.comp z.input.knobs _ _ _ v0 v1
 let t5:=λi=>(t0 i).comp (t1 i)
 have r5:XB j v5 t5:=by
  refine zr (j:=j) (Γ:=((ρ:(ρ:(ρ:(ρ:(ρ:(_:Unit)×FQ.Frame)×Shape ρ.2.g)×Shape ρ.1.2.g)×Shape ρ.1.1.2.g)×ρ.1.2.Hom ρ.2)×ρ.1.1.1.2.Hom ρ.1.1.2)) (α:=λρ=>ρ.1.1.1.1.2.Sig →ₗ[ρ.1.1.1.1.1.2.g.𝕜] ρ.1.1.2.Sig) (f:=λρ=>ρ.1.2.comp ρ.2) (s:=λi=>⟨⟨⟨⟨⟨⟨(),F i⟩,S1 i⟩,S0 i⟩,S0 i⟩,t0 i⟩,t1 i⟩) ?_
  exact (zm (zm (zm (zm (zm (zm zk hf) h1) h0) h0) r0) r1)
 let v6 := @Knobs.Arr.comp z.input.knobs _ _ _ v0 v2
 let t6:=λi=>(t0 i).comp (t2 i)
 have r6:XB j v6 t6:=by
  refine zr (j:=j) (Γ:=((ρ:(ρ:(ρ:(ρ:(ρ:(_:Unit)×FQ.Frame)×Shape ρ.2.g)×Shape ρ.1.2.g)×Shape ρ.1.1.2.g)×ρ.1.2.Hom ρ.2)×ρ.1.1.1.2.Hom ρ.1.1.2)) (α:=λρ=>ρ.1.1.1.1.2.Sig →ₗ[ρ.1.1.1.1.1.2.g.𝕜] ρ.1.1.2.Sig) (f:=λρ=>ρ.1.2.comp ρ.2) (s:=λi=>⟨⟨⟨⟨⟨⟨(),F i⟩,S1 i⟩,S0 i⟩,S0 i⟩,t0 i⟩,t2 i⟩) ?_
  exact (zm (zm (zm (zm (zm (zm zk hf) h1) h0) h0) r0) r2)
 let v7 := @Knobs.Arr.pair z.input.knobs _ _ _ v5 v6
 let t7:=λi=>(t5 i).prod (t6 i)
 have r7:XB j v7 t7:=by
  refine zr (j:=j) (Γ:=((ρ:(ρ:(ρ:(ρ:(ρ:(_:Unit)×FQ.Frame)×Shape ρ.2.g)×Shape ρ.1.2.g)×Shape ρ.1.1.2.g)×ρ.1.1.2.Hom ρ.1.2)×ρ.1.1.1.2.Hom ρ.1.2))  (s:=λi=>⟨⟨⟨⟨⟨⟨(),F i⟩,S1 i⟩,S0 i⟩,S0 i⟩,t5 i⟩,t6 i⟩) ?_
  exact (zm (zm (zm (zm (zm (zm zk hf) h1) h0) h0) r5) r6)
 let v8 := @Knobs.Arr.comp z.input.knobs _ _ _ v7 v3
 let t8:=λi=>(t7 i).comp (t3 i)
 have r8:XB j v8 t8:=by
  refine zr (j:=j) (Γ:=((ρ:(ρ:(ρ:(ρ:(ρ:(_:Unit)×FQ.Frame)×Shape ρ.2.g)×Shape ρ.1.2.g)×Shape ρ.1.1.2.g)×ρ.1.2.Hom ρ.2)×ρ.1.1.1.2.Hom ρ.1.1.2)) (α:=λρ=>ρ.1.1.1.1.2.Sig →ₗ[ρ.1.1.1.1.1.2.g.𝕜] ρ.1.1.2.Sig) (f:=λρ=>ρ.1.2.comp ρ.2) (s:=λi=>⟨⟨⟨⟨⟨⟨(),F i⟩,S2 i⟩,S1 i⟩,S1 i⟩,t7 i⟩,t3 i⟩) ?_
  exact (zm (zm (zm (zm (zm (zm zk hf) h2) h1) h1) r7) r3)
 let v9:=v4+(show z.input.knobs.Arr (Knobs.prod V1 V1) V1 from v8)
 let t9:=λi=>t4 i+(show (S2 i).Hom (S1 i) from t8 i)
 have r9:XB j v9 t9:=by
  refine zr (j:=j) (Γ:=((ρ:(ρ:(ρ:(ρ:(_:Unit)×FQ.Frame)×Shape ρ.2.g)×Shape ρ.1.2.g)×ρ.1.2.Hom ρ.2)×ρ.1.1.2.Hom ρ.1.2))  (s:=λi=>⟨⟨⟨⟨⟨(),F i⟩,S2 i⟩,S1 i⟩,t4 i⟩,t8 i⟩) ?_
  exact (zm (zm (zm (zm (zm zk hf) h2) h1) r4) r8)
 exact r9
set_option maxHeartbeats 353000 in
private lemma zKD (a:z.Scalar) :
  Chime.twice (z.hall m) (z.slot a)=z.OV a:=by
 obtain ⟨j,T,h⟩:=(adB1 (adB1 start z.p) a).ok
 let P:=λi=>(T i).1.2
 let A:=λi=>(T i).2
 let F:=λi=>(P i).frame
 let S0:∀ i,Shape (F i).g:=λi=>(P i).Stereo (P i).shard
 let V0:=z.padWire
 have hp:XB j z.p P:=h.1.2
 have ha:XB j a A:=h.2
 have hf:XB j z.input.f F:=zr (zm zk hp)
 have h0:XB j V0.val S0:=zr (zm zk hp)
 let v0:=z.slot a
 let t0:∀ i,(S0 i).Hom (S0 i):=λi=>(P i).stage.slotMul (P i).shard (A i)
 have r0:XB j v0 t0:=zr (zm (zm zk hp) ha)
 have hy:XB j (z.OV a) (λi=>(P i).script.gong (P i).shard (A i)):=zr (zm (zm zk hp) ha)
 exact NSA.Rep.unique (z.zKE m hf h0 r0) hy
end
set_option maxHeartbeats 600000 in
open NSA.ShelfModel NSA.Tiny NSA.Transfer in
private lemma zfU {u b a} (hb:z.Limit u b) (ha:z.Admits a)
  {w} (hw:z.input.Good w) :
  let n:=z.note (z.mask u)
  z.input.feeMap (z.input.prodOre n n) (Chime.twice (z.hall m) (z.slot a)) w ≤
   b+z.s:=by
 dsimp only
 erw [z.zKD m a]
 let ctx:=adB1 (adB1 (adB1 (adB1 (adB1 start z.p) a) b) u) w
 have H:=(askSt ctx (z.Admits a)).val
 have K:=(askSt ctx (z.Limit u b)).val
 have G:=(askSt ctx (z.input.Good w)).val
 obtain ⟨j,T,h⟩:=ctx.ok
 let P:=λi=>(T i).1.1.1.1.2
 let A:=λi=>(T i).1.1.1.2
 let B:=λi=>(T i).1.1.2
 let U:=λi=>(T i).1.2
 let W:=λi=>(T i).2
 have hp:XB j z.p P:=h.1.1.1.1.2
 have hA:XB j a A:=h.1.1.1.2
 have hB:XB j b B:=h.1.1.2
 have hU:XB j u U:=h.1.2
 have hW:XB j w W:=h.2
 let F:=λi=>(P i).frame
 let S0:∀ i,Shape (F i).g:=λi=>(P i).Stereo (P i).shard
 let V0:=z.padWire
 have hf:XB j z.input.f F:=zr (zm zk hp)
 have h0:XB j V0.val S0:=zr (zm zk hp)
 let V1:=z.zcm
 let S1:=λi=>(S0 i).prod (S0 i)
 have h1:XB j V1.val S1:=by
  refine zr (Γ:=(ρ:(ρ:(_:Unit)×FQ.Frame)×Shape ρ.2.g)×Shape ρ.1.2.g)
   (s:=λi=>⟨⟨⟨(),F i⟩,S0 i⟩,S0 i⟩) ?_
  exact zm (zm (zm zk hf) h0) h0
 let V2:=z.input.pair V1 V1
 let S2:=λi=>(S1 i).prod (S1 i)
 have h2:XB j V2.val S2:=by
  refine zr (Γ:=(ρ:(ρ:(_:Unit)×FQ.Frame)×Shape ρ.2.g)×Shape ρ.1.2.g)
   (s:=λi=>⟨⟨⟨(),F i⟩,S1 i⟩,S1 i⟩) ?_
  exact zm (zm (zm zk hf) h1) h1
 let X:∀ i,Script.Mark (P i).script:=λi => .mask (some (U i))
 let N:=λi=>(P i).script.note (P i).shard (X i)
 have hx:XB j (z.mask u) X:=zr (zm (zm zk hp) hU)
 have hn:XB j (z.note (z.mask u)) N:=zr (zm (zm zk hp) hx)
 let n:=z.note (z.mask u)
 let Y:=λi=>(P i).script.gong (P i).shard (A i)
 have hy:XB j (z.OV a) Y:=zr (zm (zm zk hp) hA)
 have hv:XB j (z.input.prodOre n n) (λi=>(N i).prod (N i)):=by
  refine zr (Γ:=(ρ:(ρ:(ρ:(ρ:(_:Unit)×FQ.Frame)×Shape ρ.2.g)×Shape ρ.1.2.g) ×
    Bundle ρ.1.1.2.C ρ.1.2)×Bundle ρ.1.1.1.2.C ρ.1.2)
   (s:=λi=>⟨⟨⟨⟨⟨(),F i⟩,S1 i⟩,S1 i⟩,N i⟩,N i⟩) ?_
  exact zm (zm (zm (zm (zm zk hf) h1) h1) hn) hn
 have hm:XB j (z.input.feeMap (z.input.prodOre n n) (z.OV a))
   (λi=>(F i).feeMap ((N i).prod (N i)) (Y i)):=by
  refine zr (Γ:=((ρ:(ρ:(ρ:(ρ:(_:Unit)×FQ.Frame)×Shape ρ.2.g)×Shape ρ.1.2.g) ×
    Bundle ρ.1.1.2.C ρ.1.2)×ρ.1.1.2.Hom ρ.1.2))
   (s:=λi=>⟨⟨⟨⟨⟨(),F i⟩,S2 i⟩,S1 i⟩,(N i).prod (N i)⟩,Y i⟩) ?_
  exact zm (zm (zm (zm (zm zk hf) h2) h1) hv) hy
 have hfee:=P8 (rep_std _ Oracle.World) (rep_std _ ℝ) hm hW
 have hs:XB j z.s (λi=>(P i).dial.s):=zr (zm zk hp)
 apply (ple hfee (pa hB hs)).mpr
 exact ((((H.get h).mp ha).and ((K.get h).mp hb)).and ((G.get h).mp hw)).mono λi hi =>
  le_of_eq_of_le ((P i).zay (W i) (U i) (A i)) (((P i).voice hi.2).keepsSlot (A i) hi.1.1 (U i) (B i) hi.1.2)
lemma qkN (a) {u} (sharp:z.Sharp u) :
   let X:=z.line m (z.mask u)
   ((z.b5 m a).prod (z.b5 m a)).image X<=X:=by
 dsimp only
 by_cases ha:z.Admits a
 swap
 · rw [G6,z.Pv m ha]
   intro x _
   have h :
    (0:(WD (z.hall m) (z.hall m))).prod (0:(WD (z.hall m) (z.hall m)))=0:=by apply Hom.ext;intro xx;simp
   simp [h]
 have:=z.instWholeHall m
 obtain ⟨b,hb,le⟩:=sharp
 rw [z.V9 m ha]
 apply Chime.keeps_plain
 have h:=z.qAL (z.mask u)
 erw [Jr, <- m.prod_ingot h h]
 apply m.dim_image_le (z.input.fine_prodOre h h)
 intro w hw
 have:=z.zfU m hb ha hw
 dsimp only at this
 refine dd3 ?_ (le.trans (z.Ec m (z.mask u)).le)
 exact(C5 z.zs2.2).le.balance (by linarith only[this])
end EllipticRank.Casting.Performance
end
namespace EllipticRank.Casting.Performance
open RankCircuits.NSA.Pin21 RankCircuits NSA Growth Gate Gems Arrow HX Obj
variable(z:Performance)[z.Airy](m:FQ.Mill z.input)
def sum(a b:z.Table):z.Table:=Housing.Stencil.Sum z.env z.stock a b
set_option maxHeartbeats 364000 in
lemma zgt {a b} (ha:z.Valid a) (hb:z.Valid b) (h:z.Valid (z.sum a b)) :
  z.play m (z.sum a b)=z.play m a+z.play m b:=by
 have:=z.instWholeHall m
 apply Chime.adds (d:=z.play m a)
 apply z.Yk m ha hb h ha
 intro w hw
 erw [z.zKh m]
 revert hw;revert h;revert hb;revert ha
 let ctx:=(adB1 (adB1 (adB1 (adB1 start z.p) a) b) w)
 have hp:Val ctx z.p (a:=λ _=>Production) (λq=>q.1.1.1.2):=KF (KF (KF (UF)))
 have hs:Val ctx z.s (a:=λ _=>ℝ) (λq=>q.1.1.1.2.dial.s):=by
  apply K1
  · exact Y1 W1 hp
  all_goals rfl
 have hA:Val ctx a (a:=λq=>q.1.1.1.2.stock.Table) (λq=>q.1.1.2):=KF (KF (UF))
 have hB:Val ctx b (a:=λq=>q.1.1.1.2.stock.Table) (λq=>q.1.2):=KF (UF)
 have hx:Val ctx (z.gate a) (a:=λq=>Script.Mark q.1.1.1.2.script)
    (λq=>.gate q.1.1.2):=by
  apply K1
  · exact Y1 (Y1 W1 hp) hA
  all_goals rfl
 have ht:Val ctx (z.Rc) (a:=λq=>Lyric (q.1.1.1.2.Stereo q.1.1.1.2.shard))
    (λq=>Lyric.add _):=by
  apply K1
  · exact Y1 W1 hp
  all_goals rfl
 have hC:Val ctx (z.sum a b) (a:=λq=>q.1.1.1.2.stock.Table) (λq=>q.1.1.2+q.1.2):=by
  apply K1
  · apply Y1
    · apply Y1
      · apply dab
        · apply pushV
          · exact emptyV
          · exact dataV (dab dac hp)
        · exact dataV (Y1 W1 hp)
      · exact hA
    · exact hB
  all_goals rfl
 have hv:=z.tT hp ht (w:=w) (UF) hs hx hx hA hB hC hA
 refine Claim.use (C:=ctx) ⟨_,(impV (askSt ctx (z.Valid a)).val (impV (askSt ctx (z.Valid b)).val (impV (askSt ctx (z.Valid (z.sum a b))).val (impV (askSt ctx (z.input.Good w)).val hv))))⟩ ?_
 rintro ⟨⟨⟨⟨_,P⟩,a⟩,b⟩,w⟩ ha hb h hw
 exact(P.voice hw).playAdd a b ha hb h
section
variable{Γ:Type*}{D:Context Γ}{P:Γ->Production}
private lemma OE (hp:Val D z.p (a:=λ _=>Production) P) :
  Val D z.Table (a:=λ _=>Type) (λt=>(P t).stock.Table):=by
 have he:Val D z.env (a:=λ _=>Housing.Env) (λt=>(P t).dial.toEnv):=by
  apply K1
  · exact Y1 W1 hp
  all_goals rfl
 have hs:Val D z.stock (a:=λt=>Housing.Stock (P t).dial.d) (λt=>(P t).stock):=by
  apply K1
  · exact Y1 W1 hp
  all_goals rfl
 exact Q2 (A:=λ(t:(u:(_:PUnit.{1})×Housing.Env)×Housing.Stock u.2.d)=>t.2.Table)
  (Y1 (Y1 W1 he) hs)
end
set_option maxHeartbeats 364000 in
lemma zgs {a b c d} (ha:z.Valid a) (hb:z.Valid b)
  (hc:z.Valid c) (hd:z.Valid d)
  (h:Housing.Stencil.Comm z.env z.stock a b c d) :
  (z.play m a).comp (z.play m b)=(z.play m c).comp (z.play m d):=by
 have:=z.instWholeHall m
 apply Chime.squares
 apply z.Yk m hb hd ha hc
 intro w hw
 erw [z.zKk m]
 revert hw;revert h;revert hd;revert hc;revert hb;revert ha
 let c1:=GB start z.p C2
 let c2:=GB c1 a (z.OE UF)
 let c3:=GB c2 b (z.OE (KF UF))
 let c4:=GB c3 c (z.OE (KF (KF UF)))
 let c5:=GB c4 d (z.OE (KF (KF (KF UF))))
 let ctx:=GB c5 w C2
 have hp:Val ctx z.p (a:=λ _=>Production) (λq=>q.1.1.1.1.1.2):=KF (KF (KF (KF (KF (UF)))))
 have hs:Val ctx z.s (a:=λ _=>ℝ) (λq=>q.1.1.1.1.1.2.dial.s):=by
  apply K1
  · exact Y1 W1 hp
  all_goals rfl
 have hA:Val ctx a (a:=λq=>q.1.1.1.1.1.2.stock.Table) (λq=>q.1.1.1.1.2):=KF (KF (KF (KF (UF))))
 have hB:Val ctx b (a:=λq=>q.1.1.1.1.1.2.stock.Table) (λq=>q.1.1.1.2):=KF (KF (KF (UF)))
 have hC:Val ctx c (a:=λq=>q.1.1.1.1.1.2.stock.Table) (λq=>q.1.1.2):=KF (KF (UF))
 have hD:Val ctx d (a:=λq=>q.1.1.1.1.1.2.stock.Table) (λq=>q.1.2):=KF (UF)
 have hx:Val ctx (z.gate b) (a:=λq=>Script.Mark q.1.1.1.1.1.2.script)
   (λq=>.gate q.1.1.1.2):=by
  apply K1
  · exact Y1 (Y1 W1 hp) hB
  all_goals rfl
 have ht:Val ctx (z.Tc) (a:=λq=>Lyric (q.1.1.1.1.1.2.Stereo q.1.1.1.1.1.2.shard))
   (λq=>Lyric.square _):=by
  apply K1
  · exact Y1 W1 hp
  all_goals rfl
 have hv:=z.tT hp ht (w:=w) (UF) hs hx hx hB hD hA hC
 have he:Val ctx z.env (a:=λ _=>Housing.Env) (λq=>q.1.1.1.1.1.2.dial.toEnv):=by
  apply K1
  · exact Y1 W1 hp
  all_goals rfl
 have hu:Val ctx z.stock (a:=λq=>Housing.Stock q.1.1.1.1.1.2.dial.d) (λq=>q.1.1.1.1.1.2.stock):=by
  apply K1
  · exact Y1 W1 hp
  all_goals rfl
 have halla:Rel ctx (z.Valid a) (λq=>Housing.Gate q.1.1.1.1.1.2.stock q.1.1.1.1.2):=by
  refine W4 (C:=ctx) (Δ:=(ρ:(ρ:(_:Unit)×Housing.Env)×Housing.Stock ρ.2.d)×ρ.2.Table)
   (s:=λq=>⟨⟨⟨(),q.1.1.1.1.1.2.dial.toEnv⟩,q.1.1.1.1.1.2.stock⟩,q.1.1.1.1.2⟩) ?_
  exact Y1 (Y1 (Y1 W1 he) hu) hA
 have hallb:Rel ctx (z.Valid b) (λq=>Housing.Gate q.1.1.1.1.1.2.stock q.1.1.1.2):=by
  refine W4 (C:=ctx) (Δ:=(ρ:(ρ:(_:Unit)×Housing.Env)×Housing.Stock ρ.2.d)×ρ.2.Table)
   (s:=λq=>⟨⟨⟨(),q.1.1.1.1.1.2.dial.toEnv⟩,q.1.1.1.1.1.2.stock⟩,q.1.1.1.2⟩) ?_
  exact Y1 (Y1 (Y1 W1 he) hu) hB
 have hallc:Rel ctx (z.Valid c) (λq=>Housing.Gate q.1.1.1.1.1.2.stock q.1.1.2):=by
  refine W4 (C:=ctx) (Δ:=(ρ:(ρ:(_:Unit)×Housing.Env)×Housing.Stock ρ.2.d)×ρ.2.Table)
   (s:=λq=>⟨⟨⟨(),q.1.1.1.1.1.2.dial.toEnv⟩,q.1.1.1.1.1.2.stock⟩,q.1.1.2⟩) ?_
  exact Y1 (Y1 (Y1 W1 he) hu) hC
 have halld:Rel ctx (z.Valid d) (λq=>Housing.Gate q.1.1.1.1.1.2.stock q.1.2):=by
  refine W4 (C:=ctx) (Δ:=(ρ:(ρ:(_:Unit)×Housing.Env)×Housing.Stock ρ.2.d)×ρ.2.Table)
   (s:=λq=>⟨⟨⟨(),q.1.1.1.1.1.2.dial.toEnv⟩,q.1.1.1.1.1.2.stock⟩,q.1.2⟩) ?_
  exact Y1 (Y1 (Y1 W1 he) hu) hD
 have hall:Rel ctx (Housing.Stencil.Comm z.env z.stock a b c d)
   (λq=>Housing.Square q.1.1.1.1.1.2.dial.toEnv q.1.1.1.1.1.2.stock q.1.1.1.1.2 q.1.1.1.2 q.1.1.2 q.1.2):=by
  refine W4 (C:=ctx) (Δ:=(ρ:(ρ:(ρ:(ρ:(ρ:(_:Unit)×Housing.Env)×Housing.Stock ρ.2.d)×ρ.2.Table)×ρ.1.2.Table)×ρ.1.1.2.Table)×ρ.1.1.1.2.Table)
   (s:=λq=>⟨⟨⟨⟨⟨⟨(),q.1.1.1.1.1.2.dial.toEnv⟩,q.1.1.1.1.1.2.stock⟩,q.1.1.1.1.2⟩,q.1.1.1.2⟩,q.1.1.2⟩,q.1.2⟩) ?_
  exact Y1 (Y1 (Y1 (Y1 (Y1 (Y1 W1 he) hu) hA) hB) hC) hD
 have hf:Val ctx z.input.f (a:=λ _=>FQ.Frame) (λq=>q.1.1.1.1.1.2.frame):=by
  apply K1
  · exact Y1 W1 hp
  all_goals rfl
 have hg:Rel ctx (z.input.Good w) (λq=>q.1.1.1.1.1.2.frame.Good q.2):=by
  refine W4 (C:=ctx) (Δ:=(_:(_:Unit)×FQ.Frame)×Oracle.World)
   (s:=λq=>⟨⟨(),q.1.1.1.1.1.2.frame⟩,q.2⟩) ?_
  exact Y1 (Y1 W1 hf) UF
 refine Claim.use (C:=ctx) ⟨_,impV halla (impV hallb (impV hallc (impV halld (impV hall (impV hg hv)))))⟩ ?_
 rintro ⟨⟨⟨⟨⟨⟨_,P⟩,a⟩,b⟩,c⟩,d⟩,w⟩ ha hb hc hd h hw
 exact(P.voice hw).square b d a c hb hd ha hc h
section
variable{Γ:Type*}{D:Context Γ}{P:Γ->Production}
private lemma FX (hp:Val D z.p (a:=λ _=>Production) P) :
  Val D (z.input.Map z.padWire z.padWire) (a:=λ _=>Type)
   (λq=>((P q).Stereo (P q).shard).Hom ((P q).Stereo (P q).shard)):=by
 have hf:Val D z.input.f (a:=λ _=>FQ.Frame) (λt=>(P t).frame):=by
  apply K1
  · exact Y1 W1 hp
  all_goals rfl
 have ha:Val D z.padWire.val (a:=λt=>Shape (P t).frame.g) (λt=>(P t).Stereo (P t).shard):=by
  apply K1
  · exact Y1 W1 hp
  all_goals rfl
 exact Q2 (A:=λ(ρ:(ρ:(ρ:(_:Unit)×FQ.Frame)×Shape ρ.2.g)×Shape ρ.1.2.g)=>ρ.1.2.Hom ρ.2)
  (Y1 (Y1 (Y1 W1 hf) ha) ha)
end
private lemma zzR {Γ:Type*} (C:Context Γ) {p:Prop} {h:Γ->Prop} (e:Rel C p h) :
  pred C h->p:=by
 obtain ⟨j,r,g⟩:=C.ok
 intro hx
 apply (e.get g).mpr
 exact(NSA.Tiny.zq (F:=h) (e:=C.e) (s:=r) (C.sound g)).mp hx
private def zzQ (w:Oracle.Worlds) (s t:z.input.sig.Arr z.padWire z.padWire)
  (a b:z.Table):Prop:=by
 let s1:=GB start z.p C2
 let s2:=GB s1 w C2
 let s3:=GB s2 s (z.FX (KF UF))
 let s4:=GB s3 t (z.FX (KF (KF UF)))
 let s5:=GB s4 a (z.OE (KF (KF (KF UF))))
 let ctx:=GB s5 b (z.OE (KF (KF (KF (KF UF)))))
 exact pred ctx (λρ=>Slides (g:=Stage.g (Program.script (Production.toProgram ρ.1.1.1.1.1.2)).toStage (Production.shard ρ.1.1.1.1.1.2)) (Production.db ρ.1.1.1.1.1.2 ρ.1.1.1.1.2) (Production.toProgram ρ.1.1.1.1.1.2).dial.s ρ.1.1.1.2 ρ.1.1.2 (Script.Mark.gate ρ.1.2) (Script.Mark.gate ρ.2))
set_option maxHeartbeats 561000 in
private lemma qwK {a b:z.Table} {s t:z.input.sig.Arr z.padWire z.padWire}
  {w} (hr:z.zzQ w s t a b) :
  z.Echo w (z.sT s t) (z.gate a) (z.gate a) a b a a z.s:=by
 revert hr
 let s1:=GB start z.p C2
 let s2:=GB s1 w C2
 let s3:=GB s2 s (z.FX (KF UF))
 let s4:=GB s3 t (z.FX (KF (KF UF)))
 let s5:=GB s4 a (z.OE (KF (KF (KF UF))))
 let ctx:=GB s5 b (z.OE (KF (KF (KF (KF UF)))))
 have hp:Val ctx z.p (a:=λ _=>Production) (λq=>q.1.1.1.1.1.2):=KF (KF (KF (KF (KF (UF)))))
 have hs:Val ctx z.s (a:=λ _=>ℝ) (λq=>q.1.1.1.1.1.2.dial.s):=by
  apply K1
  · exact Y1 W1 hp
  all_goals rfl
 have hA:Val ctx a (a:=λq=>q.1.1.1.1.1.2.stock.Table) (λq=>q.1.2):=KF (UF)
 have hB:Val ctx b (a:=λq=>q.1.1.1.1.1.2.stock.Table) (λq=>q.2):=UF
 have hx:Val ctx (z.gate a) (a:=λq=>Script.Mark q.1.1.1.1.1.2.script)
   (λq=>.gate q.1.2):=by
  apply K1
  · exact Y1 (Y1 W1 hp) hA
  all_goals rfl
 have ht:Val ctx (z.sT s t) (a:=λq=>Lyric (q.1.1.1.1.1.2.Stereo q.1.1.1.1.1.2.shard))
   (λq=>Lyric.slide q.1.1.1.2 q.1.1.2):=by
  apply K1
  · exact Y1 (Y1 (Y1 W1 hp) (KF (KF (KF (UF))))) (KF (KF (UF)))
  all_goals rfl
 have hv:=z.tT hp ht (w:=w) (KF (KF (KF (KF (UF))))) hs hx hx hA hB hA hA
 exact zzR ctx hv
set_option maxHeartbeats 364000 in
private lemma slide {a b} (ha:z.Valid a) (hb:z.Valid b)
  (s t:z.input.sig.Arr z.padWire z.padWire)
  (h:∀ w,z.input.Good w →
   z.zzQ w s t a b) :
  letI:=z.instWholeHall m
  ((z.hall m).byMap (z.hall m) s).comp (z.play m a) =
   (z.play m b).comp ((z.hall m).byMap (z.hall m) t):=by
 have:=z.instWholeHall m
 apply Chime.slides
 apply z.Yk m ha hb ha ha
 intro w hw
 have hr:=h w hw
 erw [z.zKj m]
 exact z.qwK hr
def post(u:z.Scalar) (a:z.Table):z.Table:=Housing.Stencil.Post z.env z.stock u a
def pre(a:z.Table) (u:z.Scalar):z.Table:=Housing.Stencil.Pre z.env z.stock a u
lemma zgq {a u} (hu:z.Admits u) (ha:z.Valid a) :
  z.play m (z.post u a)=(z.b5 m u).comp (z.play m a):=by
 have hp:z.Valid (z.post u a):=by (revert ha;revert hu;refine (askSt (adB1 (adB1 (adB1 start z.p) u) a) _).use ?_;rintro ⟨⟨⟨_,P⟩,u⟩,a⟩ hu ha);exact ha.post hu
 rw [z.V9 m hu,z.slide m ha hp (z.slot u) (Knobs.id _) ?_]
 · exact (Hom.comp_id _).symm
 intro w hw;(revert hw;revert hp;revert ha;revert hu;refine (askSt (adB1 (adB1 (adB1 (adB1 start z.p) u) a) w) _).use ?_;rintro ⟨⟨⟨⟨_,P⟩,u⟩,a⟩,w⟩ hu ha hp hw)
 exact(P.voice hw).post u a hu ha hp
lemma zgr {a u} (ha:z.Valid a) (hu:z.Admits u) :
  z.play m (z.pre a u)=(z.play m a).comp (z.b5 m u):=by
 have hp:z.Valid (z.pre a u):=by (revert ha;revert hu;refine (askSt (adB1 (adB1 (adB1 start z.p) u) a) _).use ?_;rintro ⟨⟨⟨_,P⟩,u⟩,a⟩ hu ha);exact ha.pre hu
 rw [z.V9 m hu, <- z.slide m hp ha (Knobs.id _) (z.slot u) ?_]
 · exact (Hom.id_comp _).symm
 intro w hw;(revert hw;revert hp;revert ha;revert hu;refine (askSt (adB1 (adB1 (adB1 (adB1 start z.p) u) a) w) _).use ?_;rintro ⟨⟨⟨⟨_,P⟩,u⟩,a⟩,w⟩ hu ha hp hw)
 exact(P.voice hw).pre u a hu ha hp
lemma zgn (a k) :
   (z.channel m k).comp (z.play m a)=(z.play m a).comp (z.channel m k):=by
 by_cases ha:z.Valid a
 · apply z.slide m ha ha (z.lane k) (z.lane k)
   intro w hw;(revert ha hw;refine (askSt (adB1 (adB1 (adB1 (adB1 start z.p) a) k) w) _).use ?_;rintro ⟨⟨⟨⟨_,P⟩,a⟩,k⟩,w⟩ ha hw)
   exact (P.voice hw).lane a k ha
 ·apply Hom.ext;intro xx;simp[z.Vj m ha]
lemma play_missing {a} (ha:z.Valid a)
  (h:Housing.Stencil.Miss z.env z.stock a):z.play m a=0:=by
 have he:=z.slide m ha ha (Knobs.id _) 0 (by
  intro w hw;(revert ha h hw;refine (askSt (adB1 (adB1 (adB1 start z.p) a) w) _).use ?_;rintro ⟨⟨⟨_,P⟩,a⟩,w⟩ ha h hw)
  exact (P.voice hw).missing a ha h)
 change (Hom.id (z.hall m)).comp _=(z.play m a).comp 0 at he
 rw [Hom.id_comp] at he
 rw[he];apply Hom.ext;intro xx;simp
end Casting.Performance
end OAI.NumberTheory.EllipticRank
end
noncomputable section
namespace OAI.NumberTheory
section
open RankCircuits.NSA Pin21
namespace RFS
section
open RankCircuits EC Param Conjectures.Bsd.SeedC03.HeckeWeil.AR Jets
variable[TapeTheory][FlagTheory.{1}]
namespace Activation.Scene
variable{E:Geo}{u:Param}{d:ActData E u}(c:Scene d)
lemma Gq {x} {X:c.Flag} (h:c.S.Exposes c.slot x X)
  {b:d.script.Bop} (hb:∀ σ,Eligible d.n c.l.safe (b σ)):
  c.S.Transport c.slot (λσ=>unwarp (c.S.tape.act (b σ)) x) (unwarp (c.P.act b) X) :=
 h.unwarped (λσ=>(hb σ).rat) (λσ=>(hb σ).act _)
  (c.full.uT hb)
end Scene
end Activation
end
end RFS
end
end NumberTheory
end OAI
end
noncomputable section
alias vT:=HEq.rfl
namespace OAI
namespace NumberTheory
section
open RankCircuits.NSA Pin21
namespace RFS
section
open RankCircuits EC Param Conjectures.Bsd.SeedC03.HeckeWeil.AR Jets
variable[TapeTheory][FlagTheory.{1}]
namespace Activation
namespace Scene
variable{E:Geo}{u:Param}{d:ActData E u}(c:Scene d)
set_option maxRecDepth 4096 in
private lemma zFg {f:d.script.Br->ℝ} {I:Finset d.script.Br}
   (hI:(1 - 1/u.X)*(Nat.card d.script.Br:ℝ)<=I.card)
   (lo:∀ σ∈I,f σ<=(Arch.fog u+1/u.P^(8*A))^2)
   (hi:∀ σ,f σ<=16):
   c.slot.val.width/d.script.g * ∑ σ,f σ <= scale c.q/u.L^(0.1:ℝ):=by
 classical
 rw [Nat.card_eq_fintype_card,d.script.card_br] at hI
 have e:(I.card:ℝ)+(Iᶜ.card:ℝ)=d.script.g:=by
   rw [← Nat.cast_add,Finset.card_add_card_compl,d.script.card_br]
 have h:(I.card:ℝ)<=d.script.g:=e ▸ YZ (by positivity)
 have k:(Iᶜ.card:ℝ)<=1/u.X*d.script.g:=by linarith
 rw [← Finset.sum_add_sum_compl I]
 refine (MX
   (CZ (dci lo) (dci (λσ _=>hi σ)))
   (HK c.slot.val.width_pos.le d.script.g_pos.le)).trans ?_
 rw [Finset.sum_const,Finset.sum_const,nsmul_eq_mul,nsmul_eq_mul]
 change (actSlot c.q).width/_*_<=_
 refine (MX
   (CZ (GX h (KU _))
     (GX k (by norm_num:(0:ℝ)<=16)))
   (HK (actSlot c.q).width_pos.le d.script.g_pos.le)).trans ?_
 rw [WU (1/u.X) _,AK d.script.g, <- MV, <- AK,
   div_mul_cancel₀ _ d.script.g_pos.ne',actSlot_width]
 (have sq:=scale_pos c.q;have hl:=u.L_pos;have hp:=u.P_pos;have hx:=u.X_pos
  have hf:Arch.fog u<=1:=(div_le_one (by positivity)).mpr (Real.one_le_rpow u.L0 (by norm_num))
  have h0:0<=Arch.fog u:=by unfold Arch.fog;positivity
  have t:4*(1/u.X)<=Arch.fog u:=by
    refine (MX (one_div_le_one_div_of_le hl u.LX) (by norm_num:(0:ℝ)<=4)).trans ?_
    simpa only [Real.rpow_one,Arch.fog] using u.slackDivL XZ 1 (1/10) 4 (by norm_num) (by norm_num)
  have p0:0<=1/u.P^(8*A):=by positivity
  have k:=one_div_le_one_div_of_le hx (u.XP.trans (le_self_pow₀ u.P0 (by norm_num [A]:8*A≠0)))
  have a:(Arch.fog u+1/u.P^(8*A))^2<=4*Arch.fog u:=by nlinarith only [t,h0,hf,p0,k]
  rw [←mul_one_div (scale c.q), <- show Arch.fog u=1/u.L^(0.1:ℝ) by rw [Arch.fog,show (1/10:ℝ)=0.1 by norm_num]]
  linarith only[MX a sq.le,MX t sq.le,TZ sq.le h0])
variable {c} {w:Workshop d (scale c.q)} {J:ArchKit d.arena}
 {y z:F c.S.tape.Cut}
private lemma ends
   (p:Arch.Seed c.S.tape c.S.raw J w c.l y) (hm:c.S.tape.Calibrated c.S.raw)
   (Y:c.Flag) (h:c.S.Exposes c.slot (clip y (-C0) C0) Y):
   c.JY w J Y:=by
 intro s b G I hI hb k
 rw [(Gq c h hb).dist_sq_eq (c.Fq h G)]
 refine zFg c hI (λσ hσ => ?_) (λσ => ?_)
 · obtain ⟨_,a,e⟩:=k σ hσ
   exact pow_le_pow_left₀ dist_nonneg (p.endpoint hm a e) _
 · rw [warp_clip,unwarp_clip,show (16:ℝ)=(2+2)^2 by norm_num]
   refine pow_le_pow_left₀ dist_nonneg ((dist_clip_le ..).trans ((dist_triangle _ 0 _).trans ?_)) _
   rw [dist_comm 0, <- size, <- size,size_unwarp,size_warp]
   exact CZ p.size_Y p.size_Y
set_option maxRecDepth 4096 in
private lemma paths {N:ℕ} [NeZero N] (fine:u.P^(100*A)<=N)
  (p:Arch.Prepared c.S.tape c.S.raw J w c.l N y z)
  (X:c.Flag) (h:c.S.Exposes c.slot p.Z3 X):
  c.KY w J X:=by
 intro s b b' k
 have hb (σ):Eligible d.n c.l.safe (b σ):=by
  obtain ⟨f,h₀,_,a,_⟩:=(k σ).via
  rw [← h₀]
  exact (a 0).1
 rw [(Gq c h hb).gap_eq
  (Gq c h λσ=>(k σ).finalEligible)]
 exact(c.Oo (λσ=>p.path fine (k σ))).trans (by (have:=u.P_pos;have:=(scale_pos c.q);field_simp;linarith))
end Activation.Scene
open Activation.Scene
lemma zi8 [PriceTheory] [ArchTheory]:PrimerTheory where
 primer c w J N _ fine T low:=by
  have cal:=c.S.calibrated T.tensor
  obtain ⟨_,_,p⟩:=ArchTheory.prepare c.S.tape c.S.raw J w c.l N cal fine
  exact mount p T low (ends p.toSeed cal) (paths fine p)
end
end RFS
end
end OAI.NumberTheory
end
noncomputable section
open OAI.NumberTheory.RankCircuits renaming HX.Hom-> WD,NSA.fixed-> ND,NSA.Legal-> LD,NSA.Scale-> TD
namespace OAI.NumberTheory.EllipticRank
namespace Casting.Performance
open RankCircuits.NSA.Pin21 RankCircuits NSA Growth Gate Gems Arrow HX Obj
variable(z:Performance)[z.Airy](m:FQ.Mill z.input)
abbrev Key:=Housing.Action.Key z.env z.stock
def concert:Housing.Action z.env z.stock (z.hall m):={
 scalar:=z.b5 m
 gate:=z.play m
 legal_scalar:=z.qOi m
 legal_gate:=z.legal_play m
 identity:=z.qkL m
 mul:=z.qkO m
 scalarAdd:=λ{a b} ha hb h=>z.qkJ m ha hb (by (revert h;refine (askSt (adB1 (adB1 (adB1 start z.p) a) b) _).use ?_;rintro ⟨⟨⟨_,P⟩,a⟩,b⟩ h);exact h)
 gateAdd:=λ{a b} ha hb h=>z.zgt m ha hb (by (revert h;refine (askSt (adB1 (adB1 (adB1 start z.p) a) b) _).use ?_;rintro ⟨⟨⟨_,P⟩,a⟩,b⟩ h);exact h)
 post:=z.zgq m
 pre:=z.zgr m
 missing:=z.play_missing m
 square:=z.zgs m
}
abbrev strike:=(z.concert m).atKey
lemma zEv (k:z.Key) (a):
   (z.channel m a).comp (z.strike m k)=(z.strike m k).comp (z.channel m a) :=
 match k with
 | .inl u=>z.button_lane m u a
 | .inr t=>z.zgn m t a
lemma zEu (k:z.Key) {u} (sharp:z.Sharp u):
   let X:=z.line m (z.mask u)
   ((z.strike m k).prod (z.strike m k)).image X<=X :=
 match k with
 | .inl s=>z.qkN m s sharp
 | .inr t=>z.zgm m t sharp
private lemma Gr (i):
  m.ht ((z.hall m).byMap (z.hall m) i).graph.zone=0:=by
 apply (m.ht_isWeight.nonneg _).antisymm'
 exact(Hom.weight_byMap i m.ht_isWeight).trans_eq (z.qIC m)
lemma qII (k:z.Key):
   m.ht (z.strike m k).graph.zone=0:=by
 cases k with
 | inl u =>
   change m.ht (z.b5 m u).graph.zone=0
   unfold b5;split
   · exact z.Gr m _
   · exact z.Gr m 0
 | inr a =>
   change m.ht (z.play m a).graph.zone=0
   by_cases ha:z.Valid a
   · rw [z.oG m ha]
     apply (m.ht_isWeight.nonneg _).antisymm'
     change m.ht (z.MC m _)<=0
     have:=z.qID m (z.gate a)
     erw [z.cost_gate a] at this
     exact Scale.R.le_iff.mpr this
   · rw [z.Vj m ha]
     exact z.Gr m 0
private lemma zoC (i j k):
  ((z.returnTo m i).comp (z.solo m j)).Links (z.strike m k) (z.strike m k):=by
 obtain ⟨a,e⟩:=z.zjN i j
 unfold returnTo solo;erw [← byMap_comp, <- e]
 exact z.zEv m k a
lemma zDo:
  (z.concert m).Stable (z.returnTo m 0).range:=by
 intro k
 rw [G6]
 intro x hx
 obtain ⟨x,rfl⟩:=Hom.mem_range.mp hx
 rw [Hom.mem_range]
 have h:=(z.zoC m 0 0 k).app (z.returnTo m 0 x)
 simp only [Hom.comp_apply,JX] at h
 exact⟨_,h⟩
def KK:Housing.Action z.env z.stock (z.booth m) :=
 (z.concert m).pullback _ (z.NW m 0) (z.zDo m)
abbrev act:=(z.KK m).atKey
private lemma qSr (k):
  (z.returnTo m 0).Links (z.act m k) (z.strike m k):=by
 unfold Hom.Links
 apply Hom.ext;intro x
 simpa only[Hom.comp_apply,act,KK] using(z.concert m).apply_pullback _ (z.NW m 0) (z.zDo m) k x
lemma link_pick (i k):
  (z.solo m i).Links (z.strike m k) (z.act m k) :=
 (z.qSr m k).of_comp_mono (z.NW m 0) (z.zoC m 0 i k)
private lemma zzh {X:m.C.Obj} (f:(WD (z.booth m) X)) (i):
 (f.comp (z.solo m i)).comp (z.returnTo m i)=f:=by apply Hom.ext;intro xx;simp only[Hom.comp_apply,JX]
private lemma qSa {G:TD} {kx:HX.Sig G} {C:HX G kx}
  (X Y:C.Obj) [X.Whole] [Y.Whole]
  (u:kx.Arr X.wire Y.wire) (v:kx.Arr Y.wire X.wire) (f:kx.Arr Y.wire Y.wire)
  (a:WD X X) (b:WD Y Y)
  (hv:(Y.byMap X v).Links b a) (hm:(Y.byMap X v).Injective)
  (hr:((Y.byMap Y f).comp (X.byMap Y u)).comp (Y.byMap X v)=Y.byMap Y f)
  (h:(X.byMap X (v.comp (f.comp u))).Links a a):
  (Y.byMap Y f).Links b b:=by
 rw [byMap_comp X Y X,byMap_comp X Y Y] at h
 have hh:=(hv.of_comp_mono hm h).comp hv
 rw [hr] at hh
 exact hh
set_option maxHeartbeats 548000 in
lemma link_strut (M k):
  ((z.booth m).byMap (z.booth m) (z.strut M)).Links (z.act m k) (z.act m k):=by
 obtain ⟨a,e⟩:=z.qje 0 0 M
 have h:=z.zEv m k a
 unfold channel at h
 erw [e] at h
 exact qSa (z.hall m) (z.booth m) (z.pick 0) (z.poke 0) (z.strut M)
  (z.strike m k) (z.act m k) (z.qSr m k) (z.NW m 0)
  (z.zzh m _ 0) h
lemma qIy (k):m.ht (z.act m k).graph.zone=0 :=
 UJ
  (((z.link_pick m 0 k).weight_epi (z.zA1 m _) m.ht_isWeight).trans_eq (z.qII m k))
  (m.ht_isWeight.nonneg _)
lemma zox {a tol} (h:z.Ready tol a) (nn:0<=tol) (mod:z.G.Mod tol):
  ((z.KK m).gate a).ker.dim<=z.G.res tol*(z.booth m).dim:=by
 have l:=Hom.Links.many_pi z.Pad (λi=>z.link_pick m i (.inr a)) (hf:=z.qQm m)
 have e:=l.kernel (z.zA9 m)
 rw [Hom.kernel_many,card_pad] at e
 change (z.play m a).ker.dim=_*((z.KK m).gate a).ker.dim at e
 apply le_of_mul_le_mul_right _ z.zbZ
 rw [WU _ (z.G.res _), <- e,AK,WU _ (z.G.res _),quT]
 exact z.zgk m h nn mod
end Performance
namespace Playhouse
open RankCircuits.NSA.Pin21 RankCircuits NSA Growth Performance Arrow Square HX Obj
variable(z:Playhouse)(v:View)(r:Rack)
abbrev box:=(z.I0 v).booth (z.fuel v).toMill
abbrev tower:=(HX.Obj.pi (λ _:T0=>z.box v))
abbrev home:(z.gauge v).C.Obj where
 wire:=z.wire v r
 num:=match r with
   | .solo=>(z.box v).num
   | .big=>(z.tower v).num
 den:=match r with
   | .solo=>(z.box v).den
   | .big=>(z.tower v).den
 le:=by cases r;exact(z.box v).le;exact(z.tower v).le
instance:
  @Whole (no_index v.level) (no_index (z.input v).sig) (no_index (z.gauge v).C) (z.box v) :=
 instWholeBooth ..
instance:
  @Whole (no_index v.level) (no_index (z.input v).sig) (no_index (z.gauge v).C) (z.home v r):=by
 cases r
 · exact inferInstanceAs (z.box v).Whole
 ·exact inferInstanceAs (z.tower v).Whole
example:(z.home v r).Whole:=inferInstance
example:(z.home .mid .solo).Whole:=(show ∀ v r,(z.home v r).Whole from λv r=>inferInstance) .mid .solo
example:(z.box .high).Whole:=(show ∀ v,(z.box v).Whole from λv=>inferInstance) .high
private lemma qQE:LD (λ _:T0=>z.box v) :=
 λ _=>A4 λJ _ _ _=>C4 (z.box v) J
abbrev PK:=(z.home v r).num
lemma Rm (U:(z.gauge v).C.Zone (z.wire v r)):
 U<=z.PK v r:=Whole.le (z.home v r) U
lemma qIH:
   letI:(z.raw v).G.Light (z.raw v).primes:=(z.raw v).g_small
   (z.gauge v).ht (z.PK v r)=0:=by
 have:=(z.raw v).g_small
 have h:(z.gauge v).ht (z.box v).num=0 :=
   (z.I0 v).qIA (z.fuel v).toMill
 cases r
 · exact h
 · change (z.gauge v).ht (z.tower v).num=0
   rw [pi_num (z.qQE v),(z.gauge v).ht_isWeight.pi (λ _:T0=>(z.box v).num) (hW:=PW _) (hU:=PW _)]
   rw[dbg,h,mul_zero]
end EllipticRank.Casting.Playhouse
namespace RankCircuits.Square
open RankCircuits.NSA.Pin21 NSA HX Obj
structure Jam (z:Plates true) (g:GridAction z.toSheets) where
 op {x}:z.Width x->(WD (z.V x) (z.V x))
 legal_op:LD (@op)
 clean {x} (hx:z.Width x):z.height (op hx).graph.zone=0
 strut {x y M} (hx:z.Width x) (hy:z.Width y)
  (h:Descends (z.V x) (z.V y) (g.strut M)):
  h.hom.Links (op hx) (op hy)
 ev {s x} (hs:z.Live s\/z.Extra s) (hx:z.Width x) (hy:z.Width s.mu):
  (z.ev s x).Links (op hx) (op hy)
 br {s A} (hs:z.Live s) (ha:z.CheapB A):
  (z.br s A).Links (op hs.mu) (op hs.mu)
namespace Jam
variable{z:Plates true}{g:GridAction z.toSheets}(j:Jam z g)
abbrev first:(WD (z.V 1) (z.V 1)):=j.op ⟨XZ,z.d.mod_one⟩
lemma qSQ {s x} (hs:z.Live s) (hx:z.Width x):
  (z.ev s x).Links (j.op hx) (j.op hs.mu) :=
 j.ev (.inl hs) hx _
lemma vx [SectionPage z] {x y A} (h:z.Pass x y A):
  (z.vx x y A).Links (j.op h.left) (j.op h.right):=by
 have d:=z.vx_desc h
 rw [← g.strut_table h.ok] at d
 obtain ⟨p,e⟩:=d
 rw [e]
 exact j.strut _ _ p
end RankCircuits.Square.Jam
namespace EllipticRank.Casting.Playhouse
open RankCircuits.NSA.Pin21 RankCircuits NSA Growth Performance Arrow Square HX Obj
variable(z:Playhouse)(v:View)(r:Rack)
def band:Housing.Action (z.I0 v).env (z.I0 v).stock (z.home v r) :=
 let a:=(z.I0 v).KK (z.fuel v).toMill
 match r with
 | .solo=>a
 | .big=>a.many T0
abbrev beat:=(z.band v r).atKey
abbrev U9:=(z.I0 v).act (z.fuel v).toMill
lemma UZ (k):z.beat v .big k=Hom.many T0 (z.U9 v k) :=
 Housing.Action.atKey_many ((z.I0 v).KK (z.fuel v).toMill) T0 k
lemma qIz (k):
   letI:(z.raw v).G.Light (z.raw v).primes:=(z.raw v).g_small
   (z.gauge v).ht (z.beat v r k).graph.zone=0:=by
 have:=(z.raw v).g_small
 have h:(z.gauge v).ht (z.U9 v k).graph.zone=0 :=
   (z.I0 v).qIy (z.fuel v).toMill k
 cases r
 · exact h
 · rw [UZ]
   exact Hom.weight_many T0 (z.U9 v k) (z.gauge v).ht_isWeight h
lemma qhN {a tol} (h:(z.I0 v).Ready tol a) (nn:0<=tol)
   (mod:v.level.Mod tol):
   (z.beat v r (.inr a)).ker.dim<=v.level.res tol*(z.home v r).dim:=by
 have k:(z.U9 v (.inr a)).ker.dim<=v.level.res tol*(z.box v).dim :=
   (z.I0 v).zox (z.fuel v).toMill h nn mod
 cases r
 · exact k
 · rw [UZ]
   change (Hom.many T0 _).ker.dim<=v.level.res tol*(z.tower v).dim
   rw [Hom.kernel_many,HX.Obj.dim_pi (λ _:T0=>z.box v) (z.qQE v),dbg,
    mul_left_comm (v.level.res tol)]
   apply MX k
   change 0<=v.level.res (hcard T0)
   simp only [T0,ZW,ScaleSeq.EjN_cast]
   have d:v.level.Mod (ScaleSeq.Ej 12) :=
    X3 (show (ScaleSeq.EjS 12).Mod (ScaleSeq.Ej 12) from (ScaleSeq.EjS_cmp _).2)
     ((CX (show 12<17 by decide)).le.trans v.range.1)
   simpa only[db7] using v.level.mod_zero.resLe d (castEj_pos 12).le
lemma qhO (k M):
   ((z.home v r).byMap (z.home v r) (z.bank v r M)).Links (z.beat v r k) (z.beat v r k):=by
 have h:((z.box v).byMap (z.box v) (z.strut v M)).Links (z.U9 v k) (z.U9 v k) :=
   (z.I0 v).link_strut (z.fuel v).toMill (z.beam v M) k
 cases r
 · exact h
 · rw [UZ]
   change ((z.tower v).byMap (z.tower v) (Knobs.block λ _=>z.strut v M)).Links _ _
   erw [Hom.byMap_many (X:=z.box v) (Y:=z.box v) T0 (z.strut v M)]
   exact h.many_maps T0
private lemma forward {G:TD} {kx:HX.Sig G} {C:HX G kx}
  {X Y:C.Obj} [X.Whole] [Y.Whole] {a:(WD X X)} {b:(WD Y Y)}
  {r} (h:(X.byMap Y r).Links a b) (U:X.Sub) (ha:a.image U<=U)
  (V:Y.Sub) (hv:V.zone=U.zone.image r):
  b.image V<=V:=by
 have:V=(X.byMap Y r).image U:=by
  apply Sub.zone_inj.mp
  rw [hv,zone_byMap_image]
 rw [this]
 exact h.image ha
lemma qLB {u} (hu:(z.I0 v).Sharp u) (k)
  (U:((HX.Obj.prod (z.box v) (z.box v))).Sub) (h:U.zone=z.pins v u):
  ((z.U9 v k).prod (z.U9 v k)).image U<=U:=by
 letI:=(z.I0 v).instWholeHall (z.fuel v).toMill
 have q:=(z.I0 v).link_pick (z.fuel v).toMill 0 k
 have e:=q.prod q
 unfold Performance.solo at e
 erw [← Hom.byMap_prod] at e
 exact forward e _ ((z.I0 v).zEu _ k hu) U h
private lemma qDL {G:TD} {kx:HX.Sig G} {C:HX G kx}
  {X Y:C.Obj} [X.Whole] [Y.Whole] (a:(WD X X)) (b:(WD Y Y)):
  (((HX.Obj.prod X Y)).byMap X (Knobs.fst ..)).Links (a.prod b) a:=by
 have:((HX.Obj.prod X Y)).byMap X (Knobs.fst ..)=Hom.fst X Y:=by
  apply Hom.ext;intro x;apply El.raw_inj.mp;simp
 rw[this];unfold Hom.Links;apply Hom.ext;intro x;simp
lemma qLA {u} (hu:(z.I0 v).Sharp u) (k)
  (V:(z.box v).Sub) (h:V.zone=z.pin v u):
  (z.U9 v k).image V<=V :=
 forward (qDL (z.U9 v k) (z.U9 v k))
  (((HX.Obj.prod (z.box v) (z.box v))).subzone (z.pins v u))
  (z.qLB v hu k _ rfl) V h
end Playhouse
namespace Showpiece
open RankCircuits.NSA.Pin21 RankCircuits NSA Growth Performance Arrow Square HX Obj
variable{z:Playhouse}(b:Showpiece z)(v:View)
abbrev pit(x:(ND ℝ)):(z.box v).Sub:=(z.box v).subzone ((b.plates v .solo).v x)
lemma qPM:LD (b.pit v):=by
 refine T4 λP x hx => ?_
 exact B1 (B1 (B1 (HX.Obj.legal_subzone P) (C4 (z.box v) P))
  (E5 _)) ((b.plates v .solo).legal_v.map hx)
abbrev WB (z:Playhouse) (v:View):
  Housing.Action (z.I0 v).env (z.I0 v).stock (z.box v) :=
 z.band v .solo
namespace Signed
variable{b}{t:Souvenirs z}(s:b.Signed t)
include s
lemma stable {x} (hx:(z.raw v).Width x):
  (WB z v).Stable (b.pit v x) :=
 λk=>z.qLA v (s.sharp v hx) k _ (s.solo v hx)
def session {x} (hx:(z.raw v).Width x):
  Housing.Action (z.I0 v).env (z.I0 v).stock ((b.plates v .solo).V x) :=
 (WB z v).sub (b.pit v x) (s.stable v hx)
lemma spark {x} (hx:(z.raw v).Width x)
  {a tol} (h:(z.I0 v).Ready tol a) (nn:0<=tol) (mod:v.level.Mod tol):
  ((s.session v hx).gate a).ker.dim<=v.level.res tol*(z.box v).dim :=
 ((WB z v).ker_sub_le (b.pit v x) (.inr a) (s.stable v hx)).trans
  (z.qhN v .solo h nn mod)
variable(k:(z.I0 v).Key)
abbrev op{x} (hx:(z.raw v).Width x):=(s.session v hx).atKey k
lemma legal_op:LD (λx hx=>s.op v k (x:=x) hx):=by
 change LD (λx hx=>(WB z v).atSub (b.pit v x) k (s.stable v hx))
 suffices ∀ f:(U:(z.box v).Sub)->(WB z v).Stable U->((WD U.obj U.obj)),
   LD f->LD (λx hx=>f (b.pit v x) (s.stable v hx)) from
  this (λU e=>(WB z v).atSub U k e) ((WB z v).legal_atSub k)
 intro f h
 refine T4 λP x hx => ?_
 refine A4 λQ r _ _ => ?_
 exact(h.map ((b.qPM v).map (hx.reindex r))).app (E5 _)
lemma links {x y} (hx:(z.raw v).Width x) (hy:(z.raw v).Width y)
  (f:(WD ((b.plates v .solo).V x) ((b.plates v .solo).V y)))
  {u} (hu:(z.I0 v).Sharp u) (e:f.graph.zone=z.pins v u):
  f.Links (s.op v k hx) (s.op v k hy):=by
 refine (WB z v).links_of_billboard (b.pit v x) (b.pit v y) k
  (s.stable v hx) (s.stable v hy) f ?_
 apply z.qLB v hu k
 exact(Hom.zone_billboard (U:=b.pit v x) (V:=b.pit v y) f).trans e
def jam:Jam (b.plates v .solo) (b.grid v .solo) where
 op:=s.op v k
 legal_op:=s.legal_op v k
 clean {x} hx:=by
  have:=(z.raw v).g_small
  exact (WB z v).sub_weight (b.pit v x) k (s.stable v hx)
   (z.gauge v).ht_isWeight (z.qIz v .solo k) ((b.plates v .solo).ht_v x)
 strut {x y M} hx hy d :=
  (WB z v).links_of_map (b.pit v x) (b.pit v y) k
   (s.stable v hx) (s.stable v hy) d (z.qhO v .solo k M)
 ev hs hx hy :=
  s.links v k hx hy _ (s.ev v hs hx).sharp (s.ev v hs hx).solo
 br hs ha :=
  s.links v k hs.mu hs.mu _ (s.br v hs ha).sharp (s.br v hs ha).solo
end Signed
lemma double {plain} (a:Plates plain) [SectionPage a] {x} (hx:a.Width x):
  (Hom.id (a.V x)+Hom.id (a.V x)).Injective:=by
 have e:a.natMat 2=1+1:=by
  (refine (askWire (adB1 (adB1 start a.L) a.k) _).use ?_;rintro ⟨⟨_,L⟩,K⟩)
  norm_num;simp [two_smul]
 rw [← a.vx_one hx, <- a.vx_add hx.diag hx.diag, <- e]
 apply a.vx_nat_inj hx hx (by (refine (askWire start _).use ?_;intro);exact (show (0:ℕ)<2 by decide))
 unfold Params.logSize
 rw [show ((2:(ND ℕ)):(ND ℝ))=2 by simp]
 have l:=LY ScaleSeq.hlog_two.2 a.on_n.1.le
 have k:Grow a.sharp.v 1 ((a.T:Hy ℝ)^4):=by simpa using a.bounds.1.grow.pow 4
 have q:=(k.trans_much a.on_n.2).invTiny
 rw [one_div] at l
 exact(C5 q).le.balance (by linarith only[l])
open ScaleSeq
namespace Signed
variable{b}{t:Souvenirs z}(s:b.Signed t)
abbrev vV:=s.session .high (x:=1) ⟨XZ,(z.raw .high).d.mod_one⟩
lemma start {a} (h:(z.I0 .high).Ready (Ej 20)⁻¹ a):
  (EjS 8).Tiny (s.vV.gate a).ker.dim.val:=by
 have lo:EjS 8<=EjS 50:=(CX (show 8<50 by decide)).le
 have md:(EjS 50).Mod (Ej 20)⁻¹ :=
  (H9 (show 1<=Ej 20 from one_le_two.trans (dcC _))).invBound
 have h₁:=s.spark .high (x:=1) ⟨XZ,(z.raw .high).d.mod_one⟩ h
  (inv_nonneg.mpr (castEj_pos 20).le) md
 rw [(z.I0 .high).qul] at h₁
 let W:=(z.I0 .high).width
 have w:W<=(StageSize.rolls:Hy ℝ):=z.width
 have c:1<=W:=(z.I0 .high).quS.2.1
 have e:(StageSize.rolls:Hy ℝ)<=Ej 8:=by
  have d:=Q_strictMono.monotone (show 500000000<=510000000 by decide)
  rw [← Ej_zero] at d
  exact d.trans (dd9 8).1
 have sm:(EjS 8).Mod W:=C1
  (show (EjS 8).Mod (Ej 8) from (HQ _).2) (zero_le_one.trans c) (w.trans e)
 have t:Much (EjS 8).v 1 (Ej 20) :=
  (Ej_gap (show 8<20 by decide)).shrink (HQ 8).1
 have tiny:=(C5 (t.invTiny.mul_bounded sm))
 rw [← L3 md (sm.mono lo)] at h₁
 have h₂:=((Scale.R.le_iff.mp h₁).shrink (Scale.le_def.mp lo)).trans
  ((A1 (md.mul (sm.mono lo))).symm.le.shrink (Scale.le_def.mp lo))
 have p:=(Scale.R.le_iff.mp (s.vV.gate a).ker.dim_nonneg).shrink (Scale.le_def.mp lo)
 have h₃:AlmostEq (EjS 8).v (s.vV.gate a).ker.dim.val 0 :=
  (h₂.trans tiny.le).antisymm p
 simpa only[Scale.Tiny,AlmostEq,sub_zero] using h₃
end Casting.Showpiece.Signed
end OAI.NumberTheory.EllipticRank
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank
namespace Casting.Showpiece
open RankCircuits.NSA.Pin21 RankCircuits NSA Growth Performance Arrow Square HX Obj
variable{z:Playhouse}(b:Showpiece z)(v:View)
open Flux ScaleSeq
lemma Premiere.setup {b:Showpiece z} (p:b.Premiere)
   (a:Request (z.fuel .high).toMill)
   (e:(b.plates .high .solo).V 1=a.V)
   (h:∀ j:Jam (b.plates .high .solo) (b.grid .high .solo),
     a.Good (e ▸ (j.first))):
   Nonempty a.Setup:=by
 cases a with
 | mk V =>
   change _=V at e
   subst V
   obtain ⟨t,s⟩:=p.souvenirs
   exact ⟨{
     e:=(z.I0 .high).env
     S:=(z.I0 .high).stock
     tolInv:=Ej 20
     veto:=p.veto
     action:=s.vV
     good_scalar:=λc _=>h (s.jam .high (.inl c))
     good_gate:=λg _=>h (s.jam .high (.inr g))
     activate:=λg _ h=>s.start (a:=g) (by (revert h;refine (askWire (ad (ad (ad start z.p) (Ej 20)) g) _).use ?_;rintro ⟨⟨⟨_,P⟩,n⟩,g⟩ h);exact h)
     double:=double (b.plates .high .solo) ⟨XZ,(b.plates .high .solo).d.mod_one⟩
   }⟩
end OAI.NumberTheory.EllipticRank.Casting.Showpiece
end
noncomputable section
section
open OAI.NumberTheory.RankCircuits.NSA
alias daa:=Pin21.here
alias dar:=Pin21.adB1
alias daJ:=Scale.R.val_le
alias daN:=HFinset.card
alias daX:=Scale.sum
alias daZ:=Pin21.askWire
alias da9:=Pin21.ask
alias dbp:=Pin21.askSt
alias dbA:=Pin21.pred
alias dbC:=Scale.Mod
alias dbI:=Scale.R.le_iff
alias dcb:=Oracle.Eye
alias dcc:=Scale.le_def
alias dcl:=Pin21.askAt
alias dcE:=Pin21.ad
alias dcM:=HasSt.ofReal
alias dda:=Pin21.adLand
alias ddh:=Oracle.Read
alias ddP:=Scale.res_std
alias ddR:=Scale.sum_sub
alias deA:=Scale.R.eq_iff
end
section
open OAI.NumberTheory.RankCircuits
alias dag:=NSA.Legal
alias dan:=Growth.AlmostLE
alias daz:=Square.Params.Land.Holds
alias daD:=Growth.AlmostEq
alias daH:=NSA.IsInternal
alias daO:=XTR.Lab.Ray.Near
alias dba:=NSA.hcard
alias dbh:=NSA.isInternal_const
alias dbv:=HX.Zone.image_comp
alias dbN:=HX.Obj.Stage.Eval.pair
alias dbQ:=HX.Obj.Stage.Eval.const
alias dbV:=NSA.HFinite
alias dcq:=XTR.Lab.Ray.stat_pair
alias dcr:=NSA.Testable
alias dcx:=HX.Zone.image_id
alias dcF:=NSA.isInternal_arr
alias dcN:=XTR.Lab.Room.fixedCut
alias dcP:=HX.Zone.image_le_iff
alias dcQ:=NSA.HMatrix
alias dcU:=XTR.Lab.eval_stat
alias dcV:=Square.Settings.on_sharp
alias dcX:=NSA.ProdObj
alias dc3:=Growth.Grow
alias dc4:=HX.Obj.Stage.Eval.rescore
alias ddb:=Growth.Much
alias ddk:=NSA.hval
alias ddm:=Tropic.Step.sign_cover
alias ddo:=XTR.Player.card_fin_cast
alias ddp:=HX.Zone.dim_eq_zero
alias ddq:=HX.Obj.Sector.envelope_le_iff
alias ddA:=NSA.isnd
alias ddJ:=HX.Obj.Sub.eq_of_le_of_dim_ge
alias ddN:=XTR.Lab.Stat.mul
alias ddS:=HX.Hom.actZ_natural
alias ddT:=HX.Zone.mem_whereIn
alias dd0:=NSA.first_internal
alias dd7:=HX.Zone.le_iff
alias dd8:=HX.Hom.Bijective.of_comp_inner
alias dej:=XTR.Player.card_prod_cast
alias deo:=XTR.Lab.Ray.stat_energy
alias deq:=XTR.Lab.Cut.stat_dim
alias des:=HX.act_pair
alias dex:=Tropic.Op.leSub
alias deD:=ScaleSeq.EjN_cast
alias deE:=HX.Obj.Sector.totalLeak_sup
end
section
open OAI.NumberTheory.EllipticRank
alias das:=Low.Sends.atHigh
alias dbi:=Low.Rules.map_eq
alias db0:=Low.topSmall
alias dcv:=Low.Portal.Maps.ker
alias dcA:=Low.Portal.Maps.range
alias dcH:=Low.Portal.top
alias dcI:=Low.Portal.Maps.preimage
alias dcY:=Low.Rules.sub_le
alias dc0:=Low.Film.byFrame
alias dc2:=Low.Portal.Matches.dim
alias dds:=Low.Rules.span_eq
alias ddD:=FQ.Input.valid_blind
alias dee:=Low.Film.frame_prod
alias deJ:=Press.Stage.Sound.prod
end
alias dav:=Fintype.ofFinite
alias da4:=le_trans
alias dbt:=sub_nonneg
alias dcD:=OAI.NumberTheory.RFS.RC.Cold.Link.map_comp
alias dcK:=Finset.mem_univ
alias dc1:=OAI.NumberTheory.RankCircuits.HPrime
alias ddB:=OAI.NumberTheory.RFS.RC.Heat.Link.map_comp
alias ddF:=Nat.cast_zero
alias ddL:=OAI.NumberTheory.RFS.Tower.Hom.comp_apply
alias deb:=Finset.sum_sub_distrib
alias dei:=le_refl
alias dew:=Finset.mul_sum
alias dez:=OAI.NumberTheory.RFS.Square.Current.pow_pos
alias YH:=daa
alias FH:=dbN
alias CH:=dcU
alias NH:=ddN
alias HH:=das
alias EH:=dbi
alias JB:=dcH
namespace OAI.NumberTheory
section
open RankCircuits.NSA Pin21
section
open RankCircuits EC NSA Pas NumberField
namespace RFS
variable{E:Geo}{u:Param}
namespace ActData
variable(D:ActData E u)
abbrev View:=InfinitePlace D.K
instance:IsTotallyComplex D.K where
 isComplex v:=by
  rw [← InfinitePlace.not_isReal_iff_isComplex]
  intro h
  obtain ⟨i,hi⟩:=D.arena.imag
  replace hi:=HY (InfinitePlace.embedding_of_isReal h) hi
  rw [map_pow,map_neg,map_one] at hi
  exact(KU _ |>.trans_eq hi).not_gt (by norm_num)
instance:IsTotallyComplex D.script.K :=
 inferInstanceAs (IsTotallyComplex D.K)
local instance:Countable D.K:=(Module.finBasis ℚ D.K).equivFun.injective.countable
def Ed (v:D.View):AutC :=
 (extend_pair D.K.val.toRingHom v.embedding).choose
def lens(v:D.View):Pt ≃+ Pt:=E.auto (D.Ed v)
lemma qzr (v:D.View) (z:D.K):D.Ed v z=v.embedding z :=
 (extend_pair D.K.val.toRingHom v.embedding).choose_spec z
end ActData
namespace Jets
open Classical
lemma Localizes.inflate {K:Amb} {S A:Type} [Fintype S] [Fintype A] [Nonempty S]
   {d:ℕ} {point:A->Grid d} {t:Pt} {ε τ R:ℝ} {M:Matrix A A K}
   (h:Localizes E u point t ε τ R M) (p:Port S A):
   Localizes E u (point ∘ p.get) t ε τ R (p.infM M):=by
 intro e
 obtain ⟨s,r,hs,hs₁,hs₂,F,hr,hb⟩:=h e
 refine ⟨s,r,hs,hs₁,hs₂,p.infM F,?_,λx y => ?_⟩
 · have:Nonempty A:=(inferInstance:Nonempty S).map p.get
   apply le_of_mul_le_mul_right _ (show 0<(Nat.card A:ℝ) by exact_mod_cast Nat.card_pos)
   rw [← Nat.cast_mul,p.rank_infM,Nat.cast_mul,mul_right_comm ε,
    Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
   gcongr
 · by_cases hc:p.Fiber x y
   · simpa [Port.infM,Port.vary,hc] using hb (p.get x) (p.get y)
   ·simp[Port.infM,Port.vary,hc,Real.exp_nonneg]
end Jets
end RFS
end
end
end OAI.NumberTheory
end
noncomputable section
open OAI.NumberTheory.EllipticRank.Forge(qh3 qh4 qh5 qh6)
open OAI.NumberTheory.RankCircuits renaming NSA.Legal-> lL,NSA.Obj-> oI,NSA.Pin21.adB1-> aB,NSA.Pin21.ask-> aA,NSA.Pin21.askWire-> aW,NSA.Pin21.extend-> pT,NSA.Pin21.prev-> pR,NSA.Pin21.start-> pS,NSA.Rep-> rR,NSA.fixed-> nF
namespace OAI.NumberTheory.EllipticRank.Casting
open RankCircuits.NSA.Pin21
open RankCircuits.Growth RankCircuits.Tropic Steps RankCircuits Square NSA Growth HX ScaleSeq
open scoped Performance
namespace Showpiece
variable{z:Playhouse}(b:Showpiece z)(v:View)(r:Rack)
lemma jH(x):(b.plates v r).restrict (z.PK v r) x=⊤ := by
 rw[<-Obj.Sub.zone_inj,Obj.Sub.zone_top];let X:=(b.plates v r).V x;change z.PK v r⊓X.num⊔X.den=X.num;rw[inf_eq_right.mpr (z.Rm ..),sup_eq_left.mpr X.le]
lemma zFQ:Sync (b.plates v r) (z.PK v r) where
 ht:=z.qIH ..
 track _:=z.Rm ..
 dim_restrict hx:=by
  rw[Sheets.mass,jH,jH,Obj.Sub.dim_top,Obj.Sub.dim_top,
   (b.plates v r).dim_V_mass hx,(b.plates v r).dim_V_mass ⟨XZ,(b.plates v r).d.mod_one⟩,dc7,
   XU]
 ev _ _:=by rw[jH,jH];exact le_top
 ev_extra _ _ _:=by rw[jH,jH];exact le_top
 br _ _:=by rw[jH];exact le_top
lemma qco(z:Playhouse)(hp:(1:(nF ℝ))<=(hcard z.sound.L:(nF ℝ))):
 Much (EjS 54).v (hlog (hcard z.sound.L)) (z.n:(nF ℝ)):=by
 have s:hlog (hcard z.sound.L)<=Slack 640000000:=by
  rw[<-hlog_Cloud];have p:(0:(nF ℝ))<hcard z.sound.L:=lt_of_lt_of_le daS hp;have h:(hcard z.sound.L:(nF ℝ))<=Cloud 640000000:=z.size.lanes
  (revert h;revert p;refine(aA (ad (ad pS (Playhouse.sound z).L) (Cloud 640000000)) _).use ?_;rintro⟨⟨_,j⟩,k⟩ p h);exact Real.log_le_log p h
 have p:(1:(nF ℝ))<=hcard z.sound.L:=hp
 have r:0<=hlog (hcard z.sound.L):=by
  (revert p;refine(aA (ad pS (Playhouse.sound z).L) _).use ?_;rintro _ p);exact Real.log_nonneg p
 have m:(EjS 54).Mod (hlog (hcard z.sound.L)):=by
  have l:=(Slack_growth 640000000).2.2.1;rw[Slack_zero,<-Ej_zero] at l
  exact C1 (show(EjS 54).Mod (Ej 54) from(HQ _).2)
   r (s.trans (l.trans (dd9 _).1))
 have u:=z.sound.finish.bounds;have q:=u.1.le_one (UW 700000000);exact m.trans_much ((H9 (one_le_pow₀ q)).trans_much u.2)
lemma qcM{p:HPrime}(hp:(b.plates .mid r).Has p):
  (b.plates .mid r).u.Mod p.num:=
 C1
  (X3 (show(QS 100000000).Mod (Q 100000000) from(QS_cmp _).2)
   (daV (show 100000000<200000000 by decide)).le)
  p.num_pos.le (z.size.num p hp)
lemma qb8:Pages (b.plates .mid r):=
 b.pages' .mid r
lemma qb9:PlusPage (b.plates .mid r):=
 b.plus' .mid r
lemma qb5:MeshParameters (b.plates .mid r).toParams:=
 z.mesh .mid
lemma qce:∃U,Sync (b.plates .mid r) U /\ ∀V,V<=U:=
 ⟨_,b.zFQ .mid r,z.Rm .mid r⟩
lemma qb6:(b.plates .mid r).G=EjS 17:=
 rfl
lemma qcb:(b.plates .mid r).sharp=(b.plates .mid r).G:=
 rfl
lemma qca:(b.plates .mid r).roomy=true:=
 rfl
lemma qcc:(b.plates .mid r).G<=EjS 54:=
 (CX (show 17<54 by decide)).le
lemma qcO(s:Soundstage):
  Much (EjS 54).v 1 ((QN 700000000):(nF ℝ)) ∧
   Much (EjS 54).v (((QN 700000000):(nF ℝ))^4) (s.n:(nF ℝ)):=
 s.finish.bounds
lemma qb4:Much (EjS 54).v 1 ((b.plates .mid r).T:(nF ℝ))/\Much (EjS 54).v (((b.plates .mid r).T:(nF ℝ))^4) ((b.plates .mid r).n:(nF ℝ)):=qcO z.sound
lemma qb2:Much (EjS 54).v (hlog (hcard (b.plates .mid r).L)) ((b.plates .mid r).n:(nF ℝ)):=
 qco z (Settings.lge (b.plates .mid r).toSettings)
lemma rooted(air:∃a:Air (b.plates .mid r),AirPage a):
  Rooted (b.plates .mid r) where
 toPages:=qb8 b r
 toPlusPage:=qb9 b r
 mesh:=qb5 b r
 has_air:=air
 top:=qce b r
 prime_small {_} hp:=qcM b r hp
 mid:=qb6 b r
 sharp:=qcb b r
 roomy:=qca b r
 sharper:=qcc b r
 large_n:=qb4 b r
 lanes:=qb2 b r
lemma zNh(air:∃a:Air (b.plates .mid .big),AirPage a)(sale:(b.plates .mid .big).Sale):Watered (b.plates .mid .big) where
 rooted:=b.rooted _ air
 unit:=rfl
 rebate:=z.rebate _
 sale:=sale
end Casting.Showpiece
section
open RankCircuits.NSA.Pin21
namespace Casting
open RankCircuits Square
section
open Gate Gems FQ NSA Growth HX ScaleSeq
open scoped Performance
structure Run extends Playhouse where
 v:View
 r:Rack
namespace Run
variable(z:Run)
abbrev view:=z.I0 z.v
abbrev G:=z.v.level
abbrev cfg:=z.raw z.v
abbrev feed:=z.input z.v
abbrev press:=z.fuel z.v
abbrev base:=z.chassis z.v z.r
abbrev motor:=z.qFZ z.v z.r
abbrev C:=z.base.C
abbrev H:=z.base.H
abbrev B0:=z.wire z.v z.r
abbrev Pool:=z.feed.Ore
abbrev Reg:=z.feed.Reg
abbrev Via:=z.feed.sig.Arr
lemma zfc(z:Playhouse)(v:View):
  (pred (ad (ad (ad pS (EjN (OfNat.ofNat (nat_lit 12)))) z.1) ((Playhouse.wire z v Rack.big).1)) (λR=>∃(x:Finite (Fin R.1.1.2)),R.2=Shape.pi λ(x:Fin R.1.1.2)=>Production.Rim R.1.2)):=by
 have h:=(z.input v).packs (λ _:T0=>z.rawWire v);(revert h;refine(aW (aB (aB (aB pS (EjN 12)) z.p) (Input.many (Playhouse.input z v) λ(x:NSA.Obj.El T0)=>Playhouse.rawWire z v).val) _).use ?_;rintro _ h);exact h
def zDr(z:Playhouse)(v:View):=
 obj (ad (ad pS z.p) (z.wire v .big).val) (λR=>Production.Panel R.1.2 R.2)
def zDt(z:Playhouse)(v:View)(u:zDr z v):=
 pred (ad (ad (ad (ad pS z.p) (EjN 12)) (z.wire v .big).val) u) (λρ=>
  ∃f:Finite (Fin ρ.1.1.2), ∃e:ρ.1.2=Shape.pi (λ _:Fin ρ.1.1.2=>Production.Rim ρ.1.1.1.2),
   ρ.2=Eq.rec (motive:=λS _=>Production.Panel ρ.1.1.1.2 S) (Production.zfb ρ.1.1.1.2 (Fin ρ.1.1.2)) e.symm)
private def qcv(P:Production)(q:ℕ){W:P.Shape}(F:P.Panel W):Prop:=
 ∃f:Finite (Fin q), ∃e:W=Shape.pi (λ _:Fin q=>P.Rim),
  F=Eq.rec (motive:=λS _=>P.Panel S) (P.zfb (Fin q)) e.symm
lemma qcv.qbS{P:Production}{q:ℕ}{W:P.Shape}(h:∃f:Finite (Fin q),W=Shape.pi (λ _:Fin q=>P.Rim)):
  ∃F:P.Panel W,qcv P q F:=by
 obtain⟨f,e⟩:=h;subst W;exact⟨P.zfb (Fin q),f,rfl,rfl⟩
private lemma qcv.mQto{P:Production}{q:ℕ}{W:P.Shape}{F:P.Panel W}(h:qcv P q F):(Nat.card F.T:ℝ)=(q:ℝ):=by
 obtain⟨f,e,h⟩:=h;subst W;subst F;change(Nat.card (Fin q):ℝ)=(q:ℝ);simp
lemma qcg(P:Production)(S:P.Shape)(F:P.Panel S):
  S.vol=Nat.card F.T*P.dial.width:=by
 have h:S.vol=(Shape.pi λ _:F.T=>P.Rim).vol:=
  Shape.vol_eq_of_iso F.read
 rw[h,Shape.vol_pi,P.raw_vol,Gate.FSum.const]
lemma qc3(P:Production)(S:P.Shape)(F:P.Panel S):
  F.Sock.vol=Nat.card F.T*((P.Stereo P.shard).vol+(P.Stereo P.shard).vol):=by
 unfold Production.Panel.Sock;rw[Shape.vol_pi,Gate.FSum.const];congr 1;exact Shape.vol_prod ..
lemma qG(z:Playhouse)(v:View):∃u:zDr z v,zDt z v u:=by
 have j:=zfc z v;revert j;refine(aW (ad (ad (ad pS z.p) (EjN 12)) (z.wire v .big).val) _).use ?_;rintro⟨⟨⟨_,P⟩,q⟩,W⟩ h;exact qcv.qbS (P:=P) (q:=q) (W:=W) h
abbrev zHn(z:Playhouse)(v:View):(r:Rack) →
   (obj (ad (ad pS z.1) ((Playhouse.wire z v r).1)) (λR=>Production.Panel R.1.2 R.2))
 | .solo=>(by refine(im (ad pS z.1) _).pick ?_;exact(λR=>Production.zAZ R.2))
 | .big=>(qG z v).choose
abbrev panel:(obj (ad (ad pS z.toPlayhouse.1) ((B0 z).1)) (λR=>Production.Panel R.1.2 R.2)):=
 zHn z.toPlayhouse z.v z.r
def Voices:oI.{0}:=(obj (ad (ad (ad pS z.p) z.B0.val) z.panel) (λR=>Production.Panel.T R.2))
instance:HFinite z.Voices:=by(refine(aA (ad (ad (ad pS z.p) z.B0.val) z.panel) _).use ?_;rintro⟨_,F⟩);exact Production.Panel.finite F
def Z0:(nF ℝ):=hcard z.Voices
lemma zEA(x:Playhouse)(v):
  (Run.mk x v .solo).Z0=1:=by
 (refine(aA (ad pS x.p) _).use ?_;intro _);change(Nat.card Unit:ℝ)=_;simp
lemma zEz(x:Playhouse)(v):
  (Run.mk x v .big).Z0=Ej 12:=by
 rw[<-deD];have h:=(qG x v).choose_spec;(revert h;refine(aA (ad (ad (ad (ad pS x.p) (EjN 12)) (x.wire v .big).val) ((qG x v).choose)) _).use ?_;rintro⟨⟨⟨⟨_,P⟩,q⟩,W⟩,F⟩ h);exact qcv.mQto (P:=P) (q:=q) (W:=W) (F:=F) h
lemma O2:
   1<=z.Z0/\z.Z0<=Ej 12/\z.G.Mod z.Z0:=by
 obtain⟨x,v,_|_⟩:=z
 ·rw[zEA];exact⟨AY,one_le_two.trans (dcC _),v.level.mod_one⟩
 · rw[zEz];change _/\_/\v.level.Mod _
   exact⟨one_le_two.trans (dcC _),AY,
    X3 (show(EjS 12).Mod (Ej 12) from(HQ _).2)
     ((CX (show 12<17 by decide)).le.trans v.range.1)⟩
instance:z.G.Small z.Voices:=⟨inferInstance,z.O2.2.2⟩
lemma unit:z.base.unit=z.G.res z.Z0:=by
 obtain⟨x,v,_|_⟩:=z
 ·rw[zEA,dc7]
 ·rw[zEz]
lemma unit_pos:0<z.base.unit:=by
 rw[z.unit];exact z.O2.2.2.posRes z.O2.1
lemma qE2:z.feed.sz z.B0=z.Z0*z.view.width:=by
 (refine(aA (ad (ad (ad pS z.p) z.B0.val) z.panel) _).use ?_;rintro⟨⟨⟨_,P⟩,S⟩,F⟩)
 exact qcg P S F
section
variable{z:Input}(I:oI.{0})[z.G.Small I](A:z.knobs.Wire)
lemma qbZ(f:z.knobs.Arr A A)(i:I):
  (Knobs.eval (λ _:I=>A) i).comp (Knobs.block (λ _:I=>f)) =
   f.comp (Knobs.eval (λ _:I=>A) i):=by
 have h:lL (λ _:I=>A):=λJ=>A4 λM _ _ _=>C4 A M;have k:z.knobs.Ar I:=inferInstance
 apply Knobs.Coherent.eval_tuple (W:=λ _:I=>A)
  (f:=λj=>f.comp (Knobs.eval (λ _:I=>A) j)) h
 exact λJ=>A4 λM r x a=>
  B1 (B1 (B1 (B1 (B1 (Knobs.Coherent.legal_comp (K:=z.knobs) M)
   (C4 (Knobs.pi (λ _:I=>A)) M)) (C4 A M)) (C4 A M)) (C4 f M))
   (B1 (B1 (B1 (B1 (Knobs.Coherent.legal_eval (K:=z.knobs) M)
    (C4 I M)) (E5 (λ _=>k))) (h M)) a)
lemma qb0(m n:z.knobs.Arr (Knobs.pi (λ _:I=>A)) (Knobs.pi (λ _:I=>A)))
   (h:∀i:I,(Knobs.eval (λ _:I=>A) i).comp m =
    (Knobs.eval (λ _:I=>A) i).comp n):m=n:=by
 obtain⟨a,b⟩:=A;have p:=z.packs (λ _:I=>⟨a,b⟩);let d1:=pT pS I C2;let d2:=pT d1 z.f C2;let d3:=pT d2 (z.many (λ _:I=>⟨a,b⟩)).val (Q2 (Y1 W1 here));let d4:=pT d3 a (Q2 (Y1 W1 L2));let d5:=pT d4 m (Q2 (Y1 (Y1 (Y1 W1 C3) L2) L2));let d6:=pT d5 n (Q2 (Y1 (Y1 (Y1 W1 qh3) C3) C3));revert h;revert p;refine(aW d6 _ (d:= ?_)).use ?_
 · constructor
   (apply impV;(apply W4;apply Y1;apply Y1;apply Y1;apply Y1;apply W1;(apply F4;exact(pR qh3);rfl;rfl);(apply F4;exact(pR C3);rfl;rfl);(apply F4;exact C3;rfl;rfl);(apply packInterD;(case hi=>(apply F4;exact(pR qh3);rfl;rfl));(case hj=>(apply Q2;apply Y1;apply W1;(apply F4;exact(pR C3);rfl;rfl)));(case hf=>intro;(apply F4;exact C3;rfl;rfl));rfl;rfl));(apply impV;(apply everyV;(case h=>(apply F4;exact(pR qh3);rfl;rfl));(case k=>intro;apply laterV;(apply eqV;(apply K1;apply Y1;apply Y1;apply Y1;apply Y1;apply Y1;apply Y1;apply W1;(apply F4;exact(pR qh3);rfl;rfl);(apply F4;exact(pR C3);rfl;rfl);(apply F4;exact(pR C3);rfl;rfl);(apply F4;exact C3;rfl;rfl);(apply K1;apply Y1;apply Y1;apply Y1;apply Y1;apply Y1;apply Y1;apply W1;(apply F4;exact(pR qh3);rfl;rfl);(apply F4;exact(pR C3);rfl;rfl);(apply F4;exact C3;rfl;rfl);(apply F4;exact(pR qh4);rfl;rfl);(apply packInterD;(case hi=>(apply F4;exact(pR qh4);rfl;rfl));(case hj=>(apply Q2;apply Y1;apply W1;(apply F4;exact(pR qh3);rfl;rfl)));(case hf=>intro;(apply F4;exact(pR C3);rfl;rfl));rfl;rfl);(apply hereD <;> rfl);rfl;rfl);(apply F4;exact L2;rfl;rfl);rfl;rfl);(apply K1;apply Y1;apply Y1;apply Y1;apply Y1;apply Y1;apply Y1;apply W1;(apply F4;exact(pR qh3);rfl;rfl);(apply F4;exact(pR C3);rfl;rfl);(apply F4;exact(pR C3);rfl;rfl);(apply F4;exact C3;rfl;rfl);(apply K1;apply Y1;apply Y1;apply Y1;apply Y1;apply Y1;apply Y1;apply W1;(apply F4;exact(pR qh3);rfl;rfl);(apply F4;exact(pR C3);rfl;rfl);(apply F4;exact C3;rfl;rfl);(apply F4;exact(pR qh4);rfl;rfl);(apply packInterD;(case hi=>(apply F4;exact(pR qh4);rfl;rfl));(case hj=>(apply Q2;apply Y1;apply W1;(apply F4;exact(pR qh3);rfl;rfl)));(case hf=>intro;(apply F4;exact(pR C3);rfl;rfl));rfl;rfl);(apply hereD <;> rfl);rfl;rfl);(apply F4;exact here;rfl;rfl);rfl;rfl));rfl));(apply eqV;(apply F4;exact here;rfl;rfl);(apply hereD <;> rfl))))
 rintro⟨⟨⟨⟨⟨⟨_,I⟩,F0⟩,W⟩,a⟩,m⟩,n⟩ p h;change Gems.Shape F0.g at a;change ∃t:Finite I,W=Gems.Shape.pi (λ _:I=>a) at p;rcases p with ⟨_,rfl⟩;apply LinearMap.ext;intro x;funext i;have e:=h i;simp at e;exact HY (λl=>l x) e
end
def qah(M:z.cfg.intGrid):z.Via z.B0 z.B0:=
 (by refine(im (ad (ad (ad (ad pS z.p) z.B0.val) z.panel) M) _).pick ?_;exact(λR=>R.1.2.strut R.2))
lemma qcI(x:Playhouse)(v:View)(M:(x.raw v).intGrid):
   x.strut v M=(Run.mk x v .solo).qah M:=by
 refine(aW (aB (aB pS x.p) M) _ (d:=?_)).use ?_
 · constructor;apply eqV
   · exact(K1 (Y1 (Y1 W1 L2) (K1 (Y1 (Y1 W1 L2) here) rfl vT)) rfl vT)
   · exact(K1 (Y1 (Y1 (Y1 (Y1 W1 L2) (K1 (Y1 W1 L2) rfl vT)) (K1 (Y1 W1 L2) rfl vT)) here) rfl vT)
 rintro⟨⟨_,P⟩,M⟩;apply LinearMap.ext;intro;rfl
def qbY(x:Playhouse)(v:View)(M:(x.raw v).intGrid):
  (x.input v).knobs.Arr (x.wire v .big) (x.wire v .big):=
 (Run.mk x v .big).qah M
lemma qb1{Γ:Type*}{C:Context Γ}
   {z:Input} {I:oI.{0}} {a:z.Reg} {i:I}
   {s:Γ->Frame} {T:Γ->Type} {A W:∀t,Shape (s t).g} {j:∀t,T t}
   (h:Val C z.f s) (hI:Val C I T) (ha:Val C a.val A)
   (hw:Val C (z.many (λ _:I=>a)).val W) (hi:Val C i j)
   {d:Γ->Type} {g:∀t,d t}
   (r:(λt=>(W t).Hom (A t))=d)
   (q:HEq (λt=>Input.want ((W t).Hom (A t))
    (LinearMap.proj (R:=(s t).g.𝕜) (φ:=λ _:T t=>(A t).Sig) (j t))) g):
   Val C (z.eval (λ _:I=>a) i) g:=by
 have hs:Val C (z.skeleton (λ _:I=>a))
    (a:=λt=>T t->Shape (s t).g) (λt _=>A t):=by
   apply packInterD
   case hi=>exact hI
   case hj=>apply Q2;apply Y1;apply W1;exact h
   case hf=>intro;exact prev ha
   all_goals rfl
 apply K1
 · apply Y1;apply Y1;apply Y1;apply Y1;apply Y1;apply Y1
   apply W1;exact h;exact hw;exact ha;exact hI;exact hs;exact hi
 ·exact r
 ·exact q
def qhn(i:z.Voices):z.Via z.B0 z.view.rawWire:=
 (by refine(imB1 (aB (aB (aB (aB pS z.p) z.B0.val) z.panel) i) _).pick ?_;exact(λR=>Production.Panel.ear R.1.2 R.2))
lemma qbQ(P:Production)(q:ℕ)(W:P.Shape)(F:P.Panel W)(j:Fin q)
  (pu:∃f:Finite (Fin q), ∃e:W=Shape.pi (λ _:Fin q=>P.Rim),
   F=Eq.rec (motive:=λS _=>P.Panel S) (P.zfb (Fin q)) e.symm):
  ∃i:F.T,F.ear i=Input.want (W.Hom P.Rim)
   (LinearMap.proj (R:=(P.stage.g P.shard).𝕜) (φ:=λ _:Fin q=>P.Rim.Sig) j):=by
 obtain⟨w,e,h⟩:=pu;subst W;subst F;exact⟨j,by rw[Input.want_self];rfl⟩
lemma qhe(z:Playhouse)(v:View)(j:T0):
  ∃i,(Run.mk z v .big).qhn i=z.ear v j:=by
 have pu:=(Run.qG z v).choose_spec
 (revert pu;refine(aW (aB (aB (aB (aB (aB pS z.p) (EjN 12)) (z.wire v .big).val) ((Run.qG z v).choose)) j) _ (d:=?_)).use ?_;(constructor;(apply impV;(apply W4;(apply Y1;(apply Y1;(apply Y1;(apply Y1;apply W1;(exact(pR qh3)));(exact(pR C3)));(exact C3));(exact L2)));(apply someV;(case h=>(apply Q2;(apply Y1;(apply Y1;(apply Y1;apply W1;(exact(pR qh3)));(exact C3));(exact L2))));(case k=>intro;apply laterV;(apply eqV;(apply K1;(apply Y1;(apply Y1;(apply Y1;(apply Y1;apply W1;(exact(pR qh4)));(exact(pR C3)));(exact C3));(exact YH));rfl;rfl);(apply F4;(apply Run.qb1;(apply K1;(apply Y1;apply W1;(exact(pR qh3)));rfl;rfl);(apply Q2;(apply Y1;apply W1;(exact(pR C3))));(apply K1;(apply Y1;apply W1;(exact(pR qh3)));rfl;rfl);(exact C3);(exact YH);rfl;rfl);rfl;rfl));(dsimp +instances only[imB1,im,Sigma.casesOn] <;> rfl)))));rintro⟨⟨⟨⟨⟨_,P⟩,q⟩,W⟩,F⟩,j⟩ pu)
 exact qbQ P q W F j pu
open Gate Gems FQ NSA.Tiny NSA.Transfer NSA.ShelfModel
section
variable{j:NSA.ShelfModel.Stage}{t:Input}{P:Sample->Frame}{a b c:t.Reg}{A B C:∀i,Shape (P i).g}
lemma qdj(h:rR j t.f P)(ha:rR j a.val A)(hb:rR j b.val B)(hc:rR j c.val C){g:t.Map b c}{f:t.Map a b}{G:∀i,(B i).Hom (C i)}{F:∀i,(A i).Hom (B i)}(hg:rR j g G)(hf:rR j f F):
  rR j (@Knobs.Arr.comp t.knobs a b c g f) (λi=>(G i).comp (F i)):=by
 refine zr (Γ:=(ρ:(ρ:(ρ:(ρ:(ρ:(_:PUnit.{1})×Frame)×Shape ρ.2.g) ×
   Shape ρ.1.2.g)×Shape ρ.1.1.2.g)×ρ.1.2.Hom ρ.2)×ρ.1.1.1.2.Hom ρ.1.1.2)
  (s:=λi=>⟨⟨⟨⟨⟨⟨(),P i⟩,A i⟩,B i⟩,C i⟩,G i⟩,F i⟩) ?_
 exact zm (zm (zm (zm (zm (zm zk h) ha) hb) hc) hg) hf
end
lemma qgL{j:NSA.ShelfModel.Stage}{P:Sample->Production}{S:∀t,(P t).Shape}{F:∀t,(P t).Panel (S t)}{i:z.Voices}{I:∀t,(F t).T}{M:z.cfg.intGrid}{U:∀t,(P t).Beam}(hp:rR j z.p P)(hs:rR j z.B0.val S)(hf:rR j z.panel F)(hi:rR j i I)(hm:rR j M U):
  (z.strut z.v M).comp (z.qhn i)=(z.qhn i).comp (z.qah M):=by
 have k:rR j z.feed.f (λt=>(P t).frame):=zr (zm zk hp);have l:rR j (z.qhn i) (λt=>(F t).ear (I t)):=zr (zm (zm (zm (zm zk hp) hs) hf) hi);have h:rR j z.view.rawWire.val (λt=>(P t).Rim):=zr (zm zk hp);have s:rR j (z.qah M) (λt=>(F t).strut (U t)):=zr (zm (zm (zm (zm zk hp) hs) hf) hm);have r:rR j (z.beam z.v M) U:=zr (zm (zm zk hp) hm);have u:rR j (z.strut z.v M) (λt=>(P t).strut (P t).shard (U t)):=zr (zm (zm zk hp) r)
 letI mg (t:Sample):Module (P t).frame.g.𝕜 (S t).Sig:=(S t).mod
 letI mr (t:Sample):Module (P t).frame.g.𝕜 (P t).Rim.Sig:=(P t).Rim.mod
 refine((qdj k hs h h u l).eq_iff (qdj k hs hs h l s)).mpr
  (Filter.Eventually.of_forall λt=> ?_)
 apply LinearMap.ext;intro x;exact((F t).zEN (U t) (I t) x).symm
lemma qgJ(i:z.Voices)(M:z.cfg.intGrid):
  (z.strut z.v M).comp (z.qhn i)=(z.qhn i).comp (z.qah M):=by
 let C:=aB (aB (aB (aB (aB pS z.p) z.B0.val) z.panel) i) M;obtain⟨j,t,h⟩:=C.ok;exact z.qgL h.1.1.1.1.2 h.1.1.1.2 h.1.1.2 h.1.2 h.2
lemma qcF(x:Playhouse)(v:View)(M:(x.raw v).intGrid)(i:T0):
  @Knobs.Arr.comp (x.input v).knobs (x.wire v .big) (x.rawWire v) (x.rawWire v)
   (x.strut v M) (Knobs.eval (K:=(x.input v).knobs) (λ _:T0=>x.rawWire v) i) =
  @Knobs.Arr.comp (x.input v).knobs (x.wire v .big) (x.wire v .big) (x.rawWire v)
   (Knobs.eval (K:=(x.input v).knobs) (λ _:T0=>x.rawWire v) i) (qbY x v M):=by
 obtain⟨u,h⟩:=qhe x v i;have e:=(Run.mk x v .big).qgJ u M
 erw [h] at e
 exact e
lemma qcE(x:Playhouse)(v:View)(M:(x.raw v).intGrid):
  x.bank v .big M=(Run.mk x v .big).qah M:=by
 refine qb0 (z:=x.input v) T0 (x.rawWire v) _ _ λi=> ?_;exact(qbZ (z:=x.input v) T0 (x.rawWire v) (x.strut v M) i).trans (qcF x v M i)
lemma Fj(M:z.cfg.intGrid):
  z.motor.strut M=((by refine(im (ad (ad (ad (ad pS z.p) z.B0.val) z.panel) M) _).pick ?_;exact(λR=>R.1.2.strut R.2)):z.Via z.B0 z.B0):=by
 obtain⟨x,v,_|_⟩:=z
 ·exact qcI x v M
 ·exact qcE x v M
end Run
end
open NSA Growth ScaleSeq
variable[Spectrum.WAPI]
lemma zgw(z:Playhouse)(h:Provisions z.p):
  Geo.Veto (Ej 20) (z.I0 .high).env (z.I0 .high).stock:=by
 refine @zMk _ _ _ _ _ (@h.ziI.veto) ?_ ?_
 · (refine(aA (ad pS z.p) _).use ?_;rintro⟨_,P⟩);rfl
 · (refine(aA (ad pS z.p) _).use ?_;intro _);rfl
end Casting
end
namespace Casting
open RankCircuits.NSA.Pin21
section
open RankCircuits Square
section
open Gate Gems FQ NSA Growth HX ScaleSeq
open scoped Performance
namespace Playhouse
variable(z:Playhouse)
def Path:oI.{0}:=(obj (ad pS z.1) (λR=>Scenery.Path (Program.toScenery (Production.toProgram R.2))))
def stepIn(j:z.Pod):z.Path:=(by refine(im (ad (ad pS z.1) j) _).pick ?_;exact(λR=>Sum.inl R.2))
def stepOut(j:z.Pod):z.Path:=(by refine(im (ad (ad pS z.1) j) _).pick ?_;exact(λR=>Sum.inr R.2))
abbrev here:=z.stepIn 0
abbrev there:=z.stepOut 0
lemma paths(a:z.Path):
  (∃j,a=z.stepIn j)\/(∃j,a=z.stepOut j):=by
 (refine(aA (ad (ad pS z.p) a) _).use ?_;rintro⟨_,a⟩)
 cases a
 ·exact Or.inl ⟨_,rfl⟩
 ·exact Or.inr ⟨_,rfl⟩
instance:HFinite z.Path:=by(refine(aA (ad pS z.p) _).use ?_;intro _);infer_instance
instance path_small (v:View):v.level.Small z.Path where
 finite:=inferInstance
 mod:=by
  have e:hcard z.Path=hcard z.Pod+hcard z.Pod:=by(refine(aA (ad pS z.p) _).use ?_;intro _);exact Nat.card_sum
  rw[e,G8];have a:v.level.Mod (hcard z.Pod:Hy ℝ):=Scale.Small.mod;exact a.add a
instance:View.mid.level.Small z.Path:=z.path_small .mid
instance:View.high.level.Small z.Path:=z.path_small .high
end Playhouse
namespace Advert
variable{z:Playhouse}(f:Advert z)
def width(a:z.Path):(nF ℝ):=(by refine(im (ad (ad (ad pS z.1) f) a) _).pick ?_;exact(λR=>Flyer.span R.1.2 R.2))
@[simp] lemma BR(j):f.width (z.stepIn j)=f.x j:=by(refine(aA (ad (ad (ad pS z.p) f) j) _).use ?_;intro _);rfl
@[simp] lemma zNZ:f.width z.here=f.x 0:=f.BR 0
@[simp] lemma zY:f.width z.there=f.y:=by(refine(aA (ad (ad pS z.p) f) _).use ?_;intro _);simp[Flyer.span,Scenery.format]
lemma yY{j}(ne:j≠0):f.width (z.stepOut j)=0:=by
 (revert ne;refine(aA (ad (ad (ad pS z.p) j) f) _).use ?_;rintro _ ne);simp[Flyer.span,Scenery.format,ne]
end Advert
end
end
end OAI.NumberTheory.EllipticRank.Casting
end
