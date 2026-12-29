import Conjectures.Bsd.ClosureP03TowerExistence.Cohomology
import Conjectures.Bsd.LfunctionRational.Part65
import Conjectures.Bsd.ShaAvInitP269ErhDedekindZeta.SharedCompound
import Conjectures.Bsd.ClosureErVerbatimHxArchiveW28Reserve
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
-- Proof terms adapted from cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
open OAI.NumberTheory.RankCircuits.NSA renaming legal_auto → lA, plot_fun → pF, legal_fun → lF, legal_ieval_const → iC, plot_proof → pP
open OAI.NumberTheory.RankCircuits.NSA.Plot renaming app → pA, reindex → rX
section
open OAI.NumberTheory.RankCircuits.NSA.ShelfModel
universe w₁ w₂
private structure CapturePack (Γ:Type w₁) where
  data:Env Γ
  holds:(j:Stage)→(Sample→Γ)→Prop
  valid:∃ j s,Models j data s ∧ holds j s
  move:∀ {j s},holds j s→∀ r:Reidx j,holds r.stage (λ i=>s (r i))
private abbrev wdBase:CapturePack Unit where
  data:=empty
  holds _ _:=True
  valid:=⟨.first,_,models_empty,trivial⟩
  move _ _:=trivial
private noncomputable abbrev wdPush {Γ:Type w₁} (b:CapturePack Γ) (F:Γ→Type w₂)
    {I:Obj.{w₂}} (x:I)
    (hr:∀ j s,b.holds j s→Rep j I (λ i=>F (s i)):=by
      intro j s h
      try casesm* _ ∧ _
      solve_by_elim (maxDepth:=32) [rep_std,rep_readType,models_push,models_empty,rep_read]):
    CapturePack (Sigma F) where
  data:=push _ F _ b.data x
  holds j u:=b.holds j (λ i=>(u i).1) ∧ Rep j x (λ i=>(u i).2)
  valid:=by
    obtain ⟨j,s,m,h⟩:=b.valid
    obtain ⟨r,y,k⟩:=(hr j s h).exists_rep x
    exact ⟨_,_,models_push _ _ _ _ _ _ _ (m.reidx r) k,b.move h r,k⟩
  move h r:=⟨b.move h.1 r,h.2.reidx r⟩
private noncomputable abbrev wdRead {Γ:Type w₁} (b:CapturePack Γ) (F:Γ→Type w₂)
    (f:∀ u,F u) {I:Obj.{w₂}}
    (hr:∀ j s,b.holds j s→Rep j I (λ i=>F (s i)):=by
      intro j s h
      try casesm* _ ∧ _
      solve_by_elim (maxDepth:=32) [rep_std,rep_readType,models_push,models_empty,rep_read]):
    I:=read _ F f b.data I (by
      obtain ⟨j,s,m,h⟩:=b.valid
      exact fits _ _ _ _ _ _ m (hr j s h))
end
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostEq → aE, AlmostLE → aL, Much → aM
noncomputable section
namespace OAI.NumberTheory
namespace RankCircuits
namespace Square
open NSA Growth HX
def logUnit (n:(fixed ℕ)):(fixed ℕ):=(Lift.map (λ n=>⌊n/Real.log 2⌋₊) n)
def base (n:(fixed ℕ)):(fixed ℕ):=2 ^ logUnit n
def GridMotor.slide {z:Chassis} (g:GridMotor z) (d:(fixed ℕ)):
    z.sigX.Arr z.w z.w:=
  g.strut (d • 1)
structure Canopy {z:Sheets true} (g:GridAction z) (W:(fixed ℕ)):Prop where
  large:(aM z.d.v 1 ((W:(fixed ℝ))))
  mod:z.G.Mod W
  zero:g.slide (base z.n ^ W)=0
  last:(z.v 1).ker (g.slide (base z.n ^ (W-1)))=⊥
  cap (X:z.C.Zone z.w):X.dim≤ z.G.res W*z.unit
end Square
namespace NSA.Dense
open Growth
private def trajectory {X S:Type} (next:X→S→X) (x:X)
    {n:ℕ} (s:Fin n→S):ℕ→X
  | 0=>x
  | i+1 =>
    if h:i < n then next (trajectory next x s i) (s ⟨i,h⟩) else x
private lemma change {X S:Type} (next:X→S→X) (x:X)
    {n:ℕ} (s:Fin n→S) (i:ℕ) (hi:i < n) (a:S):
    ∃ s':Fin n→S,
      trajectory next x s' (i+1)=next (trajectory next x s i) a:=by
  let s':=Function.update s ⟨i,hi⟩ a
  have agree {j} (hj:j≤ i):trajectory next x s' j=trajectory next x s j:=by
    induction j with
    | zero=>rfl
    | succ j ih =>
      have h:j < n:=by omega
      have e:s' ⟨j,h⟩=s ⟨j,h⟩:=Function.update_of_ne (by simp; omega) ..
      rw [trajectory,dite_eq_left h,ih (by omega),e]
      symm; rw [trajectory,dite_eq_left h]
  exact ⟨s',by rw [trajectory,dite_eq_left hi,agree]; simp [s']; rfl⟩
variable {G:Scale} {X S:Obj.{0}}
set_option maxHeartbeats 500000 in
private def walk (next:Arr X (Arr S X)) (x:X)
    {n:(fixed ℕ)} (s:(NSA.Arr (HFin n) S)) (j:(fixed ℕ)):X:=
  (wdRead (wdPush (wdPush (wdPush (wdPush (wdPush (wdPush (wdPush wdBase (λ _=>Type) X (λ j _ h=>rep_std j Type)) (λ _=>Type) S (λ j _ h=>rep_std j Type)) (λ _=>ℕ) n (λ j _ h=>rep_std j ℕ)) (λ η=>η.1.1.2→η.1.2→η.1.1.2) next (λ j _ h=>rep_arr h.1.1.2 (rep_arr h.1.2 h.1.1.2))) (λ η=>η.1.1.1.2) x (λ j _ h=>h.1.1.1.2)) (λ η=>Fin η.1.1.2→η.1.1.1.2) s (λ j _ h=>rep_arr (rep_hfin h.1.1.2) h.1.1.1.2)) (λ _=>ℕ) j (λ j _ h=>rep_std j ℕ)) (λ η=>η.1.1.1.1.1.1.2) (λ η=>trajectory η.1.1.1.2 η.1.1.2 η.1.2 η.2) (λ _ _ h=>h.1.1.1.1.1.1.2))
open ShelfModel
set_option maxHeartbeats 600000 in
private lemma repWalk {j:Stage} {A B:Sample→Type}
    {next:Arr X (Arr S X)} {x:X} {n:Hy ℕ} {s:Arr (HFin n) S} {t:Hy ℕ}
    {N T:Sample→ℕ} {f:∀ i,A i→B i→A i} {a:∀ i,A i} {b:∀ i,Fin (N i)→B i}
    (hX:Rep j X A) (hS:Rep j S B) (hn:Rep j n N) (hf:Rep j next f)
    (ha:Rep j x a) (hb:Rep j s b) (ht:Rep j t T):
    Rep j (walk next x s t) (λ i=>trajectory (f i) (a i) (b i) (T i)):=by
  have m:=(models_push _ (λ _=>ℕ) _ _ t _ _ (models_push _ (λ η=>Fin η.1.1.2→η.1.1.1.2) _ _ s _ _ (models_push _ (λ η=>η.1.1.1.2) _ _ x _ _ (models_push _ (λ η=>η.1.1.2→η.1.2→η.1.1.2) _ _ next _ _ (models_push _ (λ _=>ℕ) _ _ n _ _ (models_push _ (λ _=>Type) _ _ S _ _ (models_push _ (λ _=>Type) _ _ X _ _ (models_empty (j:=j)) hX) hS) hn) hf) ha) hb) ht)
  exact rep_read _ (λ η=>η.1.1.1.1.1.1.2) (λ η=>trajectory η.1.1.1.2 η.1.1.2 η.1.2 η.2) _ X (fits _ _ _ _ _ _ m hX) _ m
set_option maxHeartbeats 700000 in
private lemma legalWalk (next:Arr X (Arr S X)) (x:X) (n:Hy ℕ):
    Legal (λ p:ProdObj (HFin (n+1)) (Arr (HFin n) S)=>walk next x (isnd p) (hval (ifst p))):=by
  refine lF λ W u hu=> ?_
  have ht:Plot (λ i=>hval (ifst (u i))):=
    plot_read _ _ _ (plot_push _ _ (lA _ W) (legal_ifst.map hu))
  unfold walk wdRead
  exact plot_read _ _ _ (plot_push _ _ (plot_push _ _ (lA _ W) (legal_isnd.map hu)) ht)
set_option maxHeartbeats 175000 in
private lemma firstPoint (next:Arr X (Arr S X)) (x:X) (n:Hy ℕ) (e:Nonempty S):
    ∃ p:ProdObj (HFin (n+1)) (Arr (HFin n) S),hval (ifst p)=0 ∧ walk next x (isnd p) (hval (ifst p))=x:=by
  classical
  obtain ⟨j,A,B,hX,hS⟩:=pair_rep_hy X S
  obtain ⟨r,N,hn⟩:=(rep_std j ℕ).exists_rep n
  obtain ⟨u,F,hF⟩:=(rep_arr (hX.reidx r) (rep_arr (hS.reidx r) (hX.reidx r))).exists_rep next
  obtain ⟨v,a,ha⟩:=((hX.reidx r).reidx u).exists_rep x
  obtain ⟨d,c,hc⟩:=(((hS.reidx r).reidx u).reidx v).exists_rep e.some
  have hA:=(((hX.reidx r).reidx u).reidx v).reidx d
  have hB:=(((hS.reidx r).reidx u).reidx v).reidx d
  have hN:=((hn.reidx u).reidx v).reidx d
  have hD:=(hF.reidx v).reidx d
  have hE:=ha.reidx d
  have hM:=pa hN (po _)
  have hU:=rep_hfin hM
  have hV:=rep_arr (rep_hfin hN) hB
  have hI:=rep_prod hU hV
  obtain ⟨q,hq⟩:=hI.exists_represented (λ i=>(⟨0,Nat.succ_pos _⟩,λ _=>c i))
  have ht:=rep_hval hM (rep_ifst hU hV hq)
  have hw:=repWalk hA hB hN hD hE (rep_isnd hU hV hq) ht
  exact ⟨q,(ht.eq_iff (pz _)).mpr (Filter.Eventually.of_forall λ _=>rfl),
    (hw.eq_iff hE).mpr (Filter.Eventually.of_forall λ _=>rfl)⟩
set_option maxHeartbeats 240000 in
private lemma nextPoint (next:Arr X (Arr S X)) (x:X) (n:Hy ℕ) (p:ProdObj (HFin (n+1)) (Arr (HFin n) S)) (s:S)
    (lt:hval (ifst p) < n):
    ∃ q:ProdObj (HFin (n+1)) (Arr (HFin n) S),hval (ifst q)=hval (ifst p)+1 ∧
      walk next x (isnd q) (hval (ifst q))=next (walk next x (isnd p) (hval (ifst p))) s:=by
  classical
  obtain ⟨j,A,B,hX,hS⟩:=pair_rep_hy X S
  obtain ⟨r,N,hn⟩:=(rep_std j ℕ).exists_rep n
  obtain ⟨u,F,hF⟩:=(rep_arr (hX.reidx r) (rep_arr (hS.reidx r) (hX.reidx r))).exists_rep next
  obtain ⟨v,a,ha⟩:=((hX.reidx r).reidx u).exists_rep x
  obtain ⟨d,c,hc⟩:=(((hS.reidx r).reidx u).reidx v).exists_rep s
  have hA:=(((hX.reidx r).reidx u).reidx v).reidx d
  have hB:=(((hS.reidx r).reidx u).reidx v).reidx d
  have hN:=((hn.reidx u).reidx v).reidx d
  have hD:=(hF.reidx v).reidx d
  have hE:=ha.reidx d
  have hM:=pa hN (po _)
  have hU:=rep_hfin hM
  have hV:=rep_arr (rep_hfin hN) hB
  have hI:=rep_prod hU hV
  obtain ⟨l,P,hp'⟩:=hI.exists_rep p
  have hZ:=hU.reidx l
  have hY:=hV.reidx l
  have hP:=rep_hval (hM.reidx l) (rep_ifst hZ hY hp')
  have hW:=repWalk (hA.reidx l) (hB.reidx l) (hN.reidx l) (hD.reidx l) (hE.reidx l) (rep_isnd hZ hY hp') hP
  have hR:=rep_ieval (hB.reidx l) (hA.reidx l)
    (rep_ieval (hA.reidx l) (rep_arr (hB.reidx l) (hA.reidx l)) (hD.reidx l) hW) (hc.reidx l)
  have pick (i:Sample):∃ q:Fin (N (u (v (d (l i))))+1) × (Fin (N (u (v (d (l i)))))→B (r (u (v (d (l i)))))),
      (P i).1.val < N (u (v (d (l i)))) →
      q.1.val=(P i).1.val+1 ∧
      trajectory (F (v (d (l i)))) (a (d (l i))) q.2 q.1.val =
        F (v (d (l i))) (trajectory (F (v (d (l i)))) (a (d (l i))) (P i).2 (P i).1.val) (c (l i)):=by
    by_cases hi:(P i).1.val < N (u (v (d (l i))))
    · obtain ⟨b,hb⟩:=change (F (v (d (l i)))) (a (d (l i))) (P i).2 _ hi (c (l i))
      exact ⟨(⟨_,Nat.succ_lt_succ hi⟩,b),λ _=>⟨rfl,hb⟩⟩
    exact ⟨P i,λ k=>False.elim (hi k)⟩
  choose Q hQ using pick
  obtain ⟨q,hq⟩:=(hI.reidx l).exists_represented Q
  have ht':=rep_hval (hM.reidx l) (rep_ifst hZ hY hq)
  have hW':=repWalk (hA.reidx l) (hB.reidx l) (hN.reidx l) (hD.reidx l) (hE.reidx l) (rep_isnd hZ hY hq) ht'
  have ev:=(plt hP (hN.reidx l)).mp lt
  exact ⟨q,(ht'.eq_iff (pa hP (po _))).mpr (ev.mono λ i h=>(hQ i h).1),
    (hW'.eq_iff hR).mpr (ev.mono λ i h=>(hQ i h).2)⟩
private lemma decrease {x y z n:Hy ℕ} (h:x+z≤ n) (k:y < x):z < n ∧ y+(z+1)≤ n:=by
  obtain ⟨j,a,b,c,ha,hb,hc⟩:=reps3 x y z
  obtain ⟨r,d,hd⟩:=(rep_std j ℕ).exists_rep n
  have h1:=ha.reidx r
  have h2:=hb.reidx r
  have h3:=hc.reidx r
  have u:=(ple (pa h1 h3) hd).mp h
  have v:=(plt h2 h1).mp k
  exact (tr_and _ _ _ _ (plt h3 hd) (ple (pa h2 (pa h3 (po _))) hd)).mpr
    ((u.and v).mono λ i e=> by dsimp at e ⊢; omega)
set_option maxHeartbeats 360000 in
lemma descend (n:(fixed ℕ)) [Testable (HFin (n+1))] [Testable ((NSA.Arr (HFin n) S))] [e:Nonempty S]
    (next:Arr X (Arr S X)) (grade:X→(fixed ℕ)) (ok:X→Prop)
    (merit:∀ x:X,ok x→G.R)
    (step:∀ y hy,0 < merit y hy →
      ∃ s,∃ hy',grade (next y s) < grade y ∧ merit y hy < merit (next y s) hy')
    (x:X) (hx:ok x) (gn:grade x≤ n)
    (lg:Legal grade:=by solve_by_elim [legal_all,legal_ieval_const,Legal.app,Legal.map,Legal.plot,Plot.app,legal_fun,plot_fun]) (lo:Legal ok:=by solve_by_elim [legal_all,legal_ieval_const,Legal.app,Legal.map,Legal.plot,Plot.app,legal_fun,plot_fun]) (lm:Legal merit:=by solve_by_elim [legal_all,legal_ieval_const,Legal.app,Legal.map,Legal.plot,Plot.app,legal_fun,plot_fun]):
    merit x hx≤ 0:=by
  classical
  by_contra! mx
  let I:=NSA.ProdObj (HFin (n+1)) (NSA.Arr (HFin n) S)
  let w (p:I):=walk next x (isnd p) (hval (ifst p))
  let f (p:I):=
    if h:ok (w p) ∧ grade (w p)+hval (ifst p)≤ n then merit (w p) h.1 else 0
  obtain ⟨r,rz,wr⟩:∃ p:I,hval (ifst p)=0 ∧ w p=x:=by
    unfold w
    exact firstPoint next x n e
  have:Nonempty I:=⟨r⟩
  have lw:Legal w:=legalWalk next x n
  have lv:Legal (λ p:I=>hval (ifst p)):=
    lF λ W _ h=>plot_read _ _ _ (plot_push _ _ (lA _ W) (legal_ifst.map h))
  obtain ⟨p,hp⟩:=Legal.exists_max (f:=f) (by
    unfold f
    refine lF λ J u hu=> ?_
    apply plot_dite
    · exact (legal_and.map (lo.map (lw.map hu))).app
        (legal_truth.map (Lift.plot_map₂ (λ a b:ℕ=>a≤ b)
          (Lift.plot_map₂ (λ a b:ℕ=>a+b) (lg.map (lw.map hu)) (lv.map hu)) (lA n J)))
    · exact pF λ K r z _=>(lm.map ((lw.map hu).reindex r)).app (pP λ i=>(z i).1)
    · exact pF λ K _ _ _=>lA 0 K)
  have pf:0 < f p:=lt_of_lt_of_le (by simpa [f,wr,rz,hx,gn] using mx) (hp r)
  unfold f at pf
  split at pf
  · rename_i okp
    obtain ⟨s,oky,lt,gt⟩:=step _ _ pf
    have hy:=okp.2
    have ht:hval (ifst p) < n ∧
        grade (next (w p) s)+(hval (ifst p)+1)≤ n:=by
      exact decrease hy lt
    obtain ⟨q,qt,wq⟩:∃ q:I,hval (ifst q)=hval (ifst p)+1 ∧ w q=next (w p) s:=by
      unfold w
      have lt:=ht.1
      exact nextPoint next x n p s lt
    apply gt.not_ge
    simpa [f,wq,qt,oky,ht.2,okp.1,okp.2] using hp q
  · exact lt_irrefl _ pf
end NSA.Dense
namespace HX
open NSA Obj
open scoped Classical
variable {G:Scale} {κ:Sig G} {C:HX G κ} {V U:C.Obj}
variable {I:NSA.Obj.{0}} [G.Small I]
namespace Obj.Sub
def meetOn (Y:I→V.Sub) (s:IPred I):V.Sub:=
  OAI.NumberTheory.RankCircuits.HX.Obj.Sub.meet (λ i=>if i∈s then Y i else ⊤)
lemma legal_meetOn:Legal (@meetOn G κ C):=by unfold meetOn; exact λ I=>pF λ J r x a=>pF λ J1 r x1 a=>pF λ J2 r1 x2 a=>pF λ J3 r2 x3 a=>pF λ J4 r3 x4 a=>pA (pA (pA (pA (legal_meet J4) (pA (Plot.asLegal ‹Plot x1› J4) (pA (iC r1 J4) (pA (iC r2 J4) (pA (iC r3 J4) (plot_id J4)))))) (pP λ i=>x2 (ieval r2 (ieval r3 i)))) (pA (Plot.asLegal ‹Plot x› J4) (pA (iC r J4) (pA (iC r1 J4) (pA (iC r2 J4) (pA (iC r3 J4) (plot_id J4))))))) (pF λ J5 r4 x5 a=>plot_ite (pA (legal_truth J5) (pA (pA (pA (pA (legal_ieval J5) (pA (Plot.asLegal ‹Plot x1› J5) (pA (iC r1 J5) (pA (iC r2 J5) (pA (iC r3 J5) (pA (iC r4 J5) (plot_id J5))))))) (lA (fixed Prop) J5)) (pA (Plot.asLegal ‹Plot x4› J5) (pA (iC r4 J5) (plot_id J5)))) ‹Plot x5›)) (pA (pA (Plot.asLegal ‹Plot x3› J5) (pA (iC r3 J5) (pA (iC r4 J5) (plot_id J5)))) ‹Plot x5›) (pA (legal_top J5) (pA (Plot.asLegal ‹Plot x› J5) (pA (iC r J5) (pA (iC r1 J5) (pA (iC r2 J5) (pA (iC r3 J5) (pA (iC r4 J5) (plot_id J5)))))))))
lemma meetOn_le (Y:I→V.Sub) {s:IPred I} {i} (hi:i∈s):
    meetOn Y s≤ Y i:=by
  unfold meetOn
  exact (meet_le _ i).trans (by simp [hi])
lemma le_meetOn {Y:I→V.Sub} {s:IPred I} {X:V.Sub}
    (h:∀ i∈s,X≤ Y i) (ly:Legal Y:=by assumption):X≤ meetOn Y s:=
  le_meet (hU:=λ I1=>pF λ J r x a=>plot_ite (pA (legal_truth J) (pA (iC s J) ‹Plot x›)) (pA (ly J) ‹Plot x›) (lA ⊤ J)) λ i=> by split; exact h i ‹_›; exact le_top
lemma meetOn_plus (Y:I→V.Sub) (i:I) (s:IPred I) (ly:Legal Y:=by assumption):
    meetOn Y (IPred.plus i s)=Y i⊓meetOn Y s:=by
  apply le_antisymm
  · exact le_inf (meetOn_le Y (by simp))
      (le_meetOn λ j hj=>meetOn_le Y (by simp [hj]))
  · refine le_meetOn λ j hj=> ?_
    rcases IPred.mem_plus.mp hj with rfl | h
    · exact inf_le_left
    · exact inf_le_right.trans (meetOn_le Y h)
lemma meetOn_mem {Y:I→V.Sub} {s:IPred I} {x:V.El ⊤}
    (h:∀ i∈s,((Y i).contains x)) (ly:Legal Y:=by assumption):
    ((meetOn Y s).contains x):=by
  rw [meetOn, mem_meet (hU:=λ I1=>pF λ J r x a=>plot_ite (pA (legal_truth J) (pA (iC s J) ‹Plot x›)) (pA (ly J) ‹Plot x›) (lA ⊤ J))]
  intro i
  split
  · exact h i ‹_›
  · simp
@[simp] lemma meetOn_full (Y:I→V.Sub):meetOn Y IPred.fullP=meet Y:=by
  simp [meetOn]
@[simp] lemma meetOn_empty (Y:I→V.Sub):meetOn Y IPred.emptyP=⊤:=by
  simp [meetOn]
end Obj.Sub
namespace Pencil
variable [Nonempty I]
lemma insert (X:U.Sub) (Y:I→U.Sub) (r:G.R)
    (h:∀ (s:IPred I) (i:I),i ∉ s→(∃ j,j∈s) →
      r+(Y i⊓Sub.meetOn Y s).leak X≤ (Y i).leak X+(Sub.meetOn Y s).leak X)
    (ly:Legal Y:=by assumption):
    (G.res (hcard I)-1)*r+(Sub.meet Y).leak X≤ Scale.sum (λ i=>(Y i).leak X):=by
  let pot (s:IPred I):=if ∃ j,j∈s then (Sub.meetOn Y s).leak X else r
  have z (s:IPred I) (i:I) (hi:i ∉ s):
      pot (IPred.plus i s)≤ pot s+((Y i).leak X-r):=by
    unfold pot; rw [ite_eq_left ⟨i,by simp⟩,Sub.meetOn_plus Y]
    split
    · linarith only [h s i hi ‹_›]
    · rw [add_sub_cancel]
      exact Sub.leak_mono_left inf_le_left X
  letI:=Scale.Small.testable G I
  have t:=ipred_le_sum (hμ:=λ I1=>pF λ J r1 x a=>plot_ite (plot_internal_exists (lA I J) (pF λ J1 r x1 a=>pA (legal_truth J1) (pA (pA (pA (pA (legal_ieval J1) (lA I J1)) (lA (fixed Prop) J1)) (pA (Plot.asLegal ‹Plot x› J1) (pA (iC r J1) (plot_id J1)))) ‹Plot x1›))) (pA (pA (pA (Sub.legal_leak J) (lA U J)) (pA (pA (pA (pA (pA (Sub.legal_meetOn J) (lA U J)) (lA I J)) (pP λ i=>‹Scale.Small G I›)) (ly J)) ‹Plot x›)) (lA X J)) (lA r J)) (hf:=λ I1=>pF λ J r1 x a=>pA (pA (Scale.legal_sub J) (pA (pA (pA (Sub.legal_leak J) (lA U J)) (pA (ly J) ‹Plot x›)) (lA X J))) (lA r J)) pot (λ i=>(Y i).leak X-r) z
  rw [Scale.sum_sub,Scale.sum_const] at t
  · simp only [pot,IPred.mem_fullP,IPred.mem_emptyP,Sub.meetOn_full,
      exists_const,ite_true,ite_false] at t
    linarith only [t]
  exacts [λ I1=>pF λ J r x a=>pA (pA (pA (Sub.legal_leak J) (lA U J)) (pA (ly J) ‹Plot x›)) (lA X J), λ I1=>pF λ J r1 x a=>lA r J]
variable (S:V.Sub) (X:U.Sub)
omit [Nonempty I] in
private lemma sup_leak (Y:U.Sub):(Y⊔X).leak X=Y.leak X:=by
  rw [Sub.sup_leak,sup_idem,Sub.leak_self,add_zero]
lemma prefixBound (T:(Hom V U)) (P:I→((Hom V U))) (n:G.R)
    (h:∀ (s:IPred I) (i:I),i ∉ s→(∃ j,j∈s) →
      let W:=Sub.meetOn (λ j=>(P j).image S⊔X) s
      ∃ Z:U.Sub,Z.leak W≤ n ∧
        ∀ x:V.El ⊤,((S).contains x)→((W).contains (P i x))→((Z).contains (T x)))
    (lp:Legal P:=by assumption):
    (G.res (hcard I)-1)*((T.image S).leak X-n) +
      (OAI.NumberTheory.RankCircuits.HX.Obj.Sub.meet (λ i=>(P i).image S⊔X)).leak X ≤
    Scale.sum (λ i=>((P i).image S).leak X):=by
  let Y (i:I):=(P i).image S⊔X
  suffices (G.res (hcard I)-1)*((T.image S).leak X-n) +
      (Sub.meet Y).leak X≤ Scale.sum (λ i=>(Y i).leak X) by
    simpa only [Y,sup_leak] using this
  have lY:Legal Y:=λ I1=>pF λ J r x a=>pA (pA (pA (Sub.legal_sup J) (lA U J)) (pA (pA (pA (pA (Hom.legal_image J) (lA V J)) (lA U J)) (pA (lp J) ‹Plot x›)) (lA S J))) (lA X J)
  refine insert (ly:=lY) X Y _ ?_
  intro s i hi hs
  let W:=Sub.meetOn Y s
  obtain ⟨Z,nz,win⟩:=h s i hi hs
  change Z.leak W≤ n at nz
  have b:(T.image S).leak Z≤ (Y i).leak W:=
    Sub.leak_le S T (P i) le_rfl le_sup_left win
  have a:=(Y i).leak_inf W X
  have xw:X≤ W:=Sub.le_meetOn λ _ _=>le_sup_right
  rw [inf_eq_right.mpr xw] at a
  linarith only [nz,b,a,(T.image S).leak_triangle Z X,Z.leak_triangle W X]
omit [Nonempty I] in
lemma direction (B:(Hom V U)) (P:I→((Hom V U)))
    (diff:∀ i j,i ≠ j→∃ z:(Hom U U),
      P i-P j=z.comp B ∧
      z.preimage ((P j).image S⊔X)≤ (P j).image S⊔X)
    (s:IPred I) (i:I) (hi:i ∉ s)
    (x:V.El ⊤) (hx:((S).contains x))
    (hp:((Sub.meetOn (λ j=>(P j).image S⊔X) s).contains (P i x)))
    (lp:Legal P:=by assumption):
    ((Sub.meetOn (λ j=>(P j).image S⊔X) s).contains (B x)):=by
  refine Sub.meetOn_mem (ly:=λ I1=>pF λ J r x a=>pA (pA (pA (Sub.legal_sup J) (lA U J)) (pA (pA (pA (pA (Hom.legal_image J) (lA V J)) (lA U J)) (pA (lp J) ‹Plot x›)) (lA S J))) (lA X J)) λ j hj=> ?_
  obtain ⟨z,e,c⟩:=diff i j (by rintro rfl; contradiction)
  apply c
  rw [Hom.mem_preimage,← Hom.comp_apply,← e,Hom.sub_apply]
  exact Sub.sub_mem _ (Sub.meetOn_le _ hj hp)
    ((show (P j).image S≤ (P j).image S⊔X from le_sup_left) (Hom.mem_image.mpr ⟨x,hx,rfl⟩))
lemma leading (B:(Hom V U)) (P:I→((Hom V U)))
    (diff:∀ i j,i ≠ j→∃ z:(Hom U U),
      P i-P j=z.comp B ∧
      z.preimage ((P j).image S⊔X)≤ (P j).image S⊔X)
    (lp:Legal P:=by assumption):
    (G.res (hcard I)-1)*(B.image S).leak X ≤
    Scale.sum (λ i=>((P i).image S).leak X):=by
  have h:=prefixBound S X B P 0
    (λ s i hi _=>⟨_,(Sub.leak_self _).le,λ x hx hp =>
      direction S X B P diff s i hi x hx hp⟩)
  rw [sub_zero] at h
  exact le_trans (le_add_of_nonneg_right (Sub.leak_nonneg _ _)) h
omit [G.Small I] [Nonempty I] in
lemma diff_affine (A B:(Hom V U)) (t:I→((Hom U U)))
    (P:I→((Hom V U))) (eq:∀ i,P i=A+(t i).comp B)
    (stable:∀ i W,(t i).image W≤ W)
    (inj:∀ i j,i ≠ j→(t i-t j).Injective):
    ∀ i j,i ≠ j→∃ z:(Hom U U),
      P i-P j=z.comp B ∧
      z.preimage ((P j).image S⊔X)≤ (P j).image S⊔X:=by
  intro i j d
  refine ⟨t i-t j,?_,?_⟩
  · rw [eq,eq,add_sub_add_left_eq_sub]
    apply Hom.ext; intro x; simp
  · generalize ((P j).image S⊔X)=W
    have m (k):=Hom.image_le.mp (stable k W)
    have e:(t i-t j).image W=W:=by
      apply Sub.eq_of_le_of_dim_ge _ ((inj i j d).dim_image W).ge
      rw [Hom.image_le]
      intro s x hx
      rw [Hom.mem_preimage,Hom.sub_apply]
      exact W.sub_mem (Hom.mem_preimage.mp (m i hx)) (Hom.mem_preimage.mp (m j hx))
    exact le_of_eq (calc
      _=(t i-t j).preimage ((t i-t j).image W):=by rw [e]
      _=_:=(inj i j d).preimage_image W)
lemma eval (A B:(Hom V U)) (t:I→((Hom U U)))
    (stable:∀ i W,(t i).image W≤ W)
    (inj:∀ i j,i ≠ j→(t i-t j).Injective)
    (P:I→((Hom V U))) (eq:∀ i,P i=A+(t i).comp B)
    (z:(Hom U U)) (n:G.R)
    (noise:∀ s:IPred I,(∃ j,j∈s) →
      let W:=Sub.meetOn (λ j=>(P j).image S⊔X) s
      (z.image W).leak W≤ n)
    (lp:Legal P:=by assumption):
    (G.res (hcard I)-1)*(((A+z.comp B).image S).leak X-n) ≤
    Scale.sum (λ i=>((P i).image S).leak X):=by
  refine le_trans (le_add_of_nonneg_right (Sub.leak_nonneg _ _))
    (prefixBound S X _ P n ?_)
  intro s i hi hs W
  refine ⟨z.image W⊔W,(sup_leak W _).le.trans (noise s hs),?_⟩
  intro x hx hp
  have b:((W).contains (B x)):=direction S X B P
    (diff_affine S X A B t P eq stable inj) s i hi x hx hp
  have tb:=stable i W (Hom.mem_image.mpr ⟨_,b,rfl⟩)
  rw [eq,Hom.add_apply,Hom.comp_apply] at hp
  rw [Hom.add_apply,Hom.comp_apply,add_comm,Sub.mem_sup]
  exact ⟨_,Hom.mem_image.mpr ⟨_,b,rfl⟩,_,by simpa using W.sub_mem hp tb,rfl⟩
omit [Nonempty I] in
lemma roughNoise (P:I→((Hom V U))) (z:(Hom U U)) (w:(Hom V V))
    (comm:∀ i,z.comp (P i)=(P i).comp w)
    (s:IPred I) (lp:Legal P:=by assumption):
    let W:=Sub.meetOn (λ j=>(P j).image S⊔X) s
    (z.image W).leak W≤ G.res (hcard I)*((w.image S).leak S+(z.image X).leak X):=by
  intro W
  rw [← Scale.sum_const]
  unfold W Sub.meetOn
  refine (Sub.leak_meet (hU:=λ I1=>pF λ J r x a=>plot_ite (pA (legal_truth J) (pA (iC s J) ‹Plot x›)) (pA (pA (pA (Sub.legal_sup J) (lA U J)) (pA (pA (pA (pA (Hom.legal_image J) (lA V J)) (lA U J)) (pA (lp J) ‹Plot x›)) (lA S J))) (lA X J)) (lA ⊤ J)) _ _).trans ?_
  refine Scale.sum_mono (λ I1=>pF λ J r x a=>pA (pA (pA (Sub.legal_leak J) (lA U J)) (lA (Hom.image z (Sub.meetOn (λ j=>Hom.image (P j) S⊔X) s)) J)) (plot_ite (pA (legal_truth J) (pA (iC s J) ‹Plot x›)) (pA (pA (pA (Sub.legal_sup J) (lA U J)) (pA (pA (pA (pA (Hom.legal_image J) (lA V J)) (lA U J)) (pA (lp J) ‹Plot x›)) (lA S J))) (lA X J)) (lA ⊤ J))) (λ I1=>pF λ J r x a=>lA (Sub.leak (Hom.image w S) S+Sub.leak (Hom.image z X) X) J) λ i=> ?_
  split
  · rename_i hi
    refine (Sub.leak_mono_left (z.image_mono
      (show W≤ (P i).image S⊔X from Sub.meetOn_le _ hi)) _).trans ?_
    rw [Hom.image_sup,← Hom.image_comp,comm,Hom.image_comp]
    exact (Sub.leak_sup_le ..).trans (add_le_add_left ((P i).leak_image_le ..) _)
  · rw [Sub.leak_top]
    exact add_nonneg (Sub.leak_nonneg _ _) (Sub.leak_nonneg _ _)
end Pencil
end HX
namespace NSA.Scale
variable {G H:Scale}
open ShelfModel Filter HMeasure
def intRing (G:Scale):Subring (fixed ℤ):={
  carrier:={a | G.Mod a}
  zero_mem':=by change G.Mod ((0:(fixed ℤ)):(fixed ℝ)); rw [hintCast_zero]; exact G.mod_zero
  one_mem':=by change G.Mod ((1:(fixed ℤ)):(fixed ℝ)); rw [hintCast_one]; exact G.mod_one,add_mem' {a b} ha hb:=by change G.Mod ↑(a+b); rw [hintCast_add]; exact Mod.add (x:=↑a) (y:=↑b) ha hb
  neg_mem' {a} ha:=by change G.Mod ↑(-a); rw [hintCast_neg]; exact Mod.neg (x:=↑a) ha
  mul_mem' {a b} ha hb:=by change G.Mod ↑(a*b); rw [hintCast_mul]; exact Mod.mul (x:=↑a) (y:=↑b) ha hb }
abbrev Integer (G:Scale):=↥G.intRing
namespace Integer
variable (a b:G.Integer)
lemma mod:G.Mod (a:(fixed ℤ)):=a.property
lemma legal_add:Legal (λ a b:G.Integer=>a+b):=by
  exact lF λ _ _ h=>pF λ _ r _ k=>Lift.plot_map₂ (λ a b:ℤ=>a+b) (plot_val (rX h r)) (plot_val k)
lemma legal_sub:Legal (λ a b:G.Integer=>a-b):=by
  exact lF λ _ _ h=>pF λ _ r _ k=>Lift.plot_map₂ (λ a b:ℤ=>a-b) (plot_val (rX h r)) (plot_val k)
lemma legal_mul:Legal (λ a b:G.Integer=>a*b):=by
  exact lF λ _ _ h=>pF λ _ r _ k=>Lift.plot_map₂ (λ a b:ℤ=>a*b) (plot_val (rX h r)) (plot_val k)
lemma legal_neg:Legal (λ a:G.Integer=>-a):=by
  exact lF λ _ _ h=>Lift.plot_map (λ a:ℤ=>-a) (plot_val h)
def widen (h:G≤ H) (a:G.Integer):H.Integer:=⟨a.val,a.mod.mono h⟩
lemma legal_widen:Legal (@widen G H):=lF λ _ _ _=>pF λ _ _ _ h=>plot_val h
@[simp] lemma coe_widen (h:G≤ H):(widen h a:(fixed ℤ))=(a:(fixed ℤ)):=rfl
universe u
variable {I:Obj.{u}} [G.Small I]
def real (a:G.Integer):(fixed ℝ):=(a:(fixed ℤ))
lemma legal_real:Legal (@real G):=lF λ _ _ h=>Lift.plot_map (λ a:ℤ=>(a:ℝ)) (plot_val h)
lemma real_mod:G.Mod (real a):=a.mod
private lemma sampleSum {j:Stage} {X:Obj.{u}} [fin:HFinite X]
    {Y:Sample→Type u} (hi:Rep j X Y) (fi:∀ i,Finite (Y i))
    (f:X→Hy ℝ) (F:∀ i,Y i→ℝ)
    (h:∀ (k:X) (r:Reidx j) (x:∀ i,Y (r i)),Rep r.stage k x →
      Rep r.stage (f k) (λ i=>F (r i) (x i))):
    Rep j (hsum f) (λ i=>letI:=fi i; letI:=Fintype.ofFinite (Y i); ∑ x,F i x):=by
  have m:=rep_heval hi (rep_count hi (HFinset.rep_allS hi fin.out fi)) f F h
  simpa only [FMeasure.eval_count] using! m
private lemma finiteSample (X:Obj.{u}) [fin:HFinite X] :
    ∃ (j:Stage) (Y:Sample→Type u),Rep j X Y ∧ ∀ i,Finite (Y i):=by
  obtain ⟨j,Y,h⟩:=exists_rep_hy X
  obtain ⟨r,_,q⟩:=reindex_of_eventually ((rep_finite h).mp fin.out)
  exact ⟨_,_,h.reidx r,q⟩
private lemma floorSample {j:Stage} {x:Hy ℝ} {y:Sample→ℝ} (h:Rep j x y):
    Rep j (hfloor x) (λ i=>⌊y i⌋):=
  rep_read ((_:PUnit.{1}) × ℝ) (λ _=>ℤ) (λ t=>⌊t.2⌋) (push _ (λ _=>ℝ) (fixed ℝ) empty x) (fixed ℤ) _ _ (models_push _ (λ _=>ℝ) (fixed ℝ) _ x _ y models_empty h)
lemma round_sum {f:I→G.Integer} (hf:Legal f):
    (haveI:=G.small_hFinite I
     let r:=hsum (λ i=>real (f i))
     (hfloor r:(fixed ℝ))=r):=by
  have:=G.small_hFinite I
  have:=Small.testable G I
  have fi:Legal (λ i=>(f i:(fixed ℤ))):=lF λ J _ h=>plot_val ((hf J).app h)
  obtain ⟨g,hg⟩:=fi.internal
  unfold real
  simp_rw [λ i=>congrFun hg i]
  obtain ⟨j,Y,hI,q⟩:=finiteSample I
  obtain ⟨r,F,hF⟩:=(rep_arr hI (rep_std _ ℤ)).exists_rep g
  have m:=sampleSum (hI.reidx r) (λ i=>q (r i)) (λ i=>(g i:Hy ℝ))
    (λ i x=>↑(F i x)) (λ _ t _ h=>phint (rep_ieval ((hI.reidx r).reidx t) (rep_std _ ℤ) (hF.reidx t) h))
  apply ((phint (floorSample m)).eq_iff m).mpr
  filter_upwards with i
  norm_cast
  exact Int.floor_intCast _
open Classical in
def sum (f:I→G.Integer):G.Integer:=
 if hf:Legal f then
  haveI:=G.small_hFinite I
  ⟨hfloor (hsum (λ i=>real (f i))),by
    change G.Mod (hfloor _)
    rw [round_sum hf]
    have:=Small.testable G I
    exact heval_mod _ (lF λ J _ h=>(legal_real J).app ((hf J).app h)) (λ i _=>(f i).mod)⟩
 else 0
private lemma plotFloor {J:Probe} {x:J→Hy ℝ} (m:Plot x):Plot (λ i=>hfloor (x i)):=
  plot_read ((_:PUnit.{1}) × ℝ) (λ _=>ℤ) (λ u=>⌊u.2⌋) (plot_push _ (λ _=>ℝ) (lA empty J) m)
set_option maxHeartbeats 400000 in
lemma legal_sum:Legal (@sum G):=by
  apply legal_fun; intro W A h; apply plot_fun; intro V r d _; apply plot_fun; intro U q f hf
  let K:=λ i=>A (r (q i))
  have hk:Plot K:=(rX h r).reindex q
  have:∀ i,G.Small (K i):=λ i=>d (q i)
  have:∀ i,HFinite (K i):=λ _=>G.small_hFinite _
  have:∀ i,Testable (K i):=λ _=>Small.testable G _
  change Plot (λ i=>(sum (f i)).val)
  have e:(λ i=>(sum (f i)).val)=(λ i=>hfloor (hsum (λ x=>real (f i x)))):=by
    funext i; rw [sum,dif_pos (hf.legal i)] 
  rw [e]
  have lf:Plot (λ i x=>real (f i x)):=pF λ J t _ a=>(legal_real J).app ((rX hf t).app a)
  have m:=plot_heval hk (plot_count hk (plot_univ hk)) lf
  exact plotFloor m
lemma real_sum {f:I→G.Integer} (hf:Legal f:=by assumption):
    (haveI:=G.small_hFinite I; real (sum f)=hsum (λ i=>real (f i))):=by rw [sum,dif_pos hf]; exact round_sum hf
lemma real_inj:Function.Injective (@real G):=by
  intro a b h
  apply Subtype.ext
  unfold real at h
  exact hintCast_inj.mp h
@[simp] lemma real_add:real (a+b)=real a+real b:=hintCast_add a.val b.val
@[simp] lemma real_sub:real (a-b)=real a-real b:=hintCast_sub a.val b.val
@[simp] lemma real_mul:real (a*b)=real a*real b:=hintCast_mul a.val b.val
@[simp] lemma real_zero:real (0:G.Integer)=0:=by simp [real]
@[simp] lemma real_one:real (1:G.Integer)=1:=by simp [real]
@[simp] lemma sum_zero:sum (λ _:I=>(0:G.Integer))=0:=by
  apply real_inj; have:=G.small_hFinite I
  rw [real_sum (lF λ J _ _=>lA 0 J)]; simp only [real_zero]
  obtain ⟨j,Y,h,q⟩:=finiteSample I
  have m:=sampleSum h q (λ _=>0) (λ _ _=>0) (λ _ _ _ _=>pz _)
  apply (m.eq_iff (pz j)).mpr
  filter_upwards with i; simp
lemma sum_congr {f g:I→G.Integer}
    (h:∀ i,f i=g i):sum f=sum g:=by cases funext h; rfl
lemma sum_eq_single (i:I) (f:I→G.Integer)
    (h:∀ j,j ≠ i→f j=0) (hf:Legal f:=by assumption):
    sum f=f i:=by
  apply real_inj; have:=G.small_hFinite I
  rw [real_sum]
  classical
  rw [show (λ j=>(f j).real)=λ j=>if j=i then (f i).real else 0 from
    funext (λ j=> by by_cases e:j=i <;> simp [e,h])]
  generalize (f i).real=r
  obtain ⟨j,Y,hI,q⟩:=finiteSample I
  obtain ⟨v,b,hb⟩:=hI.exists_rep i
  obtain ⟨w,c,hc⟩:=(rep_std v.stage ℝ).exists_rep r
  have m:=sampleSum ((hI.reidx v).reidx w) (λ k=>q (v (w k)))
    (λ x=>if x=i then r else 0) (λ k x=>if x=b (w k) then c k else 0) (by
      intro x t X hx
      rw [ite_internal]
      exact rep_icond (rep_std _ ℝ) (rep_truthData _ _ (hx.eq_iff ((hb.reidx w).reidx t))) (hc.reidx t) (pz _))
  apply (m.eq_iff hc).mpr
  filter_upwards with k; simp
set_option maxHeartbeats 500000 in
lemma sum_add {f g:I→G.Integer}
    (hf:Legal f:=by assumption) (hg:Legal g:=by assumption):
    sum (λ i=>f i+g i)=sum f+sum g:=by
  apply real_inj; have:=G.small_hFinite I
  have:=Small.testable G I
  have lf:Legal (λ i=>f i+g i):=lF λ J _ h=>((legal_add J).app ((hf J).app h)).app ((hg J).app h)
  rw [real_sum lf,real_add,real_sum hf,real_sum hg]
  obtain ⟨r,hr⟩:=(show Legal (λ i=>real (f i)) by exact lF λ J _ h=>(legal_real J).app ((hf J).app h)).internal
  obtain ⟨s,hs⟩:=(show Legal (λ i=>real (g i)) by exact lF λ J _ h=>(legal_real J).app ((hg J).app h)).internal
  simp only [real_add,λ i=>congrFun hr i,λ i=>congrFun hs i]
  obtain ⟨j,Y,hi,q⟩:=finiteSample I
  obtain ⟨v,b,hb⟩:=(rep_arr hi (rep_std _ ℝ)).exists_rep r
  obtain ⟨w,c,hc⟩:=(rep_arr (hi.reidx v) (rep_std _ ℝ)).exists_rep s
  have h:=(hi.reidx v).reidx w
  have z:=λ k=>q (v (w k))
  have u:=sampleSum h z (λ i=>r i) (λ k=>b (w k))
    (λ _ t _ e=>rep_ieval (h.reidx t) (rep_std _ ℝ) ((hb.reidx w).reidx t) e)
  have l:=sampleSum h z (λ i=>s i) c
    (λ _ t _ e=>rep_ieval (h.reidx t) (rep_std _ ℝ) (hc.reidx t) e)
  have m:=sampleSum h z (λ i=>r i+s i) (λ k x=>b (w k) x+c k x)
    (λ _ t _ e=>pa (rep_ieval (h.reidx t) (rep_std _ ℝ) ((hb.reidx w).reidx t) e)
      (rep_ieval (h.reidx t) (rep_std _ ℝ) (hc.reidx t) e))
  apply (m.eq_iff (pa u l)).mpr
  filter_upwards with k; simp [Finset.sum_add_distrib]
private lemma spikeLaw [DecidableEq I] (i:I) (a:G.Integer):
    Legal (λ j:I=>if j=i then a else 0):=
  lF λ J _ h=>plot_ite
    ((((legal_internal_eq J).app (lA I J)).app h).app (lA i J))
    (lA a J) (lA (0:G.Integer) J)
lemma sum_ite_eq [DecidableEq I] (i:I) (a:G.Integer):
    sum (λ j=>if j=i then a else 0)=a:=by
  rw [sum_eq_single i _ (by simp +contextual) (spikeLaw i a),if_pos rfl]
open Classical in
def partSum (f:I→G.Integer) (p:IPred I):G.Integer:=
  sum (λ i=>if i∈p then f i else 0)
open Classical in
lemma legal_partSum:Legal (@partSum G):=
  lF λ _ _ h1=>pF λ _ r2 _ h2=>pF λ _ r3 _ h3=>pF λ W r4 _ h4=>((((legal_sum W).app (rX (rX (rX h1 r2) r3) r4)).app (rX (rX h2 r3) r4)).app (pF λ R r5 _ b=>plot_ite ((legal_truth R).app (((((legal_ieval R).app (rX (rX (rX (rX h1 r2) r3) r4) r5)).app (lA _ R)).app (rX h4 r5)).app b)) ((rX (rX h3 r4) r5).app b) (lA 0 R)))
@[simp] lemma partSum_emptyP (f:I→G.Integer):partSum f IPred.emptyP=0:=by simp [partSum]
@[simp] lemma partSum_fullP (f:I→G.Integer):partSum f IPred.fullP=sum f:=by simp [partSum]
lemma partSum_plus (f:I→G.Integer) {p:IPred I} {i:I} (hi:i ∉ p)
    (hf:Legal f:=by assumption):partSum f (IPred.plus i p)=f i+partSum f p:=by
  classical
  unfold partSum
  rw [←sum_ite_eq i (f i),←sum_add (spikeLaw i (f i))
    (show Legal (λ j=>if j∈p then f j else 0) from lF λ J _ a=>plot_ite ((legal_truth J).app ((iC p J).app a)) ((hf J).app a) (lA (0:G.Integer) J))]
  apply sum_congr; intro j
  by_cases h:j=i
  · subst j; simp [hi]
  · simp [h]
def posZ (a:(fixed ℤ)):(fixed ℕ):=(Lift.map (λ a=>a.toNat) a)
def pos (a:G.Integer):(fixed ℕ):=posZ a.val
lemma legal_pos:Legal (@pos G):=lF λ _ _ h=>Lift.plot_map Int.toNat (plot_val h)
lemma pos_real:(pos a:(fixed ℝ))=max (real a) 0:=by
  unfold pos real; generalize (a:(fixed ℤ))=z
  obtain ⟨j,Z,h⟩:=exists_rep_hy z
  apply ((phnat (Lift.rep_map Int.toNat h)).eq_iff (pmax (phint h) (pz _))).mpr
  filter_upwards with i; norm_cast; omega
lemma mod_pos:G.Mod (pos a):=by
  rw [pos_real]; exact a.real_mod.max G.mod_zero
instance small_pos:G.Small (HFin (pos a)):=small_hFin a.mod_pos
lemma real_pos_sum :
    real (sum (λ _:HFin (pos a)=>(1:G.Integer)))=pos a:=by
  rw [real_sum (lF λ J _ _=>lA 1 J)]; simp only [real_one]
  exact (show ∀ n:(fixed ℕ),hsum (λ _:HFin n=>1)=n by
    intro n
    obtain ⟨j,N,h⟩:=exists_rep_hy n
    have m:=sampleSum (rep_hfin h) (λ _=>inferInstance) (λ _=>1) (λ _ _=>1) (λ _ _ _ _=>po _)
    apply (m.eq_iff (phnat h)).mpr
    filter_upwards with i
    simp; rw [← @Nat.card_eq_fintype_card _ (Fintype.ofFinite _)]; simp) (pos a)
lemma pos_sub_neg :
    sum (λ _:HFin (pos a)=>(1:G.Integer)) -
    sum (λ _:HFin (pos (-a))=>(1:G.Integer))=a:=by
  apply real_inj
  rw [real_sub,real_pos_sum,real_pos_sum]
  rw [pos_real,pos_real,show real (-a)=-real a by simp [real]]
  rcases le_total 0 (real a) with h|h
  · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]
  · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),zero_sub,neg_neg]
end Integer
end NSA.Scale
namespace HX
open NSA
variable {G:Scale} {kx:Sig G} {C:HX G kx} {s:Obs G} {X Y Z:C.Obj}
namespace Obj
class Lucid (X:C.Obj):Prop where den (X):X.den=⊥
class Whole (X:C.Obj):Prop extends Lucid X where le (X) (U:C.Zone X.wire):U≤ X.num
instance [X.Lucid] [Y.Lucid]:Lucid (no_index ((HX.Obj.prod X Y))):=⟨by
  change X.den.prod Y.den=⊥
  apply Zone.ext; intro p; simp [Lucid.den X,Lucid.den Y,Pin.ext_iff]⟩
instance [X.Whole] [Y.Whole]:Whole (no_index ((HX.Obj.prod X Y))) where
  le U:=by
    change U≤ X.num.prod Y.num
    intro t z hz
    exact Zone.mem_prod.mpr ⟨Whole.le X _ (Zone.act_mem_image (Knobs.fst ..) hz),
      Whole.le Y _ (Zone.act_mem_image (Knobs.snd ..) hz)⟩
section
variable [X.Lucid] [Y.Lucid] [Z.Lucid]
lemma Lucid.dim (X:C.Obj) [X.Lucid]:X.dim=X.num.dim:=by
  simp [Obj.dim,Sub.dim,Lucid.den]
lemma Sub.dim_zone (U:X.Sub):U.dim=U.zone.dim:=by
  simp [Sub.dim,Lucid.den]
namespace El
def raw (x:X.El s):C.Pin s X.wire:=
  Obj.lift (λ p _=>p) (by simp [Lucid.den,sub_eq_zero]) x
@[simp] lemma raw_view (p:C.Pin s X.wire) (h):(X.view p h).raw=p:=rfl
@[simp] lemma raw_num (x:X.El s):((X.num).contains x.raw):=by
  induction x using El.ind; assumption
@[simp] lemma view_raw (x:X.El s):X.view _ x.raw_num=x:=by
  induction x using El.ind; rfl
lemma legal_raw:Legal (@raw G kx C s):=by
  (apply legal_fun; intro I X hX; apply plot_fun; intro wdI2 wdR2 l hl; have hX:=hX.reindex wdR2; let X:=λ i=>X (wdR2 i); apply plot_fun; intro wdI4 wdR4 x hx; have hX:=hX.reindex wdR4; let X:=λ i=>X (wdR4 i); have hl:=hl.reindex wdR4; let l:=λ i=>l (wdR4 i))
  obtain ⟨p,hp,h,rfl⟩:=plot_el hx
  exact hp
@[simp] lemma raw_inj {x y:X.El s}:x.raw=y.raw↔x=y:=by
  induction x using El.ind; induction y using El.ind; simp [Lucid.den,sub_eq_zero]
@[simp] lemma raw_zero:(0:X.El s).raw=0:=rfl
@[simp] lemma raw_add (x y:X.El s):(x+y).raw=x.raw+y.raw:=by
  induction x using El.ind; induction y using El.ind; rfl
@[simp] lemma raw_neg (x:X.El s):(-x).raw=-x.raw:=by
  induction x using El.ind; rfl
@[simp] lemma raw_sub (x y:X.El s):(x-y).raw=x.raw-y.raw:=by
  induction x using El.ind; induction y using El.ind; rfl
@[simp] lemma raw_fst (z:((HX.Obj.prod X Y)).El s):z.fst.raw=z.raw.fst:=by
  induction z using El.ind; rfl
@[simp] lemma raw_snd (z:((HX.Obj.prod X Y)).El s):z.snd.raw=z.raw.snd:=by
  induction z using El.ind; rfl
@[simp] lemma raw_pair (x:X.El s) (y:Y.El s):(x.pair y).raw=x.raw.pair y.raw:=by
  induction x using El.ind; induction y using El.ind; rfl
@[simp] lemma raw_hom {f} (h:Descends X Y f) (x:X.El s):
    (h.hom x).raw=C.act f x.raw:=by
  induction x using El.ind; simp
@[simp] lemma raw_sub_mem (x:X.El s) (U:X.Sub):((U.zone).contains x.raw)↔((U).contains x):=by
  induction x using El.ind; simp
end El
end
variable (X Y) [X.Whole] [Y.Whole]
def subzone (U:C.Zone X.wire):X.Sub:=
  ⟨U,by rw [Lucid.den]; exact bot_le,Whole.le X U⟩
lemma legal_subzone:Legal (@subzone G kx C):=by
  unfold subzone
  exact lF λ _ _ _ =>
    pF λ _ _ _ _=>pF λ _ _ _ h=>h
@[simp] lemma zone_subzone (U):(X.subzone U).zone=U:=rfl
@[simp] lemma dim_subzone (U):(X.subzone U).dim=U.dim:=Sub.dim_zone _
@[simp] lemma mem_subzone (U) (x:X.El s):((X.subzone U).contains x)↔((U).contains x.raw):=
  (El.raw_sub_mem x _).symm
lemma descends (f):Descends X Y f:=
  ⟨Whole.le Y _,by rw [Lucid.den X,Zone.image_bot]; exact bot_le⟩
def byMap (f:kx.Arr X.wire Y.wire):(Hom X Y):=(X.descends Y f).hom
lemma legal_byMap:Legal (@byMap G kx C):=by
  unfold byMap
  refine lF λ _ x h=>pF λ _ r y k=>pF λ _ u a _=>pF λ _ v b _=>pF λ W w f l=> ?_
  exact (((Descends.legal_hom.map (rX (rX (rX (rX h r) u) v) w)).app
    (rX (rX (rX k u) v) w)).app l).app (pP λ i=>@descends G kx C (x (r (u (v (w i))))) (y (u (v (w i)))) (a (v (w i))) (b (w i)) (f i))
@[simp] lemma raw_byMap (f) (x:X.El s):
    (X.byMap Y f x).raw=C.act f x.raw:=El.raw_hom _ _
@[simp] lemma zone_byMap_image (f) (U:X.Sub):
    ((X.byMap Y f).image U).zone=U.zone.image f:=by
  simp [byMap,Descends.zone_image,Lucid.den]
lemma byMap_comp (Z:C.Obj) [Z.Whole] (f) (g):
    X.byMap Z (Knobs.Arr.comp g f)=(Y.byMap Z g).comp (X.byMap Y f):=by
  apply Hom.ext; intro; rw [← El.raw_inj]; simp
@[simp] lemma byMap_id:X.byMap X (Knobs.id _)=Hom.id X:=rfl
@[simp] lemma byMap_zero:X.byMap Y 0=0:=rfl
@[simp] lemma byMap_add (f g):
    X.byMap Y (f+g)=X.byMap Y f+X.byMap Y g:=by
  apply Hom.ext; intro
  apply El.raw_inj.mp; rw [Hom.add_apply]; simp
end Obj
end HX
namespace HX
open NSA
variable {G:Scale} {kx:Sig G} {C:HX G kx} {s:Obs G} {I J K:NSA.Obj.{0}}
namespace Obj
abbrev pow (X:C.Obj) (I:NSA.Obj.{0}) [G.Small I]:C.Obj:=Obj.pi (λ _:I=>X)
lemma legal_pow:Legal (@pow G kx C):=by unfold pow; exact λ I=>pF λ J r x a=>pF λ J1 r x1 a1=>pF λ J2 r1 x2 a2=>pA (pA (pA (legal_pi J2) (rX a1 r1)) (pP λ i=>x2 i)) (pF λ J3 r2 x3 a3=>pA (Plot.asLegal a J3) (pA (iC r J3) (pA (iC r1 J3) (pA (iC r2 J3) (plot_id J3)))))
abbrev Sub.pow {X:C.Obj} (U:X.Sub) (I:NSA.Obj.{0}) [G.Small I]:(X.pow I).Sub:=
  .pi λ _=>U
lemma Sub.legal_pow:Legal (@Sub.pow G kx C):=by unfold Sub.pow; exact λ I=>pF λ J r x a=>pF λ J1 r x1 a1=>pF λ J2 r1 x2 a2=>pF λ J3 r2 x3 a3=>pA (pA (pA (pA (legal_pi J3) (rX a2 r2)) (pP λ i=>x3 i)) (pF λ J4 r3 x4 a4=>pA (Plot.asLegal a J4) (pA (iC r J4) (pA (iC r1 J4) (pA (iC r2 J4) (pA (iC r3 J4) (plot_id J4))))))) (pF λ J4 r3 x4 a=>pA (Plot.asLegal a1 J4) (pA (iC r1 J4) (pA (iC r2 J4) (pA (iC r3 J4) (plot_id J4)))))
end Obj
namespace Hom
open Obj
variable {X Y Z:C.Obj}
def pow (f:(Hom X Y)) (I:NSA.Obj.{0}) [G.Small I]:(Hom (X.pow I) (Y.pow I)):=
  block λ _=>f
lemma legal_pow:Legal (@pow G kx C):=by unfold pow; exact λ I=>pF λ J r x a=>pF λ J1 r x1 a1=>pF λ J2 r1 x2 a2=>pF λ J3 r2 x3 a3=>pF λ J4 r3 x4 a4=>pA (pA (pA (pA (pA (legal_block J4) (rX a3 r3)) (pP λ i=>x4 i)) (pF λ J5 r4 x5 a5=>pA (Plot.asLegal a J5) (pA (iC r J5) (pA (iC r1 J5) (pA (iC r2 J5) (pA (iC r3 J5) (pA (iC r4 J5) (plot_id J5)))))))) (pF λ J r x a=>pA (Plot.asLegal a1 J) (pA (iC r1 J) (pA (iC r2 J) (pA (iC r3 J) (pA (iC r J) (plot_id J))))))) (pF λ J5 r4 x5 a=>pA (Plot.asLegal a2 J5) (pA (iC r2 J5) (pA (iC r3 J5) (pA (iC r4 J5) (plot_id J5)))))
variable [G.Small I] [G.Small J] [G.Small K] {A:I→C.Obj} {B:J→C.Obj} {D:K→C.Obj}
@[simp] lemma eval_pow (f:(Hom X Y)) (x:(X.pow I).El s) (i:I):
    (f.pow I x).eval i=f (x.eval i):=by
  apply eval_block <;> exact lF λ W _ _=>lA _ W
@[simp] lemma pow_single (f:(Hom X Y)) (x:X.El s) (i:I):
    f.pow I (single (λ _=>X) i x)=single (λ _=>Y) i (f x):=by
  apply block_single <;> exact lF λ W _ _=>lA _ W
lemma pow_comp (g:(Hom Y Z)) (f:(Hom X Y)):
    (g.pow I).comp (f.pow I)=(g.comp f).pow I:=by apply Hom.ext; intro x; apply El.pi_ext; intro i; simp [eval_pow]
@[simp] lemma pow_id:(id X).pow I=id _:=by apply Hom.ext; intro x; apply El.pi_ext; intro i; simp [eval_pow]
@[simp] lemma pow_zero:(0:(Hom X Y)).pow I=0:=by apply Hom.ext; intro x; apply El.pi_ext; intro i; simp [eval_pow]
lemma pow_add (f g:(Hom X Y)):(f+g).pow I=f.pow I+g.pow I:=by apply Hom.ext; intro x; apply El.pi_ext; intro i; simp [eval_pow]
lemma pow_neg (f:(Hom X Y)):(-f).pow I=-(f.pow I):=by apply Hom.ext; intro x; apply El.pi_ext; intro i; simp [eval_pow]
lemma pow_sub (f g:(Hom X Y)):(f-g).pow I=f.pow I-g.pow I:=by apply Hom.ext; intro x; apply El.pi_ext; intro i; simp [eval_pow]
@[simp] lemma pow_preimage (f:(Hom X Y)) (V:Y.Sub):
    (f.pow I).preimage (V.pow I)=(f.preimage V).pow I:=by
  apply preimage_block_pi <;> exact lF λ W _ _=>lA _ W
@[simp] lemma pow_image (f:(Hom X Y)) (U:X.Sub):
    (f.pow I).image (U.pow I)=(f.image U).pow I:=by
  apply image_block_pi <;> exact lF λ W _ _=>lA _ W
@[simp] lemma pow_ker (f:(Hom X Y)):(f.pow I).ker=f.ker.pow I:=by
  apply ker_block <;> exact lF λ W _ _=>lA _ W
@[simp] lemma pow_range (f:(Hom X Y)):(f.pow I).range=f.range.pow I:=by
  apply range_block <;> exact lF λ W _ _=>lA _ W
def matrix (m:∀ j i,(Hom (A i) (B j))):(Hom ((Obj.pi A)) ((Obj.pi B))):=
  pi λ j=>copi (m j)
lemma legal_matrix:Legal (@matrix G kx C):=by unfold matrix; exact λ I=>pF λ J r x a=>pF λ J1 r x1 a1=>pF λ J2 r1 x2 a2=>pF λ J3 r2 x3 a3=>pF λ J4 r3 x4 a4=>pF λ J5 r4 x5 a5=>pF λ J6 r5 x6 a6=>pA (pA (pA (pA (pA (legal_pi J6) (rX (rX (rX (rX (rX a1 r1) r2) r3) r4) r5)) (pP λ i=>x3 (ieval r3 (ieval r4 (ieval r5 i))))) (pA (pA (pA (Obj.legal_pi J6) (rX (rX (rX (rX (rX (rX a r) r1) r2) r3) r4) r5)) (pP λ i=>x2 (ieval r2 (ieval r3 (ieval r4 (ieval r5 i)))))) (rX (rX a4 r4) r5))) (rX a5 r5)) (pF λ J7 r6 x7 a7=>pA (pA (pA (pA (pA (legal_copi J7) (rX (rX (rX (rX (rX (rX (rX a r) r1) r2) r3) r4) r5) r6)) (pP λ i=>x2 (ieval r2 (ieval r3 (ieval r4 (ieval r5 (ieval r6 i))))))) (pA (rX (rX a5 r5) r6) a7)) (rX (rX (rX a4 r4) r5) r6)) (pA (rX a6 r6) a7))
def entry (f:(Hom ((Obj.pi A)) ((Obj.pi B)))) (j:J) (i:I):(Hom (A i) (B j)):=
  (eval B j).comp (f.comp (single A i))
lemma legal_entry:Legal (@entry G kx C):=by unfold entry; exact λ I=>pF λ J r x a=>pF λ J1 r x1 a1=>pF λ J2 r1 x2 a2=>pF λ J3 r2 x3 a3=>pF λ J4 r3 x4 a4=>pF λ J5 r4 x5 a5=>pF λ J6 r5 x6 a6=>pF λ J7 r6 x7 a7=>pF λ J8 r7 x8 a8=>pA (pA (pA (pA (pA (legal_comp J8) (pA (rX (rX (rX (rX a4 r4) r5) r6) r7) a8)) (pA (pA (pA (Obj.legal_pi J8) (rX (rX (rX (rX (rX (rX (rX a1 r1) r2) r3) r4) r5) r6) r7)) (pP λ i=>x3 (ieval r3 (ieval r4 (ieval r5 (ieval r6 (ieval r7 i))))))) (pF λ J r x a=>pA (rX (rX (rX (rX a5 r5) r6) r7) r) a))) (pA (rX (rX (rX a5 r5) r6) r7) (rX a7 r7))) (pA (pA (pA (pA (legal_eval J8) (rX (rX (rX (rX (rX (rX (rX a1 r1) r2) r3) r4) r5) r6) r7)) (pP λ i=>x3 (ieval r3 (ieval r4 (ieval r5 (ieval r6 (ieval r7 i))))))) (rX (rX (rX a5 r5) r6) r7)) (rX a7 r7))) (pA (pA (pA (pA (pA (legal_comp J8) (pA (rX (rX (rX (rX a4 r4) r5) r6) r7) a8)) (pA (pA (pA (Obj.legal_pi J8) (rX (rX (rX (rX (rX (rX (rX (rX a r) r1) r2) r3) r4) r5) r6) r7)) (pP λ i=>x2 (ieval r2 (ieval r3 (ieval r4 (ieval r5 (ieval r6 (ieval r7 i)))))))) (rX (rX (rX (rX a4 r4) r5) r6) r7))) (pA (pA (pA (Obj.legal_pi J8) (rX (rX (rX (rX (rX (rX (rX a1 r1) r2) r3) r4) r5) r6) r7)) (pP λ i=>x3 (ieval r3 (ieval r4 (ieval r5 (ieval r6 (ieval r7 i))))))) (rX (rX (rX a5 r5) r6) r7))) (rX (rX a6 r6) r7)) (pA (pA (pA (pA (legal_single J8) (rX (rX (rX (rX (rX (rX (rX (rX a r) r1) r2) r3) r4) r5) r6) r7)) (pP λ i=>x2 (ieval r2 (ieval r3 (ieval r4 (ieval r5 (ieval r6 (ieval r7 i)))))))) (rX (rX (rX (rX a4 r4) r5) r6) r7)) a8))
variable {m:∀ j i,(Hom (A i) (B j))}
lemma eval_matrix [s.q.Small I] {x:(Obj.pi A).El s} {j:J}
    (hA:Legal A:=by assumption) (hB:Legal B:=by assumption) (hm:Legal m:=by assumption):
    (matrix m x).eval j=Obj.El.sum (λ i=>m j i (x.eval i)):=by rw [matrix, eval_pi (hA:=hB) (hf:=λ I1=>pF λ J1 r x a=>pA (pA (pA (pA (pA (legal_copi J1) (lA I J1)) (pP λ i=>‹Scale.Small G I›)) (pA (hB J1) a)) (hA J1)) (pA (hm J1) a)), copi_apply (hA:=hA) (hf:=λ I1=>pA (hm I1) (lA j I1))]
@[simp] lemma eval_matrix_single {j:J} {i:I} {x:(A i).El s}
    (hA:Legal A:=by assumption) (hB:Legal B:=by assumption) (hm:Legal m:=by assumption):
    (matrix m (single A i x)).eval j=m j i x:=by rw [matrix, eval_pi (hA:=hB) (hf:=λ I1=>pF λ J1 r x a=>pA (pA (pA (pA (pA (legal_copi J1) (lA I J1)) (pP λ i=>‹Scale.Small G I›)) (pA (hB J1) a)) (hA J1)) (pA (hm J1) a)), copi_single (hA:=hA) (hf:=λ I1=>pA (hm I1) (lA j I1))]
variable (f g:(Hom ((Obj.pi A)) ((Obj.pi B)))) (j:J) (i:I)
lemma entry_apply (x:(A i).El s):
    f.entry j i x=(f (single A i x)).eval j:=by simp [entry]
@[simp] lemma entry_zero:(0:(Hom (Obj.pi A) (Obj.pi B))).entry j i=0:=by
  apply Hom.ext; intro x; simp [entry_apply]
@[simp] lemma entry_add:(f+g).entry j i=f.entry j i+g.entry j i:=by
  apply Hom.ext; intro x; simp [entry_apply]
@[simp] lemma entry_neg:(-f).entry j i=-(f.entry j i):=by
  apply Hom.ext; intro x; simp [entry_apply]
@[simp] lemma entry_sub:(f-g).entry j i=f.entry j i-g.entry j i:=by
  apply Hom.ext; intro x; simp [entry_apply]
@[simp] lemma entry_id_self (hA:Legal A:=by assumption):
    (id (Obj.pi A)).entry i i=id _:=by apply Hom.ext; intro x; rw [entry_apply,id_apply,eval_single_self hA,id_apply]
@[simp] lemma entry_id_of_ne {i' i:I} (h:i' ≠ i) (hA:Legal A:=by assumption):
    (id (Obj.pi A)).entry i' i=0:=by apply Hom.ext; intro x; rw [entry_apply,id_apply,eval_single_of_ne h hA,zero_apply]
lemma entry_id [DecidableEq I] {i' i:I} :
    (id (X.pow I)).entry i' i=if i'=i then id X else 0:=by
  split
  · subst i'; rw [entry_id_self (hA:=lF λ J _ _=>lA X J)]
  · rw [entry_id_of_ne (hA:=lF λ J _ _=>lA X J) ‹_›]
lemma entry_ext {f g:(Hom ((Obj.pi A)) ((Obj.pi B)))}
    (h:∀ j i,f.entry j i=g.entry j i) (hA:Legal A:=by assumption):f=g:=
  pi_left_ext (hA:=hA) λ i=>pi_ext (λ j=>h j i)
@[simp] lemma entry_matrix {j:J} {i:I}
    (hA:Legal A:=by assumption) (hB:Legal B:=by assumption) (hm:Legal m:=by assumption):
    (matrix m).entry j i=m j i:=by apply Hom.ext; intro x; rw [entry_apply,eval_matrix_single hA hB hm]
@[simp] lemma matrix_entry {f:(Hom ((Obj.pi A)) ((Obj.pi B)))}
    (hA:Legal A:=by assumption) (hB:Legal B:=by assumption):matrix f.entry=f:=
  entry_ext (hA:=hA) λ _ _=>entry_matrix (hA:=hA) (hB:=hB) (hm:=λ I1=>pA (pA (pA (pA (pA (pA (pA (legal_entry I1) (lA I I1)) (lA J I1)) (pP λ i=>‹Scale.Small G I›)) (pP λ i=>‹Scale.Small G J›)) (hA I1)) (hB I1)) (lA f I1)) ..
lemma eval_eq [s.q.Small I] (x:(Obj.pi A).El s)
    (hA:Legal A:=by assumption) (hB:Legal B:=by assumption):
    (f x).eval j=Obj.El.sum (λ i=>f.entry j i (x.eval i)):=by rw [← eval_matrix (hA:=hA) (hB:=hB) (hm:=λ I1=>pA (pA (pA (pA (pA (pA (pA (legal_entry I1) (lA I I1)) (lA J I1)) (pP λ i=>‹Scale.Small G I›)) (pP λ i=>‹Scale.Small G J›)) (hA I1)) (hB I1)) (lA f I1)), matrix_entry (hA:=hA) (hB:=hB)]
lemma entry_comp {g:(Hom (Obj.pi B) (Obj.pi D))} {f:(Hom (Obj.pi A) (Obj.pi B))} {k:K} {i:I}
    (hA:Legal A:=by assumption) (hB:Legal B:=by assumption) (hD:Legal D:=by assumption):
    (g.comp f).entry k i=Hom.sum (λ j=>(g.entry k j).comp (f.entry j i)):=by
  apply Hom.ext; intro x
  rw [entry_apply, comp_apply, g.eval_eq (hA:=hB) (hB:=hD), sum_apply (hf:=λ I1=>pF λ J1 r x a=>pA (pA (pA (pA (pA (legal_comp J1) (lA (A i) J1)) (pA (hB J1) a)) (lA (D k) J1)) (pA (pA (pA (pA (pA (pA (pA (pA (pA (legal_entry J1) (lA J J1)) (lA K J1)) (pP λ i=>‹Scale.Small G J›)) (pP λ i=>‹Scale.Small G K›)) (hB J1)) (hD J1)) (lA g J1)) (lA k J1)) a)) (pA (pA (pA (pA (pA (pA (pA (pA (pA (legal_entry J1) (lA I J1)) (lA J J1)) (pP λ i=>‹Scale.Small G I›)) (pP λ i=>‹Scale.Small G J›)) (hA J1)) (hB J1)) (lA f J1)) a) (lA i J1)))]
  simp [entry_apply]
lemma matrix_comp {n:∀ k j,(Hom (B j) (D k))}
    (hA:Legal A:=by assumption) (hB:Legal B:=by assumption) (hD:Legal D:=by assumption)
    (hm:Legal m:=by assumption) (hn:Legal n:=by assumption):
    (matrix n).comp (matrix m)=matrix λ k i=>Hom.sum (λ j=>(n k j).comp (m j i)):=by
  refine entry_ext λ k i=> ?_
  rw [entry_comp (hA:=hA) (hB:=hB) (hD:=hD), entry_matrix (hA:=hA) (hB:=hD) (hm:=λ I1=>pF λ J1 r x a=>pF λ J2 r x1 a1=>pA (pA (pA (pA (pA (legal_sum J2) (lA J J2)) (pP λ i=>‹Scale.Small G J›)) (pA (hA J2) a1)) (pA (hD J2) (rX a r))) (pF λ J3 r1 x2 a2=>pA (pA (pA (pA (pA (legal_comp J3) (pA (hA J3) (rX a1 r1))) (pA (hB J3) a2)) (pA (hD J3) (rX (rX a r) r1))) (pA (pA (hn J3) (rX (rX a r) r1)) a2)) (pA (pA (hm J3) a2) (rX a1 r1))))]
  simp only [entry_matrix hB hD hn,entry_matrix hA hB hm]
@[simp] lemma entry_pow_comp (g:(Hom Y Z)) (f:(Hom (Obj.pi A) (Y.pow J))):
    ((g.pow J).comp f).entry j i=g.comp (f.entry j i):=by apply Hom.ext; intro x; simp [entry_apply]
@[simp] lemma entry_comp_pow (g:(Hom (Y.pow I) (Obj.pi B))) (f:(Hom X Y)):
    (g.comp (f.pow I)).entry j i=(g.entry j i).comp f:=by apply Hom.ext; intro x; simp [entry_apply]
lemma entry_pow [DecidableEq I] (f:(Hom X Y)) {i' i:I} :
    (f.pow I).entry i' i=if i'=i then f else 0:=by
  apply Hom.ext; intro x; rw [entry_apply,pow_single,eval_single]; split <;> simp
@[simp] lemma entry_block_comp {D:J→C.Obj} {g:∀ j,(Hom (B j) (D j))} {f:(Hom (Obj.pi A) (Obj.pi B))}
    {j:J} {i:I}
    (hB:Legal B:=by assumption) (hD:Legal D:=by assumption) (hg:Legal g:=by assumption):
    ((block g).comp f).entry j i=(g j).comp (f.entry j i):=by
  apply Hom.ext; intro x; rw [entry_apply,comp_apply,eval_block hB hD hg,comp_apply,entry_apply]
@[simp] lemma entry_comp_block {D:I→C.Obj} {g:(Hom (Obj.pi D) (Obj.pi B))} {f:∀ i,(Hom (A i) (D i))}
    {j:J} {i:I}
    (hA:Legal A:=by assumption) (hD:Legal D:=by assumption) (hf:Legal f:=by assumption):
    (g.comp (block f)).entry j i=(g.entry j i).comp (f i):=by
  apply Hom.ext; intro x; rw [entry_apply,comp_apply,block_single hA hD hf,comp_apply,entry_apply]
end Hom
end HX
namespace HX
open NSA
variable {G:Scale} {kx:Sig G} {C:HX G kx} {s:Obs G} {I J K:NSA.Obj.{0}}
variable {X Y Z:C.Obj} {A B:I→C.Obj} {f:(Hom X Y)}
abbrev Spell (f:(Hom X Y)):=
  {u:kx.Arr X.wire Y.wire // ∃ h:Descends X Y u,h.hom=f}
namespace Spell
lemma desc (p:Spell f):Descends X Y p.val:=p.prop.choose
lemma hom (p:Spell f):p.desc.hom=f:=p.prop.choose_spec
def ofDesc {u} (h:Descends X Y u):Spell h.hom:=
  ⟨u,h,rfl⟩
def id (X:C.Obj):Spell (Hom.id X):=ofDesc (Descends.id X)
def zero (X Y:C.Obj):Spell (0:(Hom X Y)):=ofDesc (Descends.zero X Y)
def fst (X Y:C.Obj):Spell (Hom.fst X Y):=ofDesc (Descends.fst X Y)
def snd (X Y:C.Obj):Spell (Hom.snd X Y):=ofDesc (Descends.snd X Y)
def move {g:(Hom X Y)} (p:Spell f) (h:f=g):Spell g:=
  ⟨p.val,p.desc,p.hom.trans h⟩
def comp {g:(Hom Y Z)} (q:Spell g) (p:Spell f):Spell (g.comp f):=
  ⟨_,q.desc.comp p.desc,by
    conv_rhs=>rw [←p.hom,←q.hom]
    apply Hom.ext; intro x
    induction x using Obj.El.ind; simp⟩
def pair {g:(Hom X Z)} (p:Spell f) (q:Spell g):Spell (f.pair g):=
  ⟨_,p.desc.pair q.desc,by
    conv_rhs=>rw [←p.hom,←q.hom]
    apply Hom.ext; intro x; apply Obj.El.ext
    · induction x using Obj.El.ind; simp
    · induction x using Obj.El.ind; simp⟩
def add {g:(Hom X Y)} (p:Spell f) (q:Spell g):Spell (f+g):=
  ⟨_,p.desc.add q.desc,by
    conv_rhs=>rw [←p.hom,←q.hom]
    apply Hom.ext; intro x
    induction x using Obj.El.ind; simp⟩
def neg (p:Spell f):Spell (-f):=
  ⟨_,p.desc.neg,by
    conv_rhs=>rw [←p.hom]
    apply Hom.ext; intro x
    induction x using Obj.El.ind; simp⟩
variable [G.Small I]
def pi {v:∀ i,(Hom X (A i))} (p:∀ i,Spell (v i))
    (hA:Legal A:=by assumption) (hp:Legal p:=by assumption):Spell (Hom.pi v):=
  let hu:Legal (λ i=>(p i).val):=lF λ J _ ht=>plot_val (pA (hp J) ht)
  ⟨_,Descends.tuple (hA:=hA) (hf:=hu) (λ i=>(p i).desc),by
    rw [Descends.hom_tuple (hA:=hA) (hf:=hu) (λ i=>(p i).desc)]
    simp only [hom]⟩
def block {v:∀ i,(Hom (A i) (B i))} (p:∀ i,Spell (v i))
    (hA:Legal A:=by assumption) (hB:Legal B:=by assumption)
    (hp:Legal p:=by assumption):Spell (Hom.block v):=
  let hu:Legal (λ i=>(p i).val):=lF λ J _ ht=>plot_val (pA (hp J) ht)
  ⟨_,Descends.block (hA:=hA) (hB:=hB) (hf:=hu) (λ i=>(p i).desc),by
    rw [Descends.hom_block (hA:=hA) (hB:=hB) (hf:=hu) (λ i=>(p i).desc)]
    simp only [hom]⟩
def eval (A:I→C.Obj) (i:I):Spell (Hom.eval A i):=ofDesc (Descends.eval A i)
def single (A:I→C.Obj) (i:I) (hA:Legal A:=by assumption):
    Spell (Hom.single A i):=
  (ofDesc (Descends.single (hA:=hA) A i)).move (Descends.hom_single hA)
def codiag (I:NSA.Obj.{0}) [G.Small I] (X:C.Obj):Spell (Hom.codiag I X):=
  ofDesc (Descends.codiag I X)
lemma legal_ofDesc:Legal (@ofDesc G kx C):=
  lF λ _ _ h1=>pF λ _ r2 _ h2=>pF λ _ r3 _ h3=>pF λ W r4 _ h4=>(rX h3 r4)
lemma legal_id:Legal (@id G kx C):=
  lF λ W _ h1=>((Knobs.Coherent.legal_id W).app ((Obj.legal_wire W).app h1))
lemma legal_zero:Legal (@zero G kx C):=
  lF λ _ _ h1=>pF λ W r2 _ h2=>(((Knobs.Coherent.legal_zero W).app ((Obj.legal_wire W).app (rX h1 r2))).app ((Obj.legal_wire W).app h2))
lemma legal_fst:Legal (@fst G kx C):=
  lF λ _ _ h1=>pF λ W r2 _ h2=>(((Knobs.Coherent.legal_fst W).app ((Obj.legal_wire W).app (rX h1 r2))).app ((Obj.legal_wire W).app h2))
lemma legal_snd:Legal (@snd G kx C):=
  lF λ _ _ h1=>pF λ W r2 _ h2=>(((Knobs.Coherent.legal_snd W).app ((Obj.legal_wire W).app (rX h1 r2))).app ((Obj.legal_wire W).app h2))
lemma legal_move:Legal (@move G kx C):=
  lF λ _ _ h1=>pF λ _ r2 _ h2=>pF λ _ r3 _ h3=>pF λ _ r4 _ h4=>pF λ _ r5 _ h5=>pF λ W r6 _ h6=>(plot_val (rX h5 r6))
lemma legal_comp:Legal (@comp G kx C):=
  lF λ _ _ h1=>pF λ _ r2 _ h2=>pF λ _ r3 _ h3=>pF λ _ r4 _ h4=>pF λ _ r5 _ h5=>pF λ _ r6 _ h6=>pF λ W r7 _ h7=>((((((Knobs.Coherent.legal_comp W).app ((Obj.legal_wire W).app (rX (rX (rX (rX (rX (rX h1 r2) r3) r4) r5) r6) r7))).app ((Obj.legal_wire W).app (rX (rX (rX (rX (rX h2 r3) r4) r5) r6) r7))).app ((Obj.legal_wire W).app (rX (rX (rX (rX h3 r4) r5) r6) r7))).app (plot_val (rX h6 r7))).app (plot_val h7))
lemma legal_pair:Legal (@pair G kx C):=
  lF λ _ _ h1=>pF λ _ r2 _ h2=>pF λ _ r3 _ h3=>pF λ _ r4 _ h4=>pF λ _ r5 _ h5=>pF λ _ r6 _ h6=>pF λ W r7 _ h7=>((((((Knobs.Coherent.legal_pair W).app ((Obj.legal_wire W).app (rX (rX (rX (rX (rX h2 r3) r4) r5) r6) r7))).app ((Obj.legal_wire W).app (rX (rX (rX (rX h3 r4) r5) r6) r7))).app ((Obj.legal_wire W).app (rX (rX (rX (rX (rX (rX h1 r2) r3) r4) r5) r6) r7))).app (plot_val (rX h6 r7))).app (plot_val h7))
lemma legal_add:Legal (@add G kx C):=
  lF λ _ _ h1=>pF λ _ r2 _ h2=>pF λ _ r3 _ h3=>pF λ _ r4 _ h4=>pF λ _ r5 _ h5=>pF λ W r6 _ h6=>(((((Knobs.Coherent.legal_hadd W).app ((Obj.legal_wire W).app (rX (rX (rX (rX (rX h1 r2) r3) r4) r5) r6))).app ((Obj.legal_wire W).app (rX (rX (rX (rX h2 r3) r4) r5) r6))).app (plot_val (rX h5 r6))).app (plot_val h6))
lemma legal_neg:Legal (@neg G kx C):=
  lF λ _ _ h1=>pF λ _ r2 _ h2=>pF λ _ r3 _ h3=>pF λ W r4 _ h4=>((((Knobs.Coherent.legal_neg W).app ((Obj.legal_wire W).app (rX (rX (rX h1 r2) r3) r4))).app ((Obj.legal_wire W).app (rX (rX h2 r3) r4))).app (plot_val h4))
lemma legal_pi:Legal (@pi G kx C):=
  lF λ _ _ h1=>pF λ _ r2 _ h2=>pF λ _ r3 _ h3=>pF λ _ r4 _ h4=>pF λ _ r5 _ h5=>pF λ _ r6 _ h6=>pF λ _ r7 _ h7=>pF λ W r8 _ h8=>((((((Knobs.Coherent.legal_tuple W).app ((Obj.legal_wire W).app (rX (rX (rX (rX (rX (rX h2 r3) r4) r5) r6) r7) r8))).app (rX (rX (rX (rX (rX (rX (rX h1 r2) r3) r4) r5) r6) r7) r8)).app (pP λ _=>kx.arity)).app (pF λ R r _ b=>((Obj.legal_wire R).app ((rX (rX (rX (rX (rX (rX h3 r4) r5) r6) r7) r8) r).app b)))).app (pF λ R r _ b=>(plot_val ((rX (rX (rX h6 r7) r8) r).app b))))
lemma legal_block:Legal (@block G kx C):=
  lF λ _ _ h1=>pF λ _ r2 _ h2=>pF λ _ r3 _ h3=>pF λ _ r4 _ h4=>pF λ _ r5 _ h5=>pF λ _ r6 _ h6=>pF λ _ r7 _ h7=>pF λ _ r8 _ h8=>pF λ W r9 _ h9=>((((((Knobs.legal_block W).app (rX (rX (rX (rX (rX (rX (rX (rX h1 r2) r3) r4) r5) r6) r7) r8) r9)).app (pP λ _=>kx.arity)).app (pF λ R r _ b=>((Obj.legal_wire R).app ((rX (rX (rX (rX (rX (rX (rX (rX h2 r3) r4) r5) r6) r7) r8) r9) r).app b)))).app (pF λ R r _ b=>((Obj.legal_wire R).app ((rX (rX (rX (rX (rX (rX (rX h3 r4) r5) r6) r7) r8) r9) r).app b)))).app (pF λ R r _ b=>(plot_val ((rX (rX (rX (rX h6 r7) r8) r9) r).app b))))
lemma legal_eval:Legal (@eval G kx C):=
  lF λ _ _ h1=>pF λ _ r2 _ h2=>pF λ _ r3 _ h3=>pF λ W r4 _ h4=>(((((Knobs.Coherent.legal_eval W).app (rX (rX (rX h1 r2) r3) r4)).app (pP λ _=>kx.arity)).app (pF λ R r _ b=>((Obj.legal_wire R).app ((rX (rX h3 r4) r).app b)))).app h4)
lemma legal_single:Legal (@single G kx C):=
  lF λ _ _ h1=>pF λ _ r2 _ h2=>pF λ _ r3 A h3=>pF λ _ r4 _ h4=>pF λ W r5 _ h5=>(((((Knobs.Coherent.legal_single W).app (rX (rX (rX (rX h1 r2) r3) r4) r5)).app (pP λ _=>kx.arity)).app (plot_fun (f:=λ i x=>(A (ieval r4 (ieval r5 i)) x).wire) λ R r _ b=>((Obj.legal_wire R).app ((rX (rX (rX h3 r4) r5) r).app b)))).app (rX h4 r5))
lemma legal_codiag:Legal (@codiag G kx C):=
  lF λ _ _ h1=>pF λ _ r2 _ h2=>pF λ W r3 _ h3=>((((Knobs.legal_codiag W).app (rX (rX h1 r2) r3)).app (pP λ _=>kx.arity)).app ((Obj.legal_wire W).app h3))
end Spell
end HX
namespace HX
open NSA
variable {G:Scale} {kx:Sig G} {C:HX G kx} {s:Obs G} {I J K:NSA.Obj.{0}}
namespace Hom
open Obj
variable {X Y:C.Obj}
lemma range_bot_iff {f:(Hom X Y)}:f.range=⊥↔f=0:=by
  constructor
  · intro h; apply Hom.ext; intro x; simpa only [h,Sub.mem_bot,zero_apply] using f.apply_mem_range x
  · rintro rfl; apply Sub.ext; intro x; simp [mem_range,Sub.mem_bot,eq_comm]
lemma rank_eq_zero {f:(Hom X Y)}:f.rank=0↔f=0:=by
  rw [rank,Sub.dim_eq_zero,range_bot_iff]
lemma rank_zero:(0:(Hom X Y)).rank=0:=rank_eq_zero.2 rfl
variable [G.Small I]
open Classical in
def partSum (f:I→(Hom X Y)) (p:IPred I):(Hom X Y):=
  Hom.sum (λ i=>if i∈p then f i else 0)
open Classical in
lemma legal_partSum:Legal (@partSum G kx C):=
  lF λ _ _ h1=>pF λ _ r2 _ h2=>pF λ _ r3 _ h3=>pF λ _ r4 _ h4=>pF λ _ r5 _ h5=>pF λ W r6 _ h6=>((((((legal_sum W).app (rX (rX (rX (rX (rX h1 r2) r3) r4) r5) r6)).app (rX (rX h4 r5) r6)).app (rX (rX (rX (rX h2 r3) r4) r5) r6)).app (rX (rX (rX h3 r4) r5) r6)).app (pF λ R r7 _ b=>plot_ite ((legal_truth R).app (((((legal_ieval R).app (rX (rX (rX (rX (rX (rX h1 r2) r3) r4) r5) r6) r7)).app (lA _ R)).app (rX h6 r7)).app b)) ((rX (rX h5 r6) r7).app b) (((legal_zero R).app (rX (rX (rX (rX (rX h2 r3) r4) r5) r6) r7)).app (rX (rX (rX (rX h3 r4) r5) r6) r7))))
@[simp] lemma partSum_emptyP (f:I→(Hom X Y)):partSum f IPred.emptyP=0:=by simp [partSum]
@[simp] lemma partSum_fullP (f:I→(Hom X Y)):partSum f IPred.fullP=sum f:=by simp [partSum]
lemma partSum_plus (f:I→(Hom X Y)) {p:IPred I} {i:I} (hi:i ∉ p)
    (hf:Legal f:=by assumption):partSum f (IPred.plus i p)=f i+partSum f p:=by
  classical
  unfold partSum
  rw [←sum_ite_eq i f,←sum_add
    (hf:=lF λ J _ a=>plot_ite ((((legal_internal_eq J).app (lA I J)).app a).app (lA i J)) ((hf J).app a) (lA 0 J))
    (hg:=lF λ J _ a=>plot_ite ((legal_truth J).app ((iC p J).app a)) ((hf J).app a) (lA 0 J))]
  apply sum_congr; intro j
  by_cases h:j=i
  · subst j; simp [hi]
  · simp [h]
lemma ipred_constant (u:IPred I→(Hom X Y))
    (step:∀ p i,i ∉ p→u (IPred.plus i p)=u p)
    (hu:Legal u:=by assumption):u IPred.fullP=u IPred.emptyP:=by
  have h:=ipred_telescope (λ p=>(u p-u IPred.emptyP).rank)
    (λ p i hi=> by rw [step p i hi])
    (lF λ J _ a=>(((legal_rank J).app (lA X J)).app (lA Y J)).app
      (((((legal_sub J).app (lA X J)).app (lA Y J)).app ((hu J).app a)).app (lA (u IPred.emptyP) J)))
  rw [sub_self,rank_zero] at h
  exact sub_eq_zero.mp (rank_eq_zero.mp (le_antisymm h (rank_nonneg _)))
lemma sum_of_steps (u:IPred I→(Hom X Y)) (f:I→(Hom X Y))
    (step:∀ p i,i ∉ p→u (IPred.plus i p)=f i+u p)
    (hu:Legal u:=by assumption) (hf:Legal f:=by assumption):
    u IPred.fullP=sum f+u IPred.emptyP:=by
  have h:=ipred_constant (λ p=>u p-partSum f p)
    (λ p i hi=> by rw [step p i hi,partSum_plus f hi,add_sub_add_left_eq_sub])
    (lF λ J _ a=>((((legal_sub J).app (lA X J)).app (lA Y J)).app ((hu J).app a)).app
      (((((((legal_partSum J).app (lA I J)).app (lA X J)).app (lA Y J)).app (pP λ _=>‹G.Small I›)).app (hf J)).app a))
  rw [partSum_fullP,partSum_emptyP,sub_zero] at h
  exact sub_eq_iff_eq_add'.mp h
end Hom
end HX
end RankCircuits
namespace EllipticRank.Low
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
open Obj
variable {G:Scale} {K:Sig G} {C:HX G K} {A B:K.Wire}
structure Band (C:HX G K) (A:K.Wire) where
  n:C.Zone A
  d:C.Zone A
  le:d≤ n
namespace Band
abbrev obj (X:Band C A):C.Obj:=⟨A,X.n,X.d,X.le⟩
instance:Law (Band C A) (C.zoneSpace.prod C.zoneSpace):=
  Law.pull (λ X=>(X.n,X.d))
instance:AllLegal (Band C A):=⟨λ X=>(show Legal (X.n,X.d) from lA _)⟩
lemma legal_mk:Legal (@mk G K C):=by
  apply legal_fun; intro I a ha; apply plot_fun; intro R r n hn; apply plot_fun; intro S s d hd; apply plot_fun; intro T t e he
  exact ⟨(rX hn s).reindex t,hd.reindex t⟩
lemma legal_n:Legal (@n G K C):=by
  apply legal_fun; intro I a ha; apply plot_fun; intro R r X hX
  exact hX.1
lemma legal_d:Legal (@d G K C):=by
  apply legal_fun; intro I a ha; apply plot_fun; intro R r X hX
  exact hX.2
lemma legal_obj:Legal (@obj G K C):=lF λ _ _ ha=>pF λ _ r _ hx=>⟨ha.reindex r,hx⟩
variable {X:Band C A} {U:C.Zone A}
def Has (X:Band C A) (U:C.Zone A):=X.d≤ U ∧ U≤ X.n
abbrev box (h:X.Has U):X.obj.Sub:=⟨U,h.1,h.2⟩
lemma zone_hull (h:X.Has U):(X.obj.hull U).zone=U:=by
  change (U⊓X.n)⊔X.d=U
  rw [inf_eq_left.mpr h.2,sup_eq_left.mpr h.1]
lemma prod_mono {Z:C.Zone A} {V W:C.Zone B} (k:U≤ Z) (w:V≤ W):
    U.prod V≤ Z.prod W:=by
  intro s p h; obtain ⟨a,b⟩:=Zone.mem_prod.mp h; exact Zone.mem_prod.mpr ⟨k a,w b⟩
abbrev product (X:Band C A) (Y:Band C B):Band C (Knobs.prod A B):=
  ⟨X.n.prod Y.n,X.d.prod Y.d,prod_mono X.le Y.le⟩
abbrev sub (X:Band C A) (U:X.obj.Sub):Band C A:=⟨U.zone,X.d,U.lo⟩
abbrev quo (X:Band C A) (U:X.obj.Sub):Band C A:=⟨X.n,U.zone,U.hi⟩
lemma legal_sub:Legal (@sub G K C):=lF λ _ _ ha=>pF λ _ r _ hx=>pF λ _ s _ hu=>⟨hu,(rX hx s).2⟩
lemma legal_quo:Legal (@quo G K C):=lF λ _ _ ha=>pF λ _ r _ hx=>pF λ _ s _ hu=>⟨(rX hx s).1,hu⟩
end Band
end EllipticRank.Low
namespace RankCircuits
namespace NSA
open Growth Filter ShelfModel P743Read
variable {G:Scale}
lemma Scale.exists_res_nat_gt (x:G.R):∃ n:(fixed ℕ),G.Mod n ∧ x < G.res n:=by
  let y:(fixed ℝ):=max x.val 0+1
  have yp:0≤ y:=add_nonneg (le_max_right ..) zero_le_one
  obtain ⟨n,h,g⟩:∃ n:(fixed ℕ),y≤ n ∧ (n:(fixed ℝ))≤ y+1:=by
    obtain ⟨j,Y,H⟩:=exists_rep_hy y
    apply (tr_ex _ _ (λ n:Hy ℕ=>y≤ n ∧ (n:Hy ℝ)≤ y+1)
      (λ i (n:ℕ)=>Y i≤ n ∧ (n:ℝ)≤ Y i+1) (rep_std j ℕ) (λ _ r _ h =>
        tr_and _ _ _ _ (ple (H.reidx r) (phnat (α:=ℝ) h)) (ple (phnat (α:=ℝ) h) (pa (H.reidx r) (po _))))).mpr
    filter_upwards [(ple (pz j) H).mp yp] with i u
    exact ⟨_,Nat.le_ceil _,(Nat.ceil_lt_add_one u).le⟩
  have k:(x+1).val≤ (n:(fixed ℝ)):=(add_le_add_left (le_max_left ..) _).trans h
  unfold y at yp h g
  have m:=Scale.Mod.of_between (((x.mod.max G.mod_zero).add G.mod_one).add G.mod_one) (yp.trans h) g
  refine ⟨n,m,lt_of_lt_of_le (lt_add_one x) ?_⟩
  exact (Scale.res_val (x+1)).symm.le.trans ((Scale.res_le_iff (x+1).mod m).mpr (AlmostLE.of_le k))
lemma Legal.drift_nonpos {f:(fixed ℕ)→G.R} {B d:G.R}
    (l:Legal f) (b:∀ n,f n≤ B) (s:∀ n,d≤ f (n+1)-f n):d≤ 0:=by
  by_contra! p
  obtain ⟨n,m,h⟩:=Scale.exists_res_nat_gt ((B-f 0)/d)
  have:=Scale.small_hFin m
  apply not_lt_of_ge _ ((div_lt_iff₀ p).mp h)
  calc
    _=Scale.sum (λ _:HFin n=>d):=by
      rw [Scale.sum_const,hcard_hFin]
    _≤ f n-f 0:=by
      rw [← l.sum_step]
      exact Scale.sum_mono (I:=HFin n) (lF λ W _ _=>lA d W)
        (lF λ _ _ a=>(Scale.legal_sub.map (l.map (indexSuccLeg.map a))).app (l.map (indexLeg.map a))) (λ _=>s _)
    _≤ B-f 0:=by gcongr; exact b _
lemma Legal.drift_eq_zero {f:(fixed ℕ)→G.R} {B d:G.R}
    (l:Legal f) (b:∀ n,|f n|≤ B) (s:∀ n,f (n+1)-f n=d):d=0:=by
  apply le_antisymm
  · exact l.drift_nonpos (λ n=>le_trans (le_abs_self _) (b n)) (λ n=>(s n).ge)
  · exact neg_nonpos.mp <| Legal.drift_nonpos (f:=λ n=>-f n) (lF λ _ _ a=>Scale.legal_neg.map (l.map a))
      (λ n=>le_trans (neg_le_abs _) (b n)) (λ n=> by rw [← s n]; exact le_of_eq (by ring))
set_option maxHeartbeats 450000 in
private lemma rotation {x t:(fixed ℝ)} (x0:0≤ x) (xt:x≤ t):
    ∃ r:(NSA.Arr (fixed ℕ) (fixed ℝ)),(∀ n,0≤ r n ∧ r n≤ t) ∧
      ∀ n,(r n+x=r (n+1) ∨ r n+x=t+r (n+1)):=by
  obtain ⟨j,X,hx⟩:=exists_rep_hy x
  obtain ⟨v,T,ht⟩:=(rep_std j ℝ).exists_rep t
  have hx:=hx.reidx v
  apply (tr_ex _ _
    (λ r:Arr (fixed ℕ) (fixed ℝ)=>(∀ n,0≤ r n ∧ r n≤ t) ∧ ∀ n,r n+x=r (n+1) ∨ r n+x=t+r (n+1))
    (λ i (r:ℕ→ℝ)=>(∀ n,0≤ r n ∧ r n≤ T i) ∧ ∀ n,r n+X (v i)=r (n+1) ∨ r n+X (v i)=T i+r (n+1))
    (rep_arr (rep_std v.stage ℕ) (rep_std _ ℝ)) (λ r u R hr=> by
      refine tr_and _ _ _ _ ?_ ?_
      · refine tr_all _ _ _ _ (rep_std _ ℕ) ?_
        intro n w N hn
        have h:=rep_ieval (rep_std _ ℕ) (rep_std _ ℝ) (hr.reidx w) hn
        exact tr_and _ _ _ _ (ple (pz _) h) (ple h ((ht.reidx u).reidx w))
      · refine tr_all _ _ _ _ (rep_std _ ℕ) ?_
        intro n w N hn
        have z:=pa (rep_ieval (rep_std _ ℕ) (rep_std _ ℝ) (hr.reidx w) hn) ((hx.reidx u).reidx w)
        have b:=rep_ieval (rep_std _ ℕ) (rep_std _ ℝ) (hr.reidx w) (pa hn (po _))
        exact tr_or _ _ _ _ (z.eq_iff b) (z.eq_iff (pa ((ht.reidx u).reidx w) b)))).mpr
  filter_upwards [(ple (pz _) hx).mp x0,(ple hx ht).mp xt] with i x0 xt
  let x:=X (v i)
  let t:=T i
  change 0≤ x at x0
  change x≤ t at xt
  let r:ℕ→ℝ:=Nat.rec 0 (λ _ z=>if z+x≤ t then z+x else z+x-t)
  have e (n):r (n+1)=if r n+x≤ t then r n+x else r n+x-t:=rfl
  refine ⟨r,λ n=> ?_,λ n=> ?_⟩
  · induction n with
    | zero=>exact ⟨le_rfl,x0.trans xt⟩
    | succ n ih=>rw [e]; split_ifs <;> constructor <;> linarith
  · change r n+x=r (n+1) ∨ r n+x=t+r (n+1)
    rw [e]; split_ifs
    · exact .inl rfl
    · exact .inr (by ring)
lemma Legal.linearOn {f:(fixed ℝ)→G.R} (l:Legal f) {t:(fixed ℝ)} (mt:G.Mod t)
    {B:G.R} (b:∀ y,0≤ y→y≤ t→|f y|≤ B)
    (add:∀ x y,0≤ x→0≤ y→x+y≤ t→f (x+y)=f x+f y)
    {x} (x0:0≤ x) (xt:x≤ t):
    f x*G.res t=f t*G.res x:=by
  let d:(fixed ℝ)→G.R:=λ y=>f y*G.res t-f t*G.res y
  have a (y z) (p:0≤ y) (q:0≤ z) (h:y+z≤ t):d (y+z)=d y+d z:=by
    unfold d
    rw [add _ _ p q h,Scale.res_add (mt.of_between p ((le_add_of_nonneg_right q).trans h)) (mt.of_between q ((le_add_of_nonneg_left p).trans h))]
    ring
  obtain ⟨r,h,s⟩:=rotation x0 xt
  have l':Legal (λ n=>d (r n)):=by
    have:Legal (λ n=>G.res (r n)):=Scale.legal_res_of_mod (iC r)
      (λ n=>mt.of_between (h n).1 (h n).2)
    exact lF λ W _ e=>(Scale.legal_sub.map
      ((Scale.legal_mul.map (l.map ((iC r).map e))).app (lA (G.res t) W))).app
        ((Scale.legal_mul.map (lA (f t) W)).app (this.map e))
  have pos (y:Hy ℝ) (my:G.Mod y) (p:0≤ y):0≤ G.res y:=by
    rw [←G.res_zero]; exact (Scale.res_le_iff G.mod_zero my).mpr (AlmostLE.of_le p)
  have tp:=pos t mt (x0.trans xt)
  apply sub_eq_zero.mp
  change d x=0
  refine l'.drift_eq_zero (B:=B*G.res t+|f t| *G.res t) ?_ ?_
  · intro n
    apply le_trans (abs_sub ..)
    rw [abs_mul,abs_mul,abs_of_nonneg tp]
    exact add_le_add
      (mul_le_mul_of_nonneg_right (b _ (h n).1 (h n).2) tp)
      (mul_le_mul_of_nonneg_left (by
        have m:=mt.of_between (h n).1 (h n).2
        rw [abs_of_nonneg (pos _ m (h n).1)]
        exact (Scale.res_le_iff m mt).mpr (AlmostLE.of_le (h n).2)) (abs_nonneg _))
  · intro n
    rcases s n with e|e
    · rw [← e,a _ _ (h n).1 x0 (e.le.trans (h _).2)]
      ring
    · have dz:d t=0:=sub_self _
      have p:=a (r n) (t-r n) (h n).1 (sub_nonneg.mpr (h n).2) (by linarith)
      rw [add_sub_cancel,dz] at p
      have e':t-r n+r (n+1)=x:=by linarith
      have q:=a _ _ (sub_nonneg.mpr (h n).2) (h (n+1)).1 (e'.le.trans xt)
      rw [e'] at q
      linear_combination p-q
end NSA
namespace Harp
open NSA Growth ShelfModel Filter Scale.Integer
variable {I J K:Obj.{0}} {G:Scale}
def UnionObj (I J:Obj.{0}):Obj:=(readType _ (λ η=>η.1.2 ⊕ η.2) (push _ (λ _=>Type) _ (push _ (λ _=>Type) _ empty I) J))
namespace UnionObj
variable {j:Stage} {X Y Z:Sample→Type}
private lemma ru (h:Rep j I X) (g:Rep j J Y):Rep j (UnionObj I J) (λ i=>X i ⊕ Y i):=by
  have m:=(models_push _ (λ _=>Type) _ _ J _ _ (models_push _ (λ _=>Type) _ _ I _ _ models_empty h) g)
  exact rep_readType _ (λ η=>η.1.2 ⊕ η.2) _ _ m
def left (i:I):UnionObj I J:=(wdRead (wdPush (wdPush (wdPush wdBase (λ _=>Type) I (λ j _ _=>rep_std j Type)) (λ _=>Type) J (λ j _ _=>rep_std j Type)) (λ η=>η.1.2) i (λ _ _ h=>h.1.2)) (λ η=>η.1.1.2 ⊕ η.1.2) (λ η=>.inl η.2) (λ _ _ h=>ru h.1.1.2 h.1.2))
private lemma rleft (h:Rep j I X) (g:Rep j J Y) {x:I} {u:∀ i,X i} (a:Rep j x u):
    Rep j (left (I:=I) (J:=J) x) (λ i=>(Sum.inl (u i):X i ⊕ Y i)):=by
  have m:=models_push _ (λ η=>η.1.2) _ _ x _ _ (models_push _ (λ _=>Type) _ _ J _ _
    (models_push _ (λ _=>Type) _ _ I _ _ models_empty h) g) a
  exact rep_read _ (λ η=>η.1.1.2 ⊕ η.1.2) (λ η=>.inl η.2) _ _ (fits _ _ _ _ _ _ m (ru h g)) _ m
def right (j:J):UnionObj I J:=(wdRead (wdPush (wdPush (wdPush wdBase (λ _=>Type) I (λ j _ _=>rep_std j Type)) (λ _=>Type) J (λ j _ _=>rep_std j Type)) (λ η=>η.2) j (λ _ _ h=>h.2)) (λ η=>η.1.1.2 ⊕ η.1.2) (λ η=>.inr η.2) (λ _ _ h=>ru h.1.1.2 h.1.2))
private lemma rright (h:Rep j I X) (g:Rep j J Y) {x:J} {u:∀ i,Y i} (a:Rep j x u):
    Rep j (right (I:=I) (J:=J) x) (λ i=>(Sum.inr (u i):X i ⊕ Y i)):=by
  have m:=models_push _ (λ η=>η.2) _ _ x _ _ (models_push _ (λ _=>Type) _ _ J _ _
    (models_push _ (λ _=>Type) _ _ I _ _ models_empty h) g) a
  exact rep_read _ (λ η=>η.1.1.2 ⊕ η.1.2) (λ η=>.inr η.2) _ _ (fits _ _ _ _ _ _ m (ru h g)) _ m
def elim (a:(NSA.Arr I K)) (b:(NSA.Arr J K)):(NSA.Arr (UnionObj I J) K):=(wdRead (wdPush (wdPush (wdPush (wdPush (wdPush wdBase (λ _=>Type) I (λ j _ _=>rep_std j Type)) (λ _=>Type) J (λ j _ _=>rep_std j Type)) (λ _=>Type) K (λ j _ _=>rep_std j Type)) (λ η=>η.1.1.2→η.2) a (λ _ _ h=>rep_arr h.1.1.2 h.2)) (λ η=>η.1.1.2→η.1.2) b (λ _ _ h=>rep_arr h.1.1.2 h.1.2)) (λ η=>(η.1.1.1.1.2 ⊕ η.1.1.1.2)→η.1.1.2) (λ η=>Sum.elim η.1.2 η.2) (λ _ _ h=>rep_arr (ru h.1.1.1.1.2 h.1.1.1.2) h.1.1.2))
private lemma re (h:Rep j I X) (g:Rep j J Y) (l:Rep j K Z)
    {a:Arr I K} {b:Arr J K} {A:∀ i,X i→Z i} {B:∀ i,Y i→Z i}
    (u:Rep j a A) (v:Rep j b B):Rep j (elim a b) (λ i=>Sum.elim (A i) (B i)):=by
  have m:=models_push _ (λ η=>η.1.1.2→η.1.2) _ _ b _ _
    (models_push _ (λ η=>η.1.1.2→η.2) _ _ a _ _ (models_push _ (λ _=>Type) _ _ K _ _
      (models_push _ (λ _=>Type) _ _ J _ _ (models_push _ (λ _=>Type) _ _ I _ _ models_empty h) g) l) u) v
  exact rep_read _ (λ η=>(η.1.1.1.1.2 ⊕ η.1.1.1.2)→η.1.1.2) (λ η=>Sum.elim η.1.2 η.2)
    _ _ (fits _ _ _ _ _ _ m (rep_arr (ru h g) l)) _ m
lemma cases (k:UnionObj I J):(∃ i,k=left i) ∨ ∃ j,k=right j:=by
  obtain ⟨j,X,Y,h,g⟩:=pair_rep_hy I J
  obtain ⟨r,U,u⟩:=(ru h g).exists_rep k
  have h:=h.reidx r
  have g:=g.reidx r
  apply (tr_or _ _ _ _
    (tr_ex _ _ (λ i=>k=left i) (λ i x=>U i=Sum.inl x) h
      (λ _ t _ e=>(u.reidx t).eq_iff (rleft (h.reidx t) (g.reidx t) e)))
    (tr_ex _ _ (λ i=>k=right i) (λ i x=>U i=Sum.inr x) g
      (λ _ t _ e=>(u.reidx t).eq_iff (rright (h.reidx t) (g.reidx t) e)))).mpr
  filter_upwards with i
  cases U i
  · exact .inl ⟨_,rfl⟩
  · exact .inr ⟨_,rfl⟩
@[simp] lemma elim_left (a:(NSA.Arr I K)) (b:(NSA.Arr J K)) (i:I):
    elim a b (left i)=a i:=by
  obtain ⟨w,X,Y,h,g⟩:=pair_rep_hy I J
  obtain ⟨r,Z,l⟩:=(rep_std w Type).exists_rep K
  have h:=h.reidx r
  have g:=g.reidx r
  obtain ⟨s,A,u⟩:=(rep_arr h l).exists_rep a
  obtain ⟨t,B,v⟩:=(rep_arr (g.reidx s) (l.reidx s)).exists_rep b
  obtain ⟨p,_,e⟩:=((h.reidx s).reidx t).exists_rep i
  have h:=((h.reidx s).reidx t).reidx p
  have g:=((g.reidx s).reidx t).reidx p
  have l:=((l.reidx s).reidx t).reidx p
  have u:=(u.reidx t).reidx p
  have v:=v.reidx p
  exact (rep_ieval (ru h g) l (re h g l u v) (rleft h g e)).unique (rep_ieval h l u e)
@[simp] lemma elim_right (a:(NSA.Arr I K)) (b:(NSA.Arr J K)) (j:J):
    elim a b (right j)=b j:=by
  obtain ⟨w,X,Y,h,g⟩:=pair_rep_hy I J
  obtain ⟨r,Z,l⟩:=(rep_std w Type).exists_rep K
  have h:=h.reidx r
  have g:=g.reidx r
  obtain ⟨s,A,u⟩:=(rep_arr h l).exists_rep a
  obtain ⟨t,B,v⟩:=(rep_arr (g.reidx s) (l.reidx s)).exists_rep b
  obtain ⟨p,_,e⟩:=((g.reidx s).reidx t).exists_rep j
  have h:=((h.reidx s).reidx t).reidx p
  have g:=((g.reidx s).reidx t).reidx p
  have l:=((l.reidx s).reidx t).reidx p
  have u:=(u.reidx t).reidx p
  have v:=v.reidx p
  exact (rep_ieval (ru h g) l (re h g l u v) (rright h g e)).unique (rep_ieval g l v e)
instance [fi:HFinite I] [fj:HFinite J]:HFinite (UnionObj I J):=by
  obtain ⟨j,X,Y,h,g⟩:=pair_rep_hy I J
  constructor
  apply (rep_finite (ru h g)).mpr
  filter_upwards [(rep_finite h).mp fi.out,(rep_finite g).mp fj.out] with i a b
  infer_instance
instance [G.Small I] [G.Small J]:G.Small (UnionObj I J):=by
  have fi:=G.small_hFinite I
  have fj:=G.small_hFinite J
  have:(hcard (UnionObj I J):(fixed ℝ))=hcard I+hcard J:=by
    obtain ⟨j,X,Y,h,g⟩:=pair_rep_hy I J
    apply ((phnat (rep_hcard (ru h g))).eq_iff (pa (phnat (rep_hcard h)) (phnat (rep_hcard g)))).mpr
    filter_upwards [(rep_finite h).mp fi.out,(rep_finite g).mp fj.out] with i a b
    rw [Nat.card_sum,Nat.cast_add]
  exact ⟨inferInstance,this.symm ▸ (G.small_mod I).add (G.small_mod J)⟩
set_option maxHeartbeats 420000 in
private lemma splitSum [HFinite I] [fj:HFinite J] (a:Arr (UnionObj I J) (fixed ℝ)):hsum a=hsum (λ i=>a (left i))+hsum (λ j=>a (right j)):=by
  obtain ⟨j,X,h,q⟩:=finiteSample I
  obtain ⟨r,Y,g⟩:=(rep_std j Type).exists_rep J
  obtain ⟨s,_,l⟩:=reindex_of_eventually ((rep_finite g).mp fj.out)
  have h:=(h.reidx r).reidx s
  have g:=g.reidx s
  obtain ⟨t,A,b⟩:=(rep_arr (ru h g) (rep_std _ ℝ)).exists_rep a
  have h:=h.reidx t
  have g:=g.reidx t
  have u:=ru h g
  have m:=sampleSum u (λ i=>letI:=q (r (s (t i))); letI:=l (t i); inferInstance)
    a A (λ _ w _ e=>rep_ieval (u.reidx w) (rep_std _ ℝ) (b.reidx w) e)
  have n:=sampleSum h (λ i=>q (r (s (t i)))) (λ i=>a (left i)) (λ i x=>A i (.inl x))
    (λ _ w _ e=>rep_ieval (u.reidx w) (rep_std _ ℝ) (b.reidx w) (rleft (h.reidx w) (g.reidx w) e))
  have p:=sampleSum g (λ i=>l (t i)) (λ i=>a (right i)) (λ i x=>A i (.inr x))
    (λ _ w _ e=>rep_ieval (u.reidx w) (rep_std _ ℝ) (b.reidx w) (rright (h.reidx w) (g.reidx w) e))
  apply (m.eq_iff (pa n p)).mpr
  filter_upwards with i
  letI:=q (r (s (t i)))
  letI:=l (t i)
  letI:=Fintype.ofFinite (X (r (s (t i))))
  letI:=Fintype.ofFinite (Y (s (t i)))

  convert Fintype.sum_sum_type (A i) using 2
  exact Finset.ext λ _=> by simp
private lemma lleft:Legal (@left I J):=by
  obtain ⟨j,X,Y,h,g⟩:=pair_rep_hy I J
  obtain ⟨a,b⟩:=(rep_arr h (ru h g)).exists_represented (λ _ x=>.inl x)
  apply IsInternal.legal
  refine ⟨a,funext λ x=> ?_⟩
  obtain ⟨r,_,e⟩:=h.exists_rep x
  exact (rleft (h.reidx r) (g.reidx r) e).unique (rep_ieval (h.reidx r) ((ru h g).reidx r) (b.reidx r) e)
private lemma lright:Legal (@right I J):=by
  obtain ⟨j,X,Y,h,g⟩:=pair_rep_hy I J
  obtain ⟨a,b⟩:=(rep_arr g (ru h g)).exists_represented (λ _ x=>.inr x)
  apply IsInternal.legal
  refine ⟨a,funext λ x=> ?_⟩
  obtain ⟨r,_,e⟩:=g.exists_rep x
  exact (rright (h.reidx r) (g.reidx r) e).unique (rep_ieval (g.reidx r) ((ru h g).reidx r) (b.reidx r) e)
lemma sum [G.Small I] [G.Small J] {f:UnionObj I J→G.R} (hf:Legal f):
    Scale.sum f=Scale.sum (λ i=>f (left i))+Scale.sum (λ j=>f (right j)):=by
  have fi:=G.small_hFinite I
  have fj:=G.small_hFinite J
  have:=Scale.Small.testable G (UnionObj I J)
  obtain ⟨a,ha⟩:=hf.approxRes
  have e:=splitSum a
  have m:=Scale.sum_approx (iC a) ha
  have u:=Scale.sum_approx (g:=λ i=>a (left i)) (lF λ _ _ e=>(iC a).map (lleft.map e)) (λ i=>ha (left i))
  have v:=Scale.sum_approx (g:=λ i=>a (right i)) (lF λ _ _ e=>(iC a).map (lright.map e)) (λ i=>ha (right i))
  rw [e] at m
  rw [Scale.R.eq_iff,Scale.R.val_add]
  exact AlmostEq.trans (AlmostEq.symm m) (AlmostEq.add u v)
end UnionObj
def Reps (k:(NSA.Arr I (fixed ℕ))):Obj:=(readType _ (λ η=>Σ i,Fin (η.2 i)) (push _ (λ η=>η.2→ℕ) _ (push _ (λ _=>Type) _ empty I) k))
variable {j:Stage} {X:Sample→Type} {k:Arr I (fixed ℕ)} {K':∀ i,X i→ℕ}
set_option maxHeartbeats 320000 in
private lemma rk (h:Rep j I X) (g:Rep j k K'):Rep j (Reps k) (λ i=>Σ x:X i, Fin (K' i x)):=by
  have m:=models_push _ (λ η=>η.2→ℕ) (Arr I (fixed ℕ)) _ k _ K' (models_push _ (λ _=>Type) _ _ I _ X models_empty h) g
  exact rep_readType ((η:(_:PUnit.{1}) × Type) × (η.2→ℕ)) (λ η=>Σ x:η.1.2,Fin (η.2 x)) _ _ m
def Reps.index {k:(NSA.Arr I (fixed ℕ))} (p:Reps k):I:=(wdRead (wdPush (wdPush (wdPush wdBase (λ _=>Type) I (λ j _ _=>rep_std j Type)) (λ η=>η.2→ℕ) k (λ j _ h=>rep_arr h.2 (rep_std j ℕ))) (λ η=>Σ i,Fin (η.2 i)) p (λ _ _ h=>rk h.1.2 h.2)) (λ η=>η.1.1.2) (λ η=>η.2.1) (λ _ _ h=>h.1.1.2))
private lemma ri (h:Rep j I X) (g:Rep j k K') {p:Reps k} {P:∀ i,Σ x,Fin (K' i x)}
    (a:Rep j p P):Rep j (Reps.index p) (λ i=>(P i).1):=by
  have m:=models_push _ (λ η=>Σ i,Fin (η.2 i)) _ _ p _ _
    (models_push _ (λ η=>η.2→ℕ) _ _ k _ _ (models_push _ (λ _=>Type) _ _ I _ _ models_empty h) g) a
  exact rep_read _ (λ η=>η.1.1.2) (λ η=>η.2.1) _ I (fits _ _ _ _ _ _ m h) _ m
private lemma internalIndex (k:Arr I (fixed ℕ)):IsInternal (@Reps.index I k):=by
  obtain ⟨j,X,h⟩:=exists_rep_hy I
  obtain ⟨r,N,g⟩:=(rep_arr h (rep_std _ ℕ)).exists_rep k
  have h:=h.reidx r
  obtain ⟨a,b⟩:=(rep_arr (rk h g) h).exists_represented (λ _ x=>x.1)
  refine ⟨a,funext λ x=> ?_⟩
  obtain ⟨s,y,e⟩:=(rk h g).exists_rep x
  exact (ri (h.reidx s) (g.reidx s) e).unique (rep_ieval ((rk h g).reidx s) (h.reidx s) (b.reidx s) e)
def repeatBy (k:(NSA.Arr I (fixed ℕ))) (a:(NSA.Arr I J)):(NSA.Arr (Reps k) J):=
  (ipack (λ p=>a (Reps.index p)))
@[simp] lemma repeatBy_apply (k:(NSA.Arr I (fixed ℕ))) (a:(NSA.Arr I J)) (p):
    repeatBy k a p=a (Reps.index p):=ipack_apply_of_internal ((isInternal_arr a).comp (internalIndex k)) p
instance [fi:HFinite I] (k:(NSA.Arr I (fixed ℕ))):HFinite (Reps k):=by
  obtain ⟨j,X,h⟩:=exists_rep_hy I
  obtain ⟨r,N,g⟩:=(rep_arr h (rep_std _ ℕ)).exists_rep k
  constructor
  apply (rep_finite (rk (h.reidx r) g)).mpr
  filter_upwards [(rep_finite (h.reidx r)).mp fi.out] with i e
  infer_instance
lemma small_reps [G.Small I] {k:(NSA.Arr I (fixed ℕ))} (m:∀ i,G.Mod (k i)):
    G.Small (Reps k):=by
  have fi:=G.small_hFinite I
  have e:(hcard (Reps k):(fixed ℝ))=hsum (λ i=>k i):=by
    obtain ⟨j,X,h,q⟩:=finiteSample I
    obtain ⟨r,N,g⟩:=(rep_arr h (rep_std _ ℕ)).exists_rep k
    have h:=h.reidx r
    have z:=sampleSum h (λ i=>q (r i)) (λ i=>↑(k i)) (λ i x=>↑(N i x))
      (λ _ t _ e=>phnat (rep_ieval (h.reidx t) (rep_std _ ℕ) (g.reidx t) e))
    apply ((phnat (rep_hcard (rk h g))).eq_iff z).mpr
    filter_upwards with i
    letI:=q (r i)
    letI:=Fintype.ofFinite (X (r i))
    rw [Nat.card_sigma,Nat.cast_sum]
    simp only [Nat.card_fin]

  refine ⟨inferInstance,?_⟩
  rw [e]
  have:=Scale.Small.testable G I
  apply heval_mod _ _ (λ i _=>m i)
  exact lF λ _ _ h=>Lift.plot_map (λ n:ℕ=>(n:ℝ)) ((iC k).map h)
lemma hsum_reps [fi:HFinite I] (k:(NSA.Arr I (fixed ℕ))) (a:(NSA.Arr I (fixed ℝ))):
    hsum (λ p:Reps k=>a (Reps.index p))=hsum (λ i=>(k i:(fixed ℝ))*a i):=by
  obtain ⟨j,X,h,q⟩:=finiteSample I
  obtain ⟨r,N,g⟩:=(rep_arr h (rep_std _ ℕ)).exists_rep k
  have h:=h.reidx r
  obtain ⟨s,A,b⟩:=(rep_arr h (rep_std _ ℝ)).exists_rep a
  have h:=h.reidx s
  have g:=g.reidx s
  have u:=sampleSum (rk h g) (λ i=>letI:=q (r (s i)); inferInstance)
    (λ p:Reps k=>a (Reps.index p)) (λ i x=>A i x.1)
    (λ _ t _ e=>rep_ieval (h.reidx t) (rep_std _ ℝ) (b.reidx t) (ri (h.reidx t) (g.reidx t) e))
  have v:=sampleSum h (λ i=>q (r (s i))) (λ i=>(k i:Hy ℝ)*a i)
    (λ i x=>↑(N (s i) x)*A i x) (λ _ t _ e =>
      pm (phnat (rep_ieval (h.reidx t) (rep_std _ ℕ) (g.reidx t) e))
        (rep_ieval (h.reidx t) (rep_std _ ℝ) (b.reidx t) e))
  apply (u.eq_iff v).mpr
  filter_upwards with i
  letI:=q (r (s i))
  letI:=Fintype.ofFinite (X (r (s i)))

  convert (show (∑ p:Σ x,Fin (N (s i) x),A i p.1)=∑ x,(N (s i) x:ℝ)*A i x by
    simp [Fintype.sum_sigma]) using 2
  exact Finset.ext λ _=> by simp
lemma sum_reps [G.Small I] {k:(NSA.Arr I (fixed ℕ))} (m:∀ i,G.Mod (k i))
    {f:I→G.R} (hf:Legal f):
    letI:=small_reps m
    Scale.sum (λ p:Reps k=>f (Reps.index p)) =
      Scale.sum (λ i=>G.res (k i)*f i):=by
  let:=small_reps m
  have fi:=G.small_hFinite I
  have:=Scale.Small.testable G I
  obtain ⟨a,ha⟩:=hf.approxRes
  have h i:(aE G.v ((k i:(fixed ℝ))*a i) ((G.res (k i)*f i).val)):=by
    rw [Scale.R.val_mul]
    exact AlmostEq.mul (Scale.res_approx (m i)) (ha i) (m i) (AlmostEq.bounded (ha i) (f i).mod)
  have l:Legal (λ i=>(k i:Hy ℝ)*a i):=lF λ _ _ e=>Lift.plot_map₂ (λ x y:ℝ=>x*y)
    (Lift.plot_map (λ n:ℕ=>(n:ℝ)) ((iC k).map e)) ((iC a).map e)
  have u:=Scale.sum_approx l h
  have v:=Scale.sum_approx ((isInternal_arr a).comp (internalIndex k)).legal (λ p=>ha (Reps.index p))
  rw [hsum_reps] at v
  exact Scale.R.eq_iff.mpr (AlmostEq.trans (AlmostEq.symm v) u)
end Harp
namespace HX.Obj.Flag
open Growth NSA Arena
open scoped Classical
variable {G g:Scale} {κC:HX.Sig G} {C:HX G κC} {κD:HX.Sig G} {D:HX G κD} {V:C.Obj} {W:D.Obj}
structure SameDistribution (g:Scale) (X:V.Flag) (Y:W.Flag):Prop where
  scale:g≤ G
  left:X.Fits g
  right:Y.Fits g
  dim (t):(aE (G.res g.v) ((X.cut t).dim/V.volumeUnit) ((Y.cut t).dim/W.volumeUnit))
namespace SameDistribution
variable {X:V.Flag} {Y:W.Flag} (h:SameDistribution g X Y)
include h
lemma symm:SameDistribution g Y X:=
  ⟨h.scale,h.right,h.left,λ t=>AlmostEq.symm (h.dim t)⟩
lemma unit:(aE (G.res g.v) (V.dim/V.volumeUnit) (W.dim/W.volumeUnit)):=by
  obtain ⟨b,_,_,hx,hy⟩:=h.left.both h.right
  have t:=h.dim (-b)
  rwa [hx.low le_rfl,hy.low le_rfl,Sub.dim_top,Sub.dim_top] at t
lemma mass:(aE (G.res g.v) V.unitView.mass W.unitView.mass):=by
  rw [mass_unitView,mass_unitView]
  exact h.unit
lemma ntr:(aE (G.res g.v) X.ntr Y.ntr):=by
  rw [ntr_eq,ntr_eq]
  rw [tr_layer,tr_layer,←Piece.integral_div,←Piece.integral_div]
  apply Piece.Layer.both
  intro t
  simp only [Piece.Layer.Rule.Goal,Piece.div_val,density_val]
  by_cases m:g.Mod t
  · right
    refine ⟨?_,C38.rise h.scale m⟩
    rw [sub_div,sub_div,cut_zero,cut_zero]
    split
    · rw [Sub.dim_top,Sub.dim_top]
      exact AlmostEq.sub (h.dim t) h.unit
    · simpa using h.dim t
  · left
    rw [h.left.far m,h.right.far m]
    simp
lemma nowe_zero_right {a:G.R} (ha:g.Mod a.val):
    (aE (G.res g.v) (X.nowe 0 a) (Y.nowe 0 a)):=by
  rw [nowe_eq,nowe_eq,owe_eq_val,owe_eq_val]
  rw [over_layer,over_layer,←Piece.integral_div,←Piece.integral_div]
  apply Piece.Layer.both
  intro t
  simp only [Piece.Layer.Rule.Goal,Piece.div_val,overDensity_val]
  by_cases m:g.Mod t
  · right
    refine ⟨?_,C38.rise h.scale m⟩
    rw [cut_zero,cut_zero,cut_shift,cut_shift]
    split
    · simp; exact AlmostEq.refl _
    · simpa using h.dim (t-a.val)
  · left
    rw [(h.left.shift ha).far m,(h.right.shift ha).far m]
    simp
lemma nowe_zero_left {a:G.R} (ha:g.Mod a.val):
    (aE (G.res g.v) ((0:V.Flag).nowe X a) ((0:W.Flag).nowe Y a)):=by
  have b:(-a).val=-a.val:=Scale.R.val_neg a
  have m:Grow (G.res g.v) a 1:=(C38.changeG h.scale).mpr ha
  have p:(aE (G.res g.v) (a*V.unitView.mass) (a*W.unitView.mass)):=by
    exact AlmostEq.mul_left h.mass m
  have swap {k:HX.Sig G} {E:HX G k} {U:E.Obj} (P:U.Flag):
      (0:U.Flag).nowe P a=0-P.ntr+a*U.unitView.mass+P.nowe 0 (-a):=by
    have e:=(0:U.Flag).unitPt.owe_neg P.unitPt a
    change (0:U.Flag).nowe P a-P.nowe 0 (-a)=(0:U.Flag).ntr-P.ntr+a*U.unitView.mass at e
    rw [ntr_zero] at e
    exact sub_eq_iff_eq_add.mp e
  rw [swap X,swap Y]
  exact AlmostEq.add (AlmostEq.add (AlmostEq.sub (AlmostEq.refl _) h.ntr) p)
    (h.nowe_zero_right (a:=-a) (by rw [b]; exact ha.neg))
lemma nnorm_le:(aL (G.res g.v) X.nnorm Y.nnorm):=by
  rw [← nd_zero,← nd_zero]
  exact nd_le_approx h.scale h.left fits_zero
    (λ _ m _=>AlmostEq.le (h.nowe_zero_right m))
    (λ _ m _=>AlmostEq.le (h.nowe_zero_left m))
lemma nnorm:(aE (G.res g.v) X.nnorm Y.nnorm):=
  AlmostLE.antisymm h.nnorm_le h.symm.nnorm_le
end SameDistribution
end HX.Obj.Flag
namespace Sharp.LP
open Real Filter
structure Pair where
  x:ℝ
  d:ℝ
abbrev Region:=ℝ→ℝ→Set Pair
structure Exchange (k g:ℝ) (h l h' l':Pair) (t:ℝ):Prop where
  nonneg:0≤ t
  cost:h'.x+l'.x≤ h.x+l.x+g*(1+t)
  copy:h'.d≤ l.d+k
  shiftH:h'.d≤ h.d-t+k
  shiftL:l'.d≤ l.d+t+k
structure AtWidth (H L:ℝ→Set Pair) (X K:ℝ):Prop where
  high:∃ D:ℝ,∀ u∈Set.Icc 0 1,(∀ h∈H u,0≤ h.x ∧ -1≤ h.d) ∧ ∃ h∈H u,h.x≤ 0 ∧ h.d≤ D
  low:∀ v∈Set.Icc 0 2,(∀ l∈L v,0≤ l.x ∧ -1≤ l.d) ∧
    ∃ l∈L v,l.x≤ X ∧ l.d≤ K
  exchange:∀ u∈Set.Icc 0 1,∀ v∈Set.Ioc u 2,∀ h∈H u,∀ l∈L v,
    ∃ h'∈H u,∃ l'∈L v,∃ t,Exchange (K*log (8/(v-u))) (v-u) h l h' l' t
def Seed (R:Region) (X K:ℝ):Prop:=
  ∀ᶠ w in atTop,∃ L,AtWidth (λ u=>R u w) L X K
def Reach (R:Region) (x d:ℝ):Prop:=
  ∃ᶠ w in atTop,∃ u∈Set.Icc 0 1,∃ h∈R u w,h.x≤ x ∧ h.d≤ d
def Hard (R:Region) (M C:ℝ) (c:ℝ→ℝ):Prop:=
  ∀ g:ℝ,C≤ g→∀ᶠ w in atTop,
    ∀ u∈Set.Icc 0 1,∀ h∈R u w,∃ w',w≤ w' ∧ ∃ h'∈R u w',
      h'.d≤ exp (-g) ∧
      h'.x≤ h.x+(C*g^4)*(max 0 h.d+exp (-g)+M⁻¹)+c g
def Soft (R:Region) (p C:ℝ):Prop:=
  ∀ g:ℝ,C≤ g→∀ W:ℝ,∀ᶠ w in atTop,
    ∀ u∈Set.Icc 0 1,∀ h∈R u w,
    ∃ w',W≤ w' ∧ ∃ h'∈R u w',
    ∃ w'',W≤ w'' ∧ ∃ h''∈R u w'',
    ∃ t:ℝ,0≤ t ∧
      t≤ h.d+exp (-g) ∧
      h'.d≤ h.d-t+exp (-g) ∧
      h'.d≤ C*g ∧
      h'.x≤ h.x+exp (-g)*(1+t) ∧
      h''.d≤ t+exp (-g) ∧
      h''.x≤ h.x+C*p*g
structure Solution:Prop where
  coarse:∀ C:ℝ,1≤ C →
    ∃ D:ℝ,1≤ D ∧
      ∀ᶠ t:ℝ in atTop,∀ M:ℝ,exp (t/10)≤ M →
      ∀ R X K,0≤ X→X≤ C*t→1≤ K→K≤ C*t →
      Seed R X K →
      Hard R M C (λ g=>C*(t+g)) →
      Reach R (D*t) (exp (-10*t))
  sharp:∀ C:ℝ,1≤ C →
    ∃ D:ℝ,1≤ D ∧
      ∀ (M p:ℝ),1≤ M→0 < p→p≤ 1 →
      ∀ R X K,0≤ X→1≤ K →
      Seed R X K→Hard R M C (λ _=>0)→Soft R p C →
      ∀ g:ℝ,1≤ g →
        Reach R (X+D*(p*log (3/p)+g^6/M)) (exp (-g))
end Sharp.LP
namespace Foam
open Growth NSA
open scoped Classical
variable {G:Scale}
def Matches (x:G.R) (a:(fixed ℝ)):Prop:=(aE G.v x.val a)
namespace Matches
lemma of_val (G:Scale) (x:G.R):Matches x x.val:=AlmostEq.refl _
lemma of_res (G:Scale) (a:(fixed ℝ)) (h:G.Mod a):Matches (G.res a) a:=by
  unfold Matches
  exact (Scale.res_approx h).symm
variable {x y s:G.R} {a b t:(fixed ℝ)}
lemma mod (h:Matches x a):G.Mod a:=AlmostEq.bounded (AlmostEq.symm h) x.mod
lemma eq (h:Matches x a):G.res a=x:=Scale.res_eq (AlmostEq.symm h)
lemma iff_le (h:Matches x a) (k:Matches y b):x≤ y↔(aL G.v a b):=by
  rw [← h.eq,← k.eq]
  exact Scale.res_le_iff h.mod k.mod
lemma iff_eq (h:Matches x a) (k:Matches y b):x=y↔(aE G.v a b):=by
  rw [← h.eq,← k.eq]
  exact Scale.res_eq_iff h.mod k.mod
private lemma transport {u v w a b t:Hy ℝ}
    (h:AlmostEq G.v u a) (k:AlmostEq G.v v b) (m:AlmostEq G.v w t)
    (z:¬ G.Tiny b) (e:Grow w u v):Grow t a b:=by
  have q:Grow G.v 1 b:=Classical.byContradiction z
  have small {x:Hy ℝ} (p:G.Tiny x):Grow t x b:=
    Grow.of_abs_le (lt_of_not_ge (λ l=>p (q.trans (Grow.of_abs_le l)))).le
  have mv:Grow t v b:=by simpa using (small k).add (Grow.refl b)
  have mw:Grow t w 1:=by
    have r:Grow t (w-t) 1:=Grow.of_abs_le (lt_of_not_ge (λ l=>m (Grow.of_abs_le l))).le
    simpa using r.add (Grow.base_of_le (x:=t) le_rfl)
  simpa using (small h.symm).add ((e.change mw).trans mv)
private lemma shiftGrow (h:Matches x a) (k:Matches y b) (m:Matches s t)
    (side:¬ G.Tiny b):Grow s x y↔Grow t a b:=by
  have side':¬ G.Tiny y.val:=by
    intro hb
    have r:G.Tiny (b-y.val):=AlmostEq.symm k
    exact side (by simpa using r.add hb)
  exact ⟨transport h k m side,transport (AlmostEq.symm h) (AlmostEq.symm k) (AlmostEq.symm m) side'⟩
private lemma shiftMuch (h:Matches x a) (k:Matches y b) (m:Matches s t)
    (side:¬ G.Tiny b):Much s x y↔Much t a b:=by
  by_cases p:G.Tiny a
  · have rx:x=0:=(h.iff_eq (of_val G 0)).mpr (by
      change G.Tiny (a-0)
      rwa [sub_zero])
    have ry:y ≠ 0:=λ ey=>side (by
      have e:=(k.iff_eq (of_val G 0)).mp ey
      change G.Tiny (b-0) at e
      rwa [sub_zero] at e)
    rw [rx]
    exact iff_of_true (λ e=>ry (Grow.eq_zero e)) (λ e=>side ((e.change m.mod).trans_much p))
  exact not_congr (shiftGrow k h m p)
lemma iff_ale (h:Matches x a) (k:Matches y b) (m:Matches s t):
    (aL s x y)↔(aL t a b):=by
  unfold Matches at *
  exact shiftMuch (x:=max (x-y) 0) (a:=max (a-b) 0) (AlmostEq.max (AlmostEq.sub h k) (AlmostEq.refl 0)) (of_val G 1) m (λ t=>t (Grow.refl 1))
lemma iff_aeq (h:Matches x a) (k:Matches y b) (m:Matches s t):
    (aE s x y)↔(aE t a b):=by
  unfold Matches at *
  exact shiftMuch (x:=x-y) (a:=a-b) (AlmostEq.sub h k) (of_val G 1) m (λ t=>t (Grow.refl 1))
lemma iff_grow (h:Matches x a) (k:Matches y b) (m:Matches s t)
    (side:¬ G.Tiny b):
    (Growth.Grow s x y)↔(Growth.Grow t a b):=by
  unfold Matches at *
  exact shiftGrow h k m side
lemma iff_much (h:Matches x a) (k:Matches y b) (m:Matches s t)
    (side:¬ G.Tiny b):
    (aM s x y)↔(aM t a b):=by
  unfold Matches at *
  exact shiftMuch h k m side
lemma add (h:Matches x a) (k:Matches y b):
    Matches (x+y) (a+b):=by
  unfold Matches at *
  exact AlmostEq.add h k
lemma sub (h:Matches x a) (k:Matches y b):
    Matches (x-y) (a-b):=by
  unfold Matches at *
  exact AlmostEq.sub h k
lemma mul (h:Matches x a) (k:Matches y b):
    Matches (x*y) (a*b):=by
  rw [← h.eq,← k.eq,← Scale.res_mul h.mod k.mod]
  exact of_res _ _ (h.mod.mul k.mod)
lemma max (h:Matches x a) (k:Matches y b):
    Matches (max x y) (max a b):=by
  unfold Matches at *
  exact AlmostEq.max h k
lemma min (h:Matches x a) (k:Matches y b):
    Matches (min x y) (min a b):=by
  unfold Matches at *
  exact AlmostEq.min h k
lemma neg (h:Matches x a):
    Matches (-x) (-a):=by
  unfold Matches at *
  exact AlmostEq.neg h
lemma abs (h:Matches x a):
    Matches (|x|) (|a|):=by
  unfold Matches at *
  exact AlmostEq.abs h
lemma inv (h:Matches x a) (side:G.Mod a⁻¹):
    Matches (x⁻¹) (a⁻¹):=by
  by_cases t:G.Tiny a
  · have e:a=0:=by
      by_contra ne
      have ht:=t.mul_mod side
      rw [mul_inv_cancel₀ ne] at ht
      exact ht (Grow.refl 1)
    rw [← h.eq,e,Scale.res_zero,inv_zero,inv_zero,←Scale.R.val_zero (G:=G)]
    exact of_val _ _
  rw [← h.eq,← Scale.res_inv h.mod t]
  exact of_res _ _ side
lemma div (h:Matches x a) (k:Matches y b) (side:G.Mod b⁻¹):
    Matches (x/y) (a/b):=by
  rw [div_eq_mul_inv,div_eq_mul_inv]
  exact h.mul (k.inv side)
lemma pow (h:Matches x a) (n:ℕ):Matches (x^n) (a^n):=by
  induction n with
  | zero =>
    rw [pow_zero,pow_zero,←Scale.R.val_one (G:=G)]
    exact of_val _ _
  | succ n ih =>
    rw [pow_succ,pow_succ]
    exact ih.mul h
lemma sqrt (h:Matches x a):Matches x.sqrt (hsqrt a):=by
  have m:=h.mod
  rw [← h.eq,← Scale.res_sqrt m]
  apply of_res
  have y:=(trop_hsqrt a).1
  have h2:G.Mod (hsqrt a ^ 2):=(trop_hsqrt a).2.symm ▸ m.max G.mod_zero
  rcases le_total (hsqrt a) 1 with e|e
  · exact Grow.of_abs_le (by rw [abs_of_nonneg y,abs_one]; exact e)
  · exact Grow.trans (Grow.of_abs_le (by
      rw [abs_of_nonneg y,abs_of_nonneg (sq_nonneg _),pow_two]
      exact le_mul_of_one_le_right y e)) h2
lemma zero (G:Scale):Matches (0:G.R) (0):=by
  rw [← Scale.R.val_zero (G:=G)]
  exact of_val _ _
lemma one (G:Scale):Matches (1:G.R) (1):=by
  rw [← Scale.R.val_one (G:=G)]
  exact of_val _ _
lemma ofNat (G:Scale) (n:ℕ) [n.AtLeastTwo]:Matches (ofNat(n):G.R) (ofNat(n)):=by
  rw [← Scale.R.val_ofNat (G:=G)]
  exact of_val _ _
lemma natCast (G:Scale) (n:ℕ):Matches (n:G.R) n:=by
  rw [← Scale.R.val_natCast (G:=G)]
  exact of_val _ _
lemma intCast (G:Scale) (n:ℤ):Matches (n:G.R) n:=by
  rw [← Scale.R.val_intCast (G:=G)]
  exact of_val _ _
lemma ratCast (G:Scale) (n:ℚ):Matches (n:G.R) n:=by
  rw [← Scale.R.val_ratCast (G:=G)]
  exact of_val _ _
lemma ofReal (G:Scale) (n:ℝ):Matches (G.ofReal n) (std n):=by
  rw [← Scale.val_ofReal (G:=G)]
  exact of_val _ _
end Matches
end Foam
namespace Sharp.LP
open Real
namespace Integral
def value (s:ℝ) (p:Pair):=p.x+s*(p.d+1)
def B (A:Set Pair) (s:ℝ):=sInf (value s '' A)
structure Okay (A:Set Pair):Prop where
  pos:∀ p∈A,0≤ p.x ∧ -1≤ p.d
  ne:A.Nonempty
variable {A:Set Pair} {s x d:ℝ}
lemma Okay.lower (h:Okay A) (hs:0≤ s):0∈lowerBounds (value s '' A):=by
  rintro _ ⟨p,hp,rfl⟩
  exact add_nonneg (h.pos p hp).1 (mul_nonneg hs (by linarith [(h.pos p hp).2]))
lemma Okay.nonneg (h:Okay A) (hs:0≤ s):0≤ B A s:=
  le_csInf (h.ne.image _) (λ _ ha=>h.lower hs ha)
lemma Okay.use (h:Okay A) (hs:0≤ s) {p:Pair} (hp:p∈A):
    B A s≤ value s p:=
  csInf_le ⟨0,h.lower hs⟩ ⟨p,hp,rfl⟩
lemma Okay.le (h:Okay A) (hs:0≤ s)
    (hp:∃ p∈A,p.x≤ x ∧ p.d≤ d):
    B A s≤ x+s*(d+1):=by
  obtain ⟨p,hp,hpx,hpd⟩:=hp
  refine (h.use hs hp).trans ?_
  unfold value
  gcongr
lemma Okay.inf (h:Okay A) (hb:∀ p∈A,x≤ value s p):x≤ B A s:=
  le_csInf (h.ne.image _) (by rintro _ ⟨p,hp,rfl⟩; exact hb p hp)
lemma Okay.mono (h:Okay A) (hs:0≤ s) {t:ℝ} (ht:s≤ t):
    B A s≤ B A t:=by
  apply h.inf
  intro p hp
  exact (h.use hs hp).trans <| by
    have hd:0≤ p.d+1:=by linarith [(h.pos p hp).2]
    unfold value
    gcongr
lemma okay_of (ha:(∀ p∈A,0≤ p.x ∧ -1≤ p.d) ∧
    ∃ p∈A,p.x≤ x ∧ p.d≤ d):Okay A:=by
  obtain ⟨h,p,hp,_⟩:=ha
  exact ⟨h,p,hp⟩
variable {z K:ℝ}
def w (K z s:ℝ):=3*K*s*(log (8/(z*s))+4)
def margin (K z:ℝ) (A:Set Pair) (s:ℝ):=
  (1-z)*(B A s-w K z s)
lemma w_step (hz:0 < z) (hz1:z≤ 1) (hs:0 < s) (hk:1≤ K):
    z*s+3*s*(K*log (8/(z*s)))≤ w K z (2*s)-w K z s:=by
  unfold w
  rw [show 8/(z*(2*s))=8/(z*s)/2 by ring,log_div (by positivity:8/(z*s) ≠ 0) (by norm_num)]
  have hzK:z≤ 6*K:=by linarith
  linear_combination s*hzK+6*K*s*(log_le_sub_one_of_pos (by norm_num:(0:ℝ) < 2))
lemma w_nonneg (hz:0 < z) (hz1:z≤ 1) (hs:0 < s) (hs1:s≤ 1) (hk:1≤ K):
    0≤ w K z s:=by
  have h:=log_nonneg ((one_le_div (by positivity:0 < z*s)).mpr (by nlinarith:z*s≤ 8))
  unfold w
  positivity
lemma w_small (hz:0 < z) (hz1:z≤ 1) (hk:1≤ K):
    w K z (z^2)≤ 30*K*z:=by
  unfold w
  rw [show 8/(z*z^2)=(2/z)^3 by ring,log_pow]
  push_cast
  have hlog:3*log (2/z)+4≤ 10/z:=by
    have hind:(1:ℝ)≤ 4/z:=(one_le_div hz).mpr (by linarith)
    rw [show 10/z=3*(2/z)+4/z by ring]
    linarith [log_le_sub_one_of_pos (by positivity:0 < 2/z)]
  calc
    _≤ 3*K*z^2*(10/z):=by gcongr
    _=_:=by field_simp; ring
variable {T:Set Pair}
lemma exchange_point {h l h' l':Pair} {k t:ℝ}
    (hz:0 < z) (hz1:z < 1) (hs:0 < s) (hk:0≤ k)
    (e:Exchange k (z*s) h l h' l' t):
    value (2*s) h'+value ((1-z)*s) l' ≤
      value s h+value ((2-z)*s) l+(z*s+3*s*k):=by
  unfold value
  linear_combination e.cost+s*e.copy+s*e.shiftH+(1-z)*s*e.shiftL+z*s*hk
lemma exchange (a:Okay A) (b:Okay T)
    (hz:0 < z) (hz1:z < 1) (hs:0 < s) (hs1:s≤ 1) (hk:1≤ K)
    (e:∀ h∈A,∀ l∈T,
      ∃ h'∈A,∃ l'∈T,∃ t,Exchange (K*log (8/(z*s))) (z*s) h l h' l' t):
    margin K z A (2*s)-margin K z A s≤ B T ((1-z)*(2*s))-B T ((1-z)*s):=by
  have hlog:0≤ K*log (8/(z*s)):=mul_nonneg (by positivity)
    (log_nonneg ((one_le_div (by positivity)).mpr (by nlinarith)))
  rw [le_sub_iff_add_le]
  apply b.inf
  intro l hl
  have main:B A (2*s)+B T ((1-z)*s) ≤
      B A s+value ((2-z)*s) l+(w K z (2*s)-w K z s):=by
    rw [← sub_le_iff_le_add,← sub_le_iff_le_add]
    apply a.inf
    intro h hh
    rw [sub_le_iff_le_add,sub_le_iff_le_add]
    obtain ⟨h',hh',l',hl',_,e'⟩:=e h hh l hl
    refine (add_le_add (a.use (by positivity) hh') (b.use (by positivity) hl')).trans
      ((exchange_point hz hz1 hs hlog e').trans (add_le_add le_rfl (w_step hz hz1.le hs hk)))
  have extra:=b.use (by positivity:0≤ (1-z)*s) hl
  unfold value at main extra ⊢
  unfold margin
  linear_combination (1-z)*main+z*extra
end Integral
end LP
end Sharp
namespace Sharp.LP
open Real Filter
variable {R:Region} {C M p X K x d g:ℝ}
lemma Reach.mono {x' d':ℝ} (r:Reach R x d) (hx:x≤ x') (hd:d≤ d'):
    Reach R x' d':=by
  refine Frequently.mono r ?_
  rintro w ⟨u,hu,h,hh,hx0,hd0⟩
  exact ⟨u,hu,h,hh,hx0.trans hx,hd0.trans hd⟩
lemma Reach.lower (r:Reach R x d) (seed:Seed R X K):-1≤ d:=by
  obtain ⟨w,⟨u,hu,h,hh,-,hd⟩,L,hL⟩:=(Frequently.and_eventually r seed).exists
  obtain ⟨_,high⟩:=hL.high
  exact ((high u hu).1 h hh).2.trans hd
lemma Reach.hard {c:ℝ→ℝ} (r:Reach R x d) (law:Hard R M C c)
    (hC:1≤ C) (hg:C≤ g) (hd:0≤ d):
    Reach R (x+C*g^4*(d+exp (-g)+M⁻¹)+c g) (exp (-g)):=by
  apply frequently_atTop.2
  intro W
  obtain ⟨w,hw,⟨u,hu,h,hh,hx,hd0⟩,step⟩:=
    frequently_atTop.1 (Frequently.and_eventually r (law g hg)) W
  obtain ⟨w',hw',h',hh',hd',hx'⟩:=step u hu h hh
  refine ⟨w',hw.trans hw',u,hu,h',hh',hx'.trans ?_,hd'⟩
  gcongr
  exact max_le hd hd0
lemma Reach.soft (r:Reach R x d) (law:Soft R p C) (hC:1≤ C) (hg:C≤ g):
    Reach R (x+exp (-g)*(2+d)) (C*g):=by
  apply frequently_atTop.2
  intro W
  obtain ⟨w,⟨u,hu,h,hh,hx,hd⟩,step⟩:=
    (Frequently.and_eventually r (law g hg W)).exists
  obtain ⟨w',hw',h',hh',_,_,_,_,t,_,ht,_,hd',hx',_⟩:=step u hu h hh
  refine ⟨w',hw',u,hu,h',hh',hx'.trans ?_,hd'⟩
  have:exp (-g)≤ 1:=exp_le_one_iff.mpr (by linarith)
  gcongr 2
  linarith only [hd,ht,this]
lemma Reach.split (z:ℝ) (r:Reach R x d) (law:Soft R p C)
    (hC:1≤ C) (hg:C≤ g):
    Reach R (x+exp (-g)*(2+d)) (d-z+exp (-g)) ∨
    Reach R (x+C*p*g) (z+exp (-g)):=by
  refine or_iff_not_imp_right.mpr λ hn=>frequently_atTop.2 λ W=> ?_
  obtain ⟨W',bad⟩:=eventually_atTop.1 (not_frequently.mp hn)
  obtain ⟨w,⟨u,hu,h,hh,hx,hd⟩,step⟩:=
    (Frequently.and_eventually r (law g hg (max W W'))).exists
  obtain ⟨w',hw',h',hh',w'',hw'',h'',hh'',t,_,ht,hd',_,hx',hd'',hx''⟩:=
    step u hu h hh
  rcases le_total t z with hz|hz
  · exact (bad w'' ((le_max_right ..).trans hw'')
      ⟨u,hu,h'',hh'',hx''.trans (by gcongr),hd''.trans (by gcongr)⟩).elim
  refine ⟨w',(le_max_left ..).trans hw',u,hu,h',hh',hx'.trans ?_,hd'.trans (by gcongr)⟩
  have:exp (-g)≤ 1:=exp_le_one_iff.mpr (by linarith)
  gcongr 2
  linarith only [hd,ht,this]
structure Large (C y:ℝ):Prop where
  ci:1≤ C
  cy:C≤ y
  ten:10≤ y
  rate:y^20≤ exp y
lemma large_eventually (hC:1≤ C):∀ᶠ y in atTop,Large C y:=by
  filter_upwards [eventually_ge_atTop C,eventually_ge_atTop 10,
    (tendsto_exp_div_pow_atTop 20).eventually (eventually_ge_atTop 1)] with y hy h10 hrate
  exact ⟨hC,hy,h10,(one_le_div (by positivity:0 < y^20)).mp hrate⟩
end LP
end Sharp
namespace SQ.Setup
open Growth NSA Tally HX HX.Obj Square Square.Curve
open scoped Classical
open Foam Foam.Matches
variable {z:Station} (k:Setup z) {s:Slot}
lemma unit_space:k.space.volumeUnit=z.G.res k.len:=by
  exact (z.weftOK (Slot.good37 k.good_B k.gaps_R.2.2.2.le)).unit_X.trans k.dim_space
lemma weftOK (hs:s.Good k.f):z.WeftOK s:=z.weftOK (Slot.good37 hs k.fu37)
lemma unit_slot (hs:s.Good k.f):(z.X s).volumeUnit=z.G.res s.mu:=by
  rw [(k.weftOK hs).unit_X]
  exact z.dim_X (k.weftOK hs).1
variable (hs:s.Good k.f)
include hs
lemma weft_normalize (x:z.G.R)
    (m:k.f.Mod (x/(z.weft s).volumeUnit).val):
    (aE k.f.v (s.nu*(x/(z.weft s).volumeUnit).val) ((z.weftRate s*x).val)):=by
  have q:(aE k.f.v ((z.weftRate s*(z.weft s).volumeUnit).val) s.nu):=by
    rw [(k.weftOK hs).unit_weft]
    exact Scale.Tiny.mono (k.weftOK hs).1.weft_dim (k.fu37.trans z.gaps_d.1.le)
  have t:z.weftRate s*x=z.weftRate s*(z.weft s).volumeUnit *
      (x/(z.weft s).volumeUnit):=by
    field_simp [(z.weft s).volumeUnit_pos.ne']
  rw [t]
  rw [Scale.R.val_mul]
  exact AlmostEq.mul_right (AlmostEq.symm q) m
omit hs in
private lemma modQuot {G g:Scale} {a b:G.R} (l:0≤a) (h:a≤b) (p:0<b):g.Mod (a/b).val:=
  by
    have lo:(0:G.R).val≤(a/b).val:=Scale.R.val_le.mpr (div_nonneg l p.le)
    have hi:(a/b).val≤(1:G.R).val:=Scale.R.val_le.mpr ((div_le_one p).mpr h)
    rw [Scale.R.val_zero] at lo
    rw [Scale.R.val_one] at hi
    exact B35.unit g lo hi
lemma weaver_ratio (U:(z.X s).Sub):
    (aE k.f.v (((z.weaver s U).dim).val/(z.weft s).volumeUnit.val) (((z.rad s).hl s U).val/s.nu)):=by
  have n:=k.weft_normalize hs (z.weaver s U).dim (modQuot (Sub.dim_nonneg _)
    ((Sub.dim_le _).trans (dim_le_volumeUnit _)) (volumeUnit_pos _))
  rw [z.weaver_dim (k.weftOK hs).1,Scale.R.val_div] at n
  rw [mul_comm s.nu] at n
  exact D37.flip (D37.div (D37.flip n) (Slot.miNu37 hs) s.nu_pos)
lemma weaver_leak_ratio (U V:(z.X s).Sub):
    (aE k.f.v (((z.weaver s U).leak (z.weaver s V)).val/(z.weft s).volumeUnit.val) ((((z.rad s).hl s (U⊔V)).val-(z.rad s).hl s V)/s.nu)):=by
  have n:=k.weft_normalize hs ((z.weaver s U).leak (z.weaver s V)) (modQuot (Sub.leak_nonneg ..)
    ((Sub.leak_le_dim ..).trans ((Sub.dim_le _).trans (dim_le_volumeUnit _))) (volumeUnit_pos _))
  rw [z.weaver_leak (k.weftOK hs).1,Scale.R.val_div] at n
  rw [mul_comm s.nu] at n
  exact D37.flip (D37.div (D37.flip n) (Slot.miNu37 hs) s.nu_pos)
omit hs in
private lemma mf23:Matches (z.G.res k.f.v) k.f.v:=
  of_res _ _ (Scale.le_def.mp (k.ft37.trans k.tg37))
omit hs in
private lemma ml23 (x:z.G.R):Matches (x/z.G.res k.len) (x.val/k.len):=
  (of_val _ x).div (of_res _ _ (k.lm37.mono k.tg37)) (k.fl37.mod.mono (k.ft37.trans k.tg37))
omit hs in
private lemma mw23 (x:z.G.R):Matches (x/(z.weft s).volumeUnit) (x.val/(z.weft s).volumeUnit.val):=
  of_val _ _
variable {k} [Soundness]
namespace Depicts
variable {X Y:k.space.Sub} {U V:(z.X s).Sub}
lemma unit_dim (h:k.Depicts s X U):
    (aE (z.G.res k.f.v) (U.dim/(z.X s).volumeUnit) (X.dim/k.space.volumeUnit)):=by
  rw [k.unit_slot hs,k.unit_space]
  have u:=k.ft37.trans k.tg37
  apply (((of_val _ U.dim).div (of_res _ _ ((Slot.mu35 hs.1).mono u))
    ((Slot.miMu37 hs).mono u)).iff_aeq (k.ml23 _) k.mf23).mpr
  exact h.dim hs
lemma unit_weaver (h:k.Depicts s X U):
    (aE (z.G.res k.f.v) ((z.weaver s U).dim/(z.weft s).volumeUnit) (X.dim/k.space.volumeUnit)):=by
  rw [k.unit_space]
  apply ((of_val _ _).iff_aeq (k.ml23 _) k.mf23).mpr
  exact AlmostEq.trans (k.weaver_ratio hs U) (h.hl hs)
lemma unit_leak (h:k.Depicts s X U) (g:k.Depicts s Y V):
    (aL (z.G.res k.f.v) ((z.weaver s U).leak (z.weaver s V)/(z.weft s).volumeUnit) (X.leak Y/k.space.volumeUnit)):=by
  rw [k.unit_space]
  apply ((of_val _ _).iff_ale (k.ml23 _) k.mf23).mpr
  exact B35.seq (B35.left le_rfl (k.weaver_leak_ratio hs U V)) (h.hl_leak hs g)
lemma unit_leak_back (h:k.Depicts s X U) (g:k.Depicts s Y V):
    (aL (z.G.res k.f.v) (X.leak Y/k.space.volumeUnit) ((z.weaver s U).leak (z.weaver s V)/(z.weft s).volumeUnit+(-k.globalSec.d X/z.G.res k.len+-k.globalSec.d Y/z.G.res k.len)/z.G.res s.nu)):=by
  rw [k.unit_space]
  have u:=k.ft37.trans k.tg37
  have q:=((k.ml23 (-k.globalSec.d X)).add (k.ml23 (-k.globalSec.d Y))).div
    (of_res _ _ ((Slot.nu35 hs.1).mono u)) ((Slot.miNu37 hs).mono u)
  apply ((k.ml23 _).iff_ale ((of_val _ _).add q) k.mf23).mpr
  have t:=D37.frac (h.hl_leak_back hs g) (Slot.miNu37 hs) s.nu_pos
  rw [mul_div_cancel_right₀ _ s.nu_pos.ne'] at t
  refine B35.seq t (B35.combine (B35.right le_rfl (k.weaver_leak_ratio hs U V)) (B35.le (le_refl 0)) ?_)
  apply le_of_eq
  simp only [Scale.R.val_neg,Scale.R.val_div]
  ring
end Depicts
end SQ.Setup
namespace Sharp.LP
open Real Finset
namespace Integral
structure Grid (z:ℝ) where
  hz:0 < z
  small:z≤ 1/2
  N:ℕ
  q:ℕ
  qpos:0 < q
  ratio:z*q=2^N
variable {z:ℝ}
namespace Grid
def scale (g:Grid z) (i:ℕ):=z^2/2^g.N*2^i
def point (g:Grid z) (j:ℕ):=z*g.scale 0*j
def total (g:Grid z):ℕ:=g.q+2^g.N
lemma total_eq (g:Grid z):(g.total:ℝ)=(1+z)*g.q:=by
  unfold total
  push_cast
  linear_combination -g.ratio
lemma last (g:Grid z):g.scale g.N=z^2:=div_mul_cancel₀ _ (by positivity)
lemma scale_pos (g:Grid z) (i:ℕ):0 < g.scale i:=by
  have:=g.hz
  unfold scale
  positivity
lemma lt (g:Grid z):z < 1:=by linarith [g.small]
lemma scale_le (g:Grid z) {i:ℕ} (hi:i≤ g.N):g.scale i≤ 1:=by
  calc
    _≤ g.scale g.N:=by unfold scale; gcongr; norm_num
    _=z^2:=g.last
    _≤ 1:=pow_le_one₀ g.hz.le g.lt.le
lemma mem (g:Grid z) {j:ℕ} (hj:j < g.total):g.point j∈Set.Icc 0 1:=by
  have:=g.hz
  have:=g.scale_pos 0
  unfold point
  refine ⟨by positivity,?_⟩
  calc
    _≤ z*g.scale 0*g.total:=by gcongr
    _=(1+z)*(g.scale 0*(z*g.q)):=by rw [total_eq]; ring
    _=(1+z)*z^2:=by rw [g.ratio,scale,pow_zero,mul_one,div_mul_cancel₀]; positivity
    _≤ (1+(1:ℝ)/2)*(1/2)^2:=by gcongr <;> exact g.small
    _≤ 1:=by norm_num
lemma high (g:Grid z) {j:ℕ} (hj:j < g.q):g.point j∈Set.Icc 0 1:=
  g.mem (hj.trans_le (Nat.le_add_right ..))
lemma low (g:Grid z) {j:ℕ} (hj:j < g.total):g.point j∈Set.Icc 0 2:=
  ⟨(g.mem hj).1,(g.mem hj).2.trans (by norm_num)⟩
lemma shift (g:Grid z) (i j:ℕ):g.point (j+2^i)-g.point j=z*g.scale i:=by
  unfold point scale
  push_cast
  ring
lemma sum_shift {m q r:ℕ} (hr:q+r≤ m) {f t:ℕ→ℝ}
    (h:∀ j < q,f j≤ t (j+r)) (ht:∀ j < m,0≤ t j):
    ∑ j∈range q,f j≤ ∑ j∈range m,t j:=by
  calc
    _≤ ∑ j∈range q,t (j+r):=sum_le_sum λ j hj=>h j (mem_range.mp hj)
    _=∑ j∈(range q).image (·+r),t j:=by rw [sum_image]; intro i _ j _; exact add_right_cancel
    _≤ _:=sum_le_sum_of_subset_of_nonneg (by
      intro j hj
      obtain ⟨i,hi,rfl⟩:=mem_image.mp hj
      rw [mem_range] at hi ⊢; omega) (λ j hj _=>ht j (mem_range.mp hj))
def gap (g:Grid z) (K:ℝ) (H L:ℝ→Set Pair) (s:ℝ):=
  (∑ j∈range g.q,margin K z (H (g.point j)) s) -
  (∑ j∈range g.total,B (L (g.point j)) ((1-z)*s))
variable {K X:ℝ} {H L:ℝ→Set Pair}
lemma step (g:Grid z) (a:AtWidth H L X K) (hk:1≤ K)
    {i:ℕ} (hi:i≤ g.N):
    g.gap K H L (g.scale (i+1))≤ g.gap K H L (g.scale i):=by
  obtain ⟨_,hiH⟩:=a.high
  have hr:g.q+2^i≤ g.total:=by unfold total; gcongr
  have hs:=g.scale_pos i
  have hz:=g.hz
  have hz':=g.lt
  rw [show g.scale (i+1)=2*g.scale i by unfold scale; ring]
  unfold gap
  have aux:∀ a b c d:ℝ,a-c≤ b-d→a-b≤ c-d:=by intros; linarith
  apply aux
  rw [ ← sum_sub_distrib,← sum_sub_distrib]
  apply sum_shift hr
  · intro j hj
    have hl:=g.low (j:=j+2^i) (by omega)
    have hstep:=a.exchange _ (g.high hj) _ ⟨?_,hl.2⟩
    · rw [g.shift] at hstep
      exact exchange (okay_of (hiH _ (g.high hj))) (okay_of (a.low _ hl))
        hz hz' hs (g.scale_le hi) hk hstep
    · rw [← sub_pos,g.shift]
      positivity
  · intro j hj
    exact sub_nonneg.mpr ((okay_of (a.low _ (g.low hj))).mono (by positivity)
      (by gcongr; linarith))
lemma telescope (g:Grid z) (a:AtWidth H L X K) (hk:1≤ K):
    g.gap K H L (z^2)≤ g.gap K H L (g.scale 0):=by
  rw [← g.last]
  suffices ∀ i≤ g.N,g.gap K H L (g.scale i)≤ g.gap K H L (g.scale 0) from this _ le_rfl
  intro i hi
  induction i with
  | zero=>exact le_rfl
  | succ i ih =>
    have hi':i≤ g.N:=Nat.le_of_succ_le hi
    exact (g.step a hk hi').trans (ih hi')
lemma initial (g:Grid z) (a:AtWidth H L X K) (hk:1≤ K)
    (hint:∀ u∈Set.Icc 0 1,B (H u) (g.scale 0)≤ z):
    g.gap K H L (g.scale 0)≤ g.q*z:=by
  have hz:=g.hz
  have hz':=g.lt
  have hs:=g.scale_pos 0
  unfold gap
  refine (sub_le_self _ (sum_nonneg λ j hj =>
    (okay_of (a.low _ (g.low (mem_range.mp hj)))).nonneg (by positivity))).trans ?_
  conv_rhs=>rw [← nsmul_eq_mul,← card_range g.q,← sum_const]
  apply sum_le_sum
  intro j hj
  have ll:=hint _ (g.high (mem_range.mp hj))
  have hw:=w_nonneg hz hz'.le hs (g.scale_le (Nat.zero_le _)) hk
  unfold margin
  linear_combination (1-z)*ll+(1-z)*hw+sq_nonneg z
lemma terminal (g:Grid z) (a:AtWidth H L X K) (hk:1≤ K) (hx:0≤ X)
    (highB:∀ u∈Set.Icc 0 1,X+100*z*(X+K)≤ B (H u) (z^2)):
    g.q*z < g.gap K H L (z^2):=by
  have hz:=g.hz
  have hz':=g.lt
  let Y:=X+2*z*K
  have lowB:∀ j < g.total,B (L (g.point j)) ((1-z)*z^2)≤ Y:=by
    intro j hj
    have h:=a.low _ (g.low hj)
    calc
      _≤ X+(1-z)*z^2*(K+1):=(okay_of h).le (by positivity) h.2
      _≤ X+1*z*(2*K):=by gcongr <;> nlinarith
      _=_:=by unfold Y; ring
  unfold gap
  rw [lt_sub_iff_add_lt]
  calc
    _≤ g.q*z+∑ _j∈range g.total,Y:=
        (add_le_add) le_rfl (sum_le_sum λ j hj=>lowB j (mem_range.mp hj))
    _=∑ _j∈range g.q,(z+(1+z)*Y):=by
        simp only [sum_const,card_range,nsmul_eq_mul,total_eq]; ring
    _ < _:=?_
  apply sum_lt_sum_of_nonempty (nonempty_range_iff.mpr g.qpos.ne')
  intro j hj
  unfold margin
  calc
    _≤ z*K+(1+z)*X+2*(2*z*K):=by
        unfold Y
        linear_combination z*hk+2*z*K*hz'.le
    _ < (1-z)*(X+100*z*X+70*z*K):=by
        have hp:0 < 48*z*X+30*z*K:=by positivity
        linear_combination hp+(100*z*X+70*z*K)*g.small
    _≤ _:=by
        gcongr 1
        linarith only [w_small hz hz'.le hk,highB _ (g.high (mem_range.mp hj))]
end Grid
lemma width {K X:ℝ} {H L:ℝ→Set Pair} (a:AtWidth H L X K)
    (hk:1≤ K) (hx:0≤ X)
    (n:ℕ) (hn:(2:ℝ)≤ n) (hz:z=1/n):
    ∃ u∈Set.Icc 0 1,∃ h∈H u,
      h.x≤ X+100*z*(X+K) ∧ h.d≤ (X+100*z*(X+K))/z^2:=by
  have np:0 < n:=by exact_mod_cast (by linarith:(0:ℝ) < n)
  have zp:0 < z:=by rw [hz]; positivity
  obtain ⟨D,hi⟩:=a.high
  obtain ⟨N,hN⟩:=pow_unbounded_of_one_lt (z*(D+1)) (by norm_num:(1:ℝ) < 2)
  let g:Grid z:={
    hz:=zp
    small:=by rw [hz]; gcongr
    N:=N
    q:=n*2^N
    qpos:=by positivity
    ratio:=by rw [hz]; push_cast; field_simp
  }
  have hint:∀ u∈Set.Icc 0 1,B (H u) (g.scale 0)≤ z:=by
    intro u hu
    have high:=hi u hu
    refine ((okay_of high).le (g.scale_pos 0).le high.2).trans ?_
    rw [zero_add,Grid.scale,pow_zero,mul_one,div_mul_eq_mul_div,
      div_le_iff₀ (by positivity)]
    change z^2*(D+1)≤ z*2^N
    linear_combination z*hN.le
  by_contra no
  apply ((g.telescope a hk).trans (g.initial a hk hint)).not_gt
  apply g.terminal a hk hx
  intro u hu
  have ok:=okay_of (hi u hu)
  apply ok.inf
  intro h hh
  obtain ⟨hx',hd⟩:=ok.pos h hh
  by_contra! bad
  unfold value at bad
  refine no ⟨u,hu,h,hh,?_,(le_div_iff₀ (by positivity)).mpr ?_⟩
  · linear_combination bad.le+z^2*hd
  · linarith only [hx',bad,sq_nonneg z]
end Integral
open Filter
variable {K X p:ℝ} {R:Region}
lemma Seed.integrate (seed:Seed R X K) (hk:1≤ K) (hx:0≤ X)
    (n:ℕ) (hn:(2:ℝ)≤ n):
    let z:ℝ:=1/n
    Reach R (X+100*z*(X+K)) ((X+100*z*(X+K))/z^2):=by
  apply Eventually.frequently
  filter_upwards [seed] with w hw
  obtain ⟨_,a⟩:=hw
  exact Integral.width a hk hx n hn rfl
lemma Seed.precise (seed:Seed R X K) (hk:1≤ K) (hx:0≤ X)
    (hp:0 < p):∃ d,Reach R (X+p) d:=by
  obtain ⟨n,hn⟩:=exists_nat_gt (max 2 (100*(X+K)/p))
  obtain ⟨hn,bd⟩:=max_le_iff.mp hn.le
  refine ⟨_,(seed.integrate hk hx n hn).mono (add_le_add le_rfl ?_) le_rfl⟩
  rw [show 100*(1/(n:ℝ))*(X+K)=100*(X+K)/n by ring]
  exact (div_le_iff₀' (by positivity)).mpr ((div_le_iff₀ hp).mp bd)
end LP
end Sharp
namespace SQ.Setup
open Growth NSA Tally HX HX.Obj Square Square.Curve
open scoped Classical
open Foam Foam.Matches
variable {z:Station} {k:Setup z} {s:Slot}
variable [Soundness]
namespace Portrait
variable (hs:s.Good k.f)
variable {X Y:k.space.Flag} {U V:(z.X s).Flag}
variable {a:z.G.R}
section
include hs
lemma dist (h:k.Portrait s X U):Flag.SameDistribution k.f U X:=
  ⟨(k.ft37.trans k.tg37),h.fits,h.globalFits,λ t=>(h.cut t).unit_dim hs⟩
lemma weave_dist (h:k.Portrait s X U):Flag.SameDistribution k.f (z.weave s U) X:=
  ⟨(k.ft37.trans k.tg37),h.fits.map _,h.globalFits,λ t=>(h.cut t).unit_weaver hs⟩
lemma nowe_zero (h:k.Portrait s X U) (g:k.Portrait s Y V):
    (aL (z.G.res k.f.v) ((z.weave s U).nowe (z.weave s V) 0) (X.nowe Y 0)):=by
  rw [Flag.nowe_zero,Flag.nowe_zero]
  simp only [Flag.over_layer,←Piece.integral_div]
  apply Piece.Layer.both
  intro t
  simp only [Piece.Layer.Rule.Goal,Piece.div_val,Flag.overDensity_val]
  by_cases m:k.f.Mod t
  · right
    rw [Station.cut_weave,Station.cut_weave]
    exact ⟨(h.cut t).unit_leak hs (g.cut t),C38.rise (k.ft37.trans k.tg37) m⟩
  · left
    rw [(h.weave_dist hs).left.far m,(g.weave_dist hs).left.far m,
      h.globalFits.far m,g.globalFits.far m]
    simp
lemma nowe_zero_back (h:k.Portrait s X U) (g:k.Portrait s Y V):
    (aL (z.G.res k.f.v) (X.nowe Y 0) ((z.weave s U).nowe (z.weave s V) 0
     +(k.height X+k.height Y)/z.G.res s.nu)):=by
  unfold height
  rw [Flag.nowe_zero,Flag.nowe_zero]
  unfold Bundle.dg
  simp only [Flag.over_layer,Flag.lift_layer _ _ (k.globalSec.ld38 _),←Piece.integral_neg,
    ←Piece.integral_div,←Piece.integral_add]
  apply Piece.Layer.both
  intro t
  simp only [Piece.Layer.Rule.Goal,Piece.div_val,Piece.add_val,Piece.neg_val,
    Flag.overDensity_val,Flag.density_val]
  by_cases m:k.f.Mod t
  · right
    have zero:k.globalSec.d ((0:k.space.Flag).cut t)=0:=by
      rw [Flag.cut_zero]
      split
      · rw [Bundle.d_top,k.globalSec_vol]
      · rw [Bundle.d_bot]
    rw [Station.cut_weave,Station.cut_weave,zero,sub_zero,sub_zero]
    exact ⟨(h.cut t).unit_leak_back hs (g.cut t),C38.rise (k.ft37.trans k.tg37) m⟩
  · left
    rw [(h.weave_dist hs).left.far m,(g.weave_dist hs).left.far m,
      h.globalFits.far m,g.globalFits.far m]
    simp
lemma nowe (h:k.Portrait s X U) (g:k.Portrait s Y V) (m:k.f.Mod a.val):
    (aL (z.G.res k.f.v) ((z.weave s U).nowe (z.weave s V) a) (X.nowe Y a)):=by
  have t:=(h.shift (mr:=a.mod) m).nowe_zero hs g
  rwa [Station.weave_shift,Flag.nowe_shift,Flag.nowe_shift,zero_add,Scale.res_val] at t
lemma nowe_back (h:k.Portrait s X U) (g:k.Portrait s Y V) (m:k.f.Mod a.val):
    (aL (z.G.res k.f.v) (X.nowe Y a) ((z.weave s U).nowe (z.weave s V) a
     +(k.height X+k.height Y)/z.G.res s.nu)):=by
  have t:=(h.shift (mr:=a.mod) m).nowe_zero_back hs g
  rwa [k.height_shift,Station.weave_shift,Flag.nowe_shift,Flag.nowe_shift,
    zero_add,Scale.res_val] at t
lemma nd₁ (h:k.Portrait s X U) (g:k.Portrait s Y V):
    (aL (z.G.res k.f.v) ((z.weave s U).nd₁ (z.weave s V)) (X.nd₁ Y)):=by
  rw [Flag.nd₁_eq_nowe,Flag.nd₁_eq_nowe]
  exact AlmostLE.add (h.nowe_zero hs g) (g.nowe_zero hs h)
lemma nd₁_back (h:k.Portrait s X U) (g:k.Portrait s Y V):
    (aL (z.G.res k.f.v) (X.nd₁ Y) ((z.weave s U).nd₁ (z.weave s V)
     +2*((k.height X+k.height Y)/z.G.res s.nu))):=by
  rw [Flag.nd₁_eq_nowe,Flag.nd₁_eq_nowe]
  have t:=g.nowe_zero_back hs h
  rw [add_comm (k.height Y)] at t
  have e:=AlmostLE.add (h.nowe_zero_back hs g) t
  rw [two_mul,add_add_add_comm]
  exact e
lemma ntail (h:k.Portrait s X U) (g:k.Portrait s Y V) (m:k.f.Mod a.val):
    (aL (z.G.res k.f.v) ((z.weave s U).ntail (z.weave s V) a) (X.ntail Y a)):=
  Flag.ntail_le_approx (k.ft37.trans k.tg37)
    (h.weave_dist hs).left (g.weave_dist hs).left m (λ _ n _=>h.nowe hs g n)
lemma nd (h:k.Portrait s X U) (g:k.Portrait s Y V):
    (aL (z.G.res k.f.v) ((z.weave s U).nd (z.weave s V)) (X.nd Y)):=
  Flag.nd_le_approx (k.ft37.trans k.tg37) (h.weave_dist hs).left (g.weave_dist hs).left
    (λ _ m _=>h.nowe hs g m) (λ _ m _=>g.nowe hs h m)
lemma nd_le (h:k.Portrait s X U) (g:k.Portrait s Y V):
    (aL (z.G.res k.f.v) (U.nd V) (2*X.nd Y)):=by
  have hw:=k.weftOK hs
  have p:=mul_le_mul_of_nonneg_right (@Station.WeftOK.ratio_two z s)
    ((z.weave s U).nd_nonneg (z.weave s V))
  apply AlmostLE.trans (AlmostLE.of_le ((hw.nd U V).2.trans p))
  exact AlmostLE.mul_left_nonneg (h.nd hs g) zero_le_two
    (by simpa only [one_add_one_eq_two] using Grow.add (Grow.refl (g:=z.G.res k.f.v) 1) (Grow.refl 1))
lemma nd₁_le (h:k.Portrait s X U) (g:k.Portrait s Y V):
    (aL (z.G.res k.f.v) (U.nd₁ V) (2*X.nd₁ Y)):=by
  have hw:=k.weftOK hs
  have p:=mul_le_mul_of_nonneg_right (@Station.WeftOK.ratio_two z s)
    ((z.weave s U).nd₁_nonneg (z.weave s V))
  apply AlmostLE.trans (AlmostLE.of_le ((hw.nd₁ U V).2.trans p))
  exact AlmostLE.mul_left_nonneg (h.nd₁ hs g) zero_le_two
    (by simpa only [one_add_one_eq_two] using Grow.add (Grow.refl (g:=z.G.res k.f.v) 1) (Grow.refl 1))
lemma unique (h:k.Portrait s X U) (g:k.Portrait s X V):k.f.Tiny (U.nd V).val:=by
  have b:=h.nd_le hs g
  rw [Flag.nd_self,mul_zero] at b
  have e:=(C38.pass (k.ft37.trans k.tg37)).mp b
  rw [Scale.R.val_zero] at e
  change k.f.Tiny (max ((U.nd V).val-0) 0) at e
  have p:(0:z.G.R).val≤(U.nd V).val:=Scale.R.val_le.mpr (U.nd_nonneg V)
  rw [Scale.R.val_zero] at p
  rwa [sub_zero,max_eq_left p] at e
variable {m:Scale}
variable (h:k.Portrait s X U) (g:k.Portrait s Y V)
variable (le:m≤ k.f) (low:m.Tiny s.nu⁻¹)
variable (x:m.Mod (k.height X)) (y:m.Mod (k.height Y))
include h g le low x y
lemma nowe_low (ma:k.f.Mod a.val):
    (aE (z.G.res m.v) ((z.weave s U).nowe (z.weave s V) a) (X.nowe Y a)):=by
  have u:=k.ft37.trans k.tg37
  have j:=le.trans u
  have w:Matches ((k.height X+k.height Y)/z.G.res s.nu)
      (((k.height X).val+(k.height Y).val)/s.nu):=
    ((of_val _ _).add (of_val _ _)).div (of_res _ _ ((Slot.nu35 hs.1).mono u)) ((Slot.miNu37 hs).mono u)
  have t:m.Tiny (((k.height X+k.height Y)/z.G.res s.nu).val):=by
    have e:=Scale.Tiny.mono (G:=z.G) w j
    have l:=low.mul_mod (x.add y)
    rw [mul_comm,←div_eq_mul_inv] at l
    simpa only [sub_add_cancel] using e.add l
  apply (C38.same j).mpr
  refine B36.anti (B35.weaken le ((C38.pass u).mp (h.nowe hs g ma))) ?_
  have e:=B35.weaken le ((C38.pass u).mp (h.nowe_back hs g ma))
  exact B35.seq e (B35.bound t (by rw [Scale.R.val_add,add_sub_cancel_left]))
lemma nd₁_low :
    (aE (z.G.res m.v) ((z.weave s U).nd₁ (z.weave s V)) (X.nd₁ Y)):=by
  rw [Flag.nd₁_eq_nowe,Flag.nd₁_eq_nowe]
  have mz:k.f.Mod (0:z.G.R).val:=k.f.mod_zero
  exact AlmostEq.add (h.nowe_low hs g le low x y mz) (g.nowe_low hs h le low y x mz)
lemma nd_low (fx:X.Fits m) (fy:Y.Fits m):
    (aE (z.G.res m.v) ((z.weave s U).nd (z.weave s V)) (X.nd Y)):=
  AlmostLE.antisymm
    ((C38.pass (le.trans (k.ft37.trans k.tg37))).mpr (B35.weaken le ((C38.pass (k.ft37.trans k.tg37)).mp (h.nd hs g))))
    (Flag.nd_le_approx (le.trans (k.ft37.trans k.tg37)) fx fy
      (λ _ ma _=>AlmostEq.le (AlmostEq.symm (h.nowe_low hs g le low x y (ma.mono le))))
      (λ _ ma _=>AlmostEq.le (AlmostEq.symm (g.nowe_low hs h le low y x (ma.mono le)))))
end
end Portrait
end SQ.Setup
namespace Sharp.LP
open Real Filter
namespace Coarse
variable {C y t M X K:ℝ} {R:Region}
def fee (C t M g d:ℝ):=
  C*g^4*(d+exp (-g)+M⁻¹)+C*(t+g)
lemma step (law:Hard R M C (λ g=>C*(t+g))) (hC:1≤ C)
    {x d g:ℝ} (r:Reach R x d) (hg:C≤ g) (hd:0≤ d):
    Reach R (x+fee C t M g d) (exp (-g)):=by
  rw [fee,← add_assoc]
  exact r.hard law hC hg hd
lemma first (hC:1≤ C) (ht:C≤ t) (hm:M⁻¹≤ 1):
    fee C t M C (404*C*t)≤ (406*C^6+2*C)*t:=by
  have h1:1≤ t:=hC.trans ht
  have he:exp (-C)≤ 1:=exp_le_one_iff.mpr (by linarith)
  have hi:=one_le_mul_of_one_le_of_one_le hC h1
  unfold fee
  calc
    _≤ C*C^4*(404*C*t+C*t+C*t)+C*(t+t):=by
        have he':=he.trans hi
        have hm':=hm.trans hi
        gcongr
    _=_:=by ring
lemma second (hC:1≤ C) (hy:C≤ y) (hyt:y≤ t) (ht:y^4=t) (hm:M⁻¹≤ 1):
    fee C t M y (exp (-C))≤ 5*C*t:=by
  have h1:1≤ t:=by linarith
  have he:exp (-C)≤ 1:=exp_le_one_iff.mpr (by linarith)
  have he':exp (-y)≤ 1:=exp_le_one_iff.mpr (by linarith)
  rw [fee,ht]
  calc
    _≤ C*t*(1+1+1)+C*(t+t):=by gcongr
    _=_:=by ring
lemma third (h:Large C y) (hyt:y≤ t) (ht:y^4=t) (hm:M⁻¹≤ exp (-y)):
    fee C t M (10*t) (exp (-y))≤ 14*C*t:=by
  obtain ⟨ci,cy,ten,rate⟩:=h
  have h1:1≤ t:=by linarith
  have he:exp (-(10*t))≤ exp (-y):=exp_le_exp.mpr (by linarith)
  have hprod:(10*t)^4*exp (-y)≤ t:=by
    refine le_trans ?_ h1
    rw [exp_neg,← div_eq_mul_inv,div_le_one (exp_pos _)]
    calc
      _≤ (y*t)^4:=by gcongr
      _=y^20:=by rw [← ht]; ring
      _≤ _:=rate
  unfold fee
  linear_combination C*(10*t)^4*he+C*(10*t)^4*hm+3*C*hprod
def factor (C:ℝ):=122*C+406*C^6
lemma run (h:Large C y) (ht:y^4=t) (hm:exp (t/10)≤ M)
    (hx:0≤ X) (hk:1≤ K) (hxt:X≤ C*t) (hkt:K≤ C*t)
    (seed:Seed R X K) (law:Hard R M C (λ g=>C*(t+g))):
    Reach R (factor C*t) (exp (-10*t)):=by
  have ci:=h.ci
  have cy:=h.cy
  have ten:=h.ten
  have hy2:y^2≤ t:=by rw [← ht]; exact pow_le_pow_right₀ (by linarith) (by decide)
  have hy:y≤ t/10:=by nlinarith only [hy2,ten]
  have hyt:y≤ t:=by linarith
  have ht1:1≤ t:=by linarith
  have hm':M⁻¹≤ exp (-y):=by
    rw [exp_neg]
    exact inv_anti₀ (exp_pos _) ((exp_le_exp.mpr hy).trans hm)
  have hm1:M⁻¹≤ 1:=hm'.trans (exp_le_one_iff.mpr (by linarith))
  have r0:Reach R (101*C*t) (404*C*t):=by
    apply (seed.integrate hk hx 2 (by norm_num)).mono <;> push_cast
    · linear_combination 51*hxt+50*hkt
    · linear_combination 204*hxt+200*hkt
  have r1:=step law ci r0 le_rfl (by positivity)
  have r2:=step law ci r1 cy (by positivity)
  have r3:=step law ci r2 (by linarith:C≤ 10*t) (by positivity)
  rw [neg_mul]
  refine r3.mono ?_ le_rfl
  unfold factor
  linarith only [first ci (cy.trans hyt) hm1,second ci cy hyt ht hm1,third h hyt ht hm']
lemma main (C:ℝ) (hC:1≤ C):
    ∃ D:ℝ,1≤ D ∧
      ∀ᶠ t:ℝ in atTop,∀ M:ℝ,exp (t/10)≤ M →
      ∀ R X K,0≤ X→X≤ C*t→1≤ K→K≤ C*t →
      Seed R X K →
      Hard R M C (λ g=>C*(t+g)) →
      Reach R (D*t) (exp (-10*t)):=by
  refine ⟨factor C,by unfold factor; linarith [show 0≤ C^6 by positivity],?_⟩
  have large:∀ᶠ t in atTop,Large C (sqrt (sqrt t)):=
    (tendsto_sqrt_atTop.comp tendsto_sqrt_atTop).eventually (large_eventually hC)
  filter_upwards [large,eventually_ge_atTop 0] with t h ht
  intro M hm R X K hx hxt hk hkt seed law
  exact run h (by rw [show 4=2*2 by rfl,pow_mul,sq_sqrt (sqrt_nonneg t),sq_sqrt ht])
    hm hx hk hxt hkt seed law
end Coarse
end LP
end Sharp
namespace Sharp.LP
open Real
namespace Iterate
lemma exp_step (y:ℝ):2*exp (-(y+1))≤ exp (-y):=by
  calc
    _≤ exp 1*exp (-(y+1)):=by gcongr; linarith [add_one_le_exp (1:ℝ)]
    _=_:=by rw [← exp_add]; congr 1; ring
variable {C p X K M y d G:ℝ} {R:Region}
lemma softFee (h:Large C y) (hd:d≤ C*(5*(y+1))):
    exp (-(5*y))*(2+d)≤ exp (-4*y):=by
  obtain ⟨ci,cy,ten,rate⟩:=h
  have y1:1≤ y:=by linarith
  have bd:2+d≤ exp y:=by
    calc
      _≤ 2+y*(5*(y+1)):=add_le_add le_rfl (hd.trans (by gcongr))
      _≤ y^3:=by nlinarith [mul_nonneg (sq_nonneg y) (sub_nonneg.mpr ten)]
      _≤ y^20:=by gcongr; decide
      _≤ _:=rate
  calc
    _≤ exp (-(5*y))*exp y:=by gcongr
    _=_:=by rw [← exp_add]; congr 1; ring
lemma downStep (h:Large C y) (law:Soft R p C)
    (r:Reach R (X+p+2*exp (-(y+1))) (C*(5*(y+1)))):
    Reach R (X+p+2*exp (-y)) (C*(5*y)):=by
  have hg:C≤ 5*y:=by linarith [h.cy,h.ten]
  apply (r.soft law h.ci hg).mono _ le_rfl
  have:exp (-4*y)≤ exp (-y):=exp_le_exp.mpr (by linarith [h.ten])
  linarith only [softFee h le_rfl,this,exp_step y]
lemma down (big:∀ y ≥ G,Large C y) (hp:exp (-G)≤ p) (hx:0≤ X) (hk:1≤ K)
    (seed:Seed R X K) (law:Soft R p C):
    Reach R (X+3*p) (C*(5*G)):=by
  let P (y:ℝ):=Reach R (X+p+2*exp (-y)) (C*(5*y))
  have ci:=(big G le_rfl).ci
  have hG:=(big G le_rfl).ten
  have desc (n:ℕ):P (G+n)→P G:=by
    induction n with
    | zero=>simp
    | succ n ih =>
      rw [Nat.cast_succ,← add_assoc]
      exact λ h=>ih (downStep (big _ (by simp)) law h)
  obtain ⟨d,r⟩:=seed.precise hk hx ((exp_pos _).trans_le hp)
  obtain ⟨n,hn⟩:=exists_nat_gt d
  have atG:P G:=by
    apply desc n
    exact r.mono (by simp; positivity) (by nlinarith)
  exact Reach.mono atG (by linarith) le_rfl
lemma clip (big:∀ y ≥ G,Large C y) (hp:exp (-G)≤ p) (hx:0≤ X) (hk:1≤ K)
    (seed:Seed R X K) (law:Soft R p C):
    Reach R (X+(4+10*C*G)*p) (exp (-2*G)):=by
  have h:=big G le_rfl
  have hG:=h.ten
  have hp0:0 < p:=(exp_pos _).trans_le hp
  let cost d:=X+3*p+p*(C*(5*G)-d)
  let S:={d | d≤ C*(5*G) ∧ Reach R (cost d) d}
  have ne:S.Nonempty:=⟨_,le_rfl,by simpa [cost] using down big hp hx hk seed law⟩
  have bd:BddBelow S:=⟨-1,λ _ hd=>hd.2.lower seed⟩
  obtain ⟨d,hdS,near⟩:=exists_lt_of_csInf_lt ne (lt_add_of_pos_right _ (exp_pos (-3*G)))
  have hd:=hdS.1
  have hg:C≤ 5*G:=by linarith [h.cy]
  rcases hdS.2.split (exp (-3*G)+exp (-(5*G))) law h.ci hg with r | r
  ·
    exfalso
    have hd':d≤ C*(5*(G+1)):=by linarith only [hd,h.ci]
    have better:d-exp (-3*G)∈S:=by
      refine ⟨(sub_le_self _ (exp_pos _).le).trans hd,r.mono ?_ (by linarith)⟩
      have fee:=softFee h hd'
      rw [show -4*G=-G+-3*G by ring,exp_add] at fee
      unfold cost
      linear_combination fee+exp (-3*G)*hp
    linarith only [csInf_le bd better,near]
  ·
    refine r.mono ?_ ?_
    · unfold cost
      linear_combination p*(hdS.2.lower seed)
    · have:exp (-(5*G))≤ exp (-3*G):=exp_le_exp.mpr (by linarith)
      calc
        _≤ 3*exp (-3*G):=by linarith
        _≤ exp G*exp (-3*G):=by gcongr; linarith [add_one_le_exp G]
        _=_:=by rw [← exp_add]; congr 1; ring
lemma hardFactor (h:Large C y):
    2*(C*(2*(y+1))^4)≤ exp y ∧
    C*(2*(y+1))^4≤ 16*((y+1)^6-y^6):=by
  obtain ⟨ci,cy,ten,rate⟩:=h
  have y1:1≤ y:=by linarith
  constructor
  · have hy:2*(y+1)≤ y^2:=by nlinarith
    calc
      _≤ y*(y*(y^2)^4):=by gcongr; linarith
      _=y^10:=by ring
      _≤ y^20:=by gcongr; decide
      _≤ _:=rate
  · have cy':C≤ y+1:=by linarith
    have pow:y^5≤ (y+1)^5:=by gcongr; linarith
    linear_combination (2*(y+1))^4*cy'+16*y*pow
def upCost (M X y:ℝ):=X-2*exp (-y)+16*y^6*M⁻¹
lemma upStep (h:Large C y) (hm:1≤ M) (law:Hard R M C (λ _=>0))
    (r:Reach R (upCost M X y) (exp (-2*y))):
    Reach R (upCost M X (y+1)) (exp (-2*(y+1))):=by
  have hg:C≤ 2*(y+1):=by linarith [h.cy,h.ten]
  rw [neg_mul]
  apply (r.hard law h.ci hg (exp_pos _).le).mono _ le_rfl
  obtain ⟨factor,dy⟩:=hardFactor h
  have ci:=h.ci
  have he:exp (-(2*(y+1)))≤ exp (-2*y):=exp_le_exp.mpr (by linarith)
  have hid:exp y*exp (-2*y)=exp (-y):=by rw [← exp_add]; congr 1; ring
  unfold upCost
  linear_combination exp (-2*y)*factor+M⁻¹*dy+C*(2*(y+1))^4*he+hid+exp_step y
lemma up (big:∀ y ≥ G,Large C y) (hm:1≤ M)
    (law:Hard R M C (λ _=>0)) (r:Reach R X (exp (-2*G))) (g:ℝ):
    Reach R (X+2*exp (-G)+16*g^6*M⁻¹) (exp (-g)):=by
  have hG:=(big G le_rfl).ten
  rcases le_total g (2*G) with hg|hg
  · exact r.mono ((le_add_of_nonneg_right (by positivity:0≤ 2*exp (-G))).trans
      (le_add_of_nonneg_right (by positivity))) (exp_le_exp.mpr (by linarith))
  have iterate (n:ℕ):
      Reach R (upCost M (X+2*exp (-G)) (G+n)) (exp (-2*(G+n))):=by
    induction n with
    | zero =>
      rw [Nat.cast_zero,add_zero,upCost,add_sub_cancel_right]
      exact r.mono (le_add_of_nonneg_right (by positivity)) le_rfl
    | succ n ih =>
      rw [Nat.cast_succ,← add_assoc]
      exact upStep (big _ (by simp)) hm law ih
  have hy:G+⌈g/2-G⌉₊≤ g:=by
    linarith [Nat.ceil_lt_add_one (by linarith:0≤ g/2-G)]
  refine (iterate ⌈g/2-G⌉₊).mono ?_ (exp_le_exp.mpr (by linarith [Nat.le_ceil (g/2-G)]))
  unfold upCost
  exact add_le_add (sub_le_self _ (by positivity)) (by gcongr)
end Iterate
end LP
end Sharp
end RankCircuits
end OAI.NumberTheory
end
