import Conjectures.Bsd.ClosureOaiPort02.OAI_NumberTheory_EllipticRank_Ambient_Menu_Baskets
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P070
/- SPDX-License-Identifier: Apache-2.0
Modified for this proof from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
CGandGameEngineLearner/goldbach-proofs@e1d01966a06688ad52742408695dc1c57c922722
and cadamcat/tate-shafarevich-finiteness-lean4@7f684fc5d47bc2c0db67b59a84d9485c237994bf.
https://www.apache.org/licenses/LICENSE-2.0 -/
noncomputable section
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits Stage Stage.Obj Tower WC WC.Bundle Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
open OAI.NumberTheory.RankCircuits.Square (Stamp)
variable {D:Script} {W:WC D.wt} [W.Sound] {s t:Stamp}
namespace Board
variable (P:Board D W s)
open Classical in
def Twist (q:Nat.Primes) (x:ℝ):P.Bases :=
  fun u=>if u.1=q then P.shift u x (P.enf u) else P.enf u
lemma twist_fin (q x):∀ᶠ u in cofinite,P.Twist q x u=P.enf u :=
  (D.eventually_fst_ne q).mono fun _ hu=>ite_eq_right hu
abbrev twisted (q x w) :=
  (P.sep w).modify (P.Twist q x) (P.twist_fin q x)
variable {P}
lemma Inter.integral_twisted {Q:Board D W t} {f:(OAI.NumberTheory.RFS.Stage.Obj.Hom P.obj Q.obj)} {w}
    (hi:P.Inter Q f) (h:(P.sep w).Integral (Q.sep w) f) (q x) :
    (P.twisted q x w).Integral (Q.twisted q x w) f:=by
  refine Integral.modify _ _ _ _ h (fun u => ?_)
  unfold Twist
  split
  · exact hi.sends_shift (w:=w) (w':=w)
      (h.specialize u).sync (h.specialize u).sends x
  · exact (h.specialize u).sends
namespace Olden
variable (h:P.Olden)
include h
lemma twisted_spec (q x w w' u) :
    (P.sep w).Spec (P.twisted q x w') (P.vert (D.pow q x)) u
      (P.hot u (D.lift (D.pow q x))):=by
  refine ⟨P.sync (D.rat_lift (D.rat_pow ..)) w w' u, ?_⟩
  change Tower.Hom.Sends _ _ (P.Twist q x u)
  unfold Twist
  split
  · subst q
    exact P.sends_shift ..
  · exact h.enf_maps (D.rat_lift (D.rat_pow ..)) u (fun _ =>
      Op.integralAt_qpow_other _ _ _ _ (Ne.symm ‹_›))
lemma integral_twisted_iff (q x w w') :
    (P.sep w).Integral (P.twisted q x w') (P.vert (D.pow q x)) ↔
    (P.can w).Integral (P.tilt w' (D.fiber q) x) (P.vert (D.pow q x)):=by
  have e:∀ᶠ u in cofinite,P.Twist q x u=P.tiltBases (D.fiber q) x u :=
    ((P.twist_fin q x).and (P.enf_fin.and (P.tiltBases_fin (D.fiber q) x))).mono
      (fun _ z=>(z.1.trans z.2.1).trans z.2.2.symm)
  refine fee_modify_iff (A:=P.can w) (B:=P.tilt w' (D.fiber q) x) _ _ P.enf_fin e ?_
  intro u
  have g:=h.twisted_spec q x w w' u
  refine .inr ⟨_,⟨g.sync,?_⟩,g.sends⟩
  change Tower.Hom.Sends _ _ (P.tiltBases (D.fiber q) x u)
  rw [tiltBases]
  split
  · obtain rfl:=(D.mem_fiber _ _).mp ‹_›
    exact P.sends_shift ..
  · exact h.pow_other u (Ne.symm ((D.mem_fiber _ _).not.mp ‹_›)) x
end OAI.NumberTheory.RFS.Board.Olden
end
noncomputable section
namespace OAI.NumberTheory.RFS
namespace Assembly
open OAI.NumberTheory.RankCircuits EC Conjectures.Bsd.SeedC03.HeckeWeil.AR Terminal
variable {E:Geo} {u:Param} {a:ActData E u} {n k:ℕ}
structure Experiment (a:ActData E u) (n k:ℕ) where
  dim:Dimensions n k
  l:Layout u (Word u n k)
  q:a.arena.Offsets
  τ:Fin k→u.Γ
  e:Fin u.d→ℤ
  balanced (v):Balanced (tags (q v) e ∘ l.mark)
  switch (i:Step n k):Switch a.arena (Word u n k)
  ev (i:Step n k) (b:Bool):Finset (FinEmb a.K a.arena.p)
  sh (i:Step n k) (b:Bool):FinEmb a.K a.arena.p→Word u n k→u.Γ
  realizes (i b) :
    (switch i).Realizes (ev i b) (sh i b) (fun v=>tags (q v) e)
  allowed (i b w):l.shift (sh i b w)∈moves l τ i b
namespace Experiment
variable (x:Experiment a n k)
def read (v):=tags (n:=n) (k:=k) (x.q v) x.e
def moves:Moves n k:=Assembly.moves x.l x.τ
def event (i:Step n k) (b:Bool):Event u a.script a.arena.p where
  ev:=x.ev i b
  gate w:=x.l.shift (x.sh i b w)
  mass:=by
    rw [← a.script.card_finEmb a.arena.p, ← Nat.card_eq_fintype_card]
    exact (x.realizes i b).mass
include x in
lemma entropy :
    u.h≤Real.log (Nat.card (Tags u n k)) ∧
    Real.log (Nat.card (Tags u n k))≤u.L^(0.001:ℝ)*u.h:=by
  rw [Tags,Nat.card_fun,Nat.cast_pow,Real.log_pow, ← Param.g,Step,Nat.card_prod,
    Nat.card_fin,Nat.card_fin,Nat.cast_mul,x.dim.blocks,x.dim.digits]
  constructor <;> (rw [u.g_real];first | linarith only [u.h_pos] | have a:=u.coefL (a:=0.0005) (c:=1e70) (by norm_num) (by norm_num);rw [show (0.001:ℝ)=0.0005+0.0005 by norm_num,Real.rpow_add u.L_pos];linarith only [mul_le_mul_of_nonneg_right (mul_self_le_mul_self (by norm_num) a) u.h_pos.le,u.h_pos])
variable [FlagTheory.{1}] {B:Type} {w:VPlace a.K a.arena.p→ℝ}
def test (s:Ops.Site w B):=testR s x.q x.l x.e
lemma ready {s:Ops.Site w B} {q:a.arena.Offsets} (prep:a.arena.Prepared q)
    {bill:ℚ→(B→ℝ)→ℝ}
    (h:∀ {n k} (x:Experiment a n k),
      Winnable s.meter x.moves (signal s x.l)
        (s.leaf (x.test s)) (fun z=>bill z s.budget≤21) target) :
    Ready s q bill:=by
  intro n k dim l τ e he bal
  let X (i:Step n k) (w:Word u n k):=(w i).1.1
  let Z (i:Step n k) (w:Word u n k):=(w i).1.2
  let b (i:Step n k) (w:Word u n k):=(w i).2
  choose f ev hf using (fun i=>prep e he (τ i.2) _ (X i) (Z i) (b i))
  exact h {
    dim:=dim
    l:=l
    q:=q
    τ:=τ
    e:=e
    balanced:=bal
    switch:=f
    ev:=ev
    sh i c:=a.arena.target q (X i) (b i) (τ i.2) c
    realizes i c:=(hf i c).mono (fun _ a=>a i) (fun _ _=>rfl)
    allowed i c w:=⟨horiz (q (VPlace.mk w)),rfl⟩
  }
end Experiment
end Assembly
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
variable {p q:Nat.Primes} {d e:ℝ}
lemma Script.bezout (D:Script) (hp:p≠q) (hd:0≤d) (he:0≤e) :
    ∃ g h:D.R,D.pow q e*g+D.pow p d*h=1 ∧
      g.Good D.n∧g.Scalar∧h.Good D.n∧h.Scalar:=by
  have h1:(1:D.R).Good D.n:=Op.good_one
  obtain ⟨g,h,b,u,v,_,_,l,r⟩:=h1.split hp hd he (by simpa using add_nonneg hd he)
  exact ⟨g,h,b.symm,u,l.scalar Op.scalar_one',v,r.scalar Op.scalar_one'⟩
namespace Square
variable {D:Script} (S:Square D)
lemma low_pow_inverse (hp:p≠q) (d:ℝ) (he:0≤e) :
    ∃ g:D.R,g.Good D.n∧g.Scalar∧S.lowAct p d (D.pow q e*g)=1:=by
  rcases le_total d 0 with hd|hd
  · exact ⟨1,Op.good_one,Op.scalar_one',Stage.Obj.Hom.ext fun _=>(S.subsingleton_V hd).elim ..⟩
  obtain ⟨g,h,b,hg,hs,hh,_⟩:=D.bezout hp hd he
  have k:=S.lowAct_add p d ((D.good_pow q he).mul hg) ((D.good_pow p hd).mul hh)
  rw [b,S.lowAct_one,S.lowAct_mul p d (D.good_pow p hd) hh,
    S.lowAct_pow_zero p hd,zero_mul,add_zero] at k
  exact ⟨g,hg,hs,k.symm⟩
lemma low_separate (hp:p≠q) (d e:ℝ) :
    ∃ g:D.R,g.Good D.n∧g.Scalar∧S.lowAct p d g=1∧S.lowAct q e g=0:=by
  rcases le_total e 0 with he|he
  · exact ⟨1,Op.good_one,Op.scalar_one',S.lowAct_one p d,
      Stage.Obj.Hom.ext fun _=>(S.subsingleton_V he).elim ..⟩
  obtain ⟨g,hg,hs,b⟩:=S.low_pow_inverse hp d he
  refine ⟨_,(D.good_pow q he).mul hg,(D.scalar_pow ..).mul hs,b, ?_⟩
  rw [S.lowAct_mul q e (D.good_pow q he) hg,S.lowAct_pow_zero q he,zero_mul]
end Square
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits Conjectures.Bsd.SeedC03.HeckeWeil.AR Tower WC Filter
open OAI.NumberTheory.RankCircuits.Square (Stamp)
variable {D:Script} [TapeTheory]
namespace Square
variable (S:Square D)
  (view:∀ s,S.tape.Cut→(S.slot s).obj.Cut)
  (B:S.tape.Hist) (s:S.menu)
def guard (m:Move D.K S.tape.Cut) (u:FinPlace D.K):(S.slot s).obj.Cut :=
  view s m.X⊔((S.slot s).pr {σ | D.here u σ≠m.v}).range
def adjust (u:FinPlace D.K) (L:((S.slot s).loc u).Lat) :
    ((S.slot s).loc u).Lat :=
  List.foldr (fun m M=>if u.1=m.v.1
    then ((S.slot s).red u (S.guard view s m u)).part M ((S.slot s).shift u m.d M)
    else M) L B
@[simp] theorem adjust_nil (u L):S.adjust view [] s u L=L:=rfl
lemma adjust_cons (m u L) :
    S.adjust view (m :: B) s u L =
      if u.1=m.v.1 then
        ((S.slot s).red u (S.guard view s m u)).part (S.adjust view B s u L)
          ((S.slot s).shift u m.d (S.adjust view B s u L))
      else S.adjust view B s u L:=rfl
lemma adjust_fin :
    ∀ᶠ u in cofinite, ∀ L,S.adjust view B s u L=L:=by
  induction B with
  | nil=>simp
  | cons m B ih =>
    filter_upwards [D.eventually_fst_ne m.v.1,ih] with u hu he L
    rw [S.adjust_cons,ite_eq_right hu,he]
def basesWith:(S.slot s).Bases :=
  fun u=>S.adjust view B s u ((S.slot s).base u)
def enfsWith:(S.slot s).Bases :=
  fun u=>S.adjust view B s u ((S.slot s).enf u)
lemma bases_fin:∀ᶠ u in cofinite,S.basesWith view B s u=(S.slot s).base u :=
  (S.adjust_fin view B s).mono fun _ h=>h _
lemma enfs_enf:∀ᶠ u in cofinite,S.enfsWith view B s u=(S.slot s).enf u :=
  (S.adjust_fin view B s).mono fun _ h=>h _
lemma enfs_fin:∀ᶠ u in cofinite,S.enfsWith view B s u=(S.slot s).base u :=
  ((S.enfs_enf view B s).and (S.slot s).enf_fin).mono fun _ h=>h.1.trans h.2
abbrev chargedWith (w:ℝ):S.W.Bundle :=
  ((S.slot s).can w).modify (S.basesWith view B s) (S.bases_fin view B s)
abbrev apartWith (w:ℝ):S.W.Bundle :=
  ((S.slot s).sep w).modify (S.enfsWith view B s) (S.enfs_enf view B s)
end Square
namespace FinSum
variable (S:FinSum D)
abbrev bases:=S.basesWith S.view
abbrev enfs:=S.enfsWith S.view
abbrev charged:=S.chargedWith S.view
abbrev apart:=S.apartWith S.view
lemma bases_fin (B s):∀ᶠ u in cofinite,S.bases B s u=(S.slot s).base u :=
  S.toSquare.bases_fin ..
lemma enfs_fin (B s):∀ᶠ u in cofinite,S.enfs B s u=(S.slot s).base u :=
  S.toSquare.enfs_fin ..
end FinSum
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits Conjectures.Bsd.SeedC03.HeckeWeil.AR Stage
open OAI.NumberTheory.RankCircuits.Square (Stamp)
variable {D:Script}
variable [TapeTheory]
namespace Square
variable {S:Square D} {Good:S.tape.Cut→Prop}
  {view:∀ s,S.tape.Cut→(S.slot s).obj.Cut}
namespace Core
variable (H:S.Core Good view) {X Y:S.tape.Cut} {T:D.R}
include H
lemma inf (hx:Good X) (hy:Good Y):Good (X⊓Y):=by
  simpa [S.tape.act_one] using (H.grade hx hy Op.good_one).1
lemma sup (hx:Good X) (hy:Good Y):Good (X⊔Y):=by
  simpa [S.tape.act_one] using (H.grade hx hy Op.good_one).2
lemma view_inf (s) (hx:Good X) (hy:Good Y) :
    view s (X⊓Y)=view s X⊓view s Y:=by
  simpa [S.tape.act_one] using (H.show_grade s hx hy Op.good_one).1
lemma view_sup (s) (hx:Good X) (hy:Good Y) :
    view s (X⊔Y)=view s X⊔view s Y:=by
  simpa [S.tape.act_one] using (H.show_grade s hx hy Op.good_one).2
lemma len_view (s) (hx:Good X):len (view s X)=s.val.width*len X:=by
  rw [(H.split s hx).len]
  simp only [H.len_branch s _ hx,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,D.card_br]
  field_simp [D.g_pos.ne']
lemma view_bot (s):view s ⊥ = ⊥ := by
  symm
  apply eq_of_len_eq bot_le
  rw [H.len_view s H.bot,len_bot,len_bot,mul_zero]
lemma view_top (s):view s ⊤ = ⊤ := by
  apply eq_of_len_eq le_top
  rw [H.len_view s H.top,show len (⊤ : S.tape.Cut)=1 from S.tape.total_cut,mul_one]
  exact (S.slot_vol s).symm
lemma gap_view (s) (hx:Good X) (hy:Good Y) :
    gap (view s X) (view s Y)=s.val.width*gap X Y:=by
  rw [gap,gap,← H.view_inf s hx hy,H.len_view s hx,H.len_view s (H.inf hx hy),mul_sub]
lemma view_le_view (s) (hx:Good X) (hy:Good Y) :
    view s X≤view s Y↔X≤Y:=by
  rw [← gap_eq_zero,H.gap_view s hx hy,mul_eq_zero,or_iff_right s.val.width_pos.ne',
    gap_eq_zero]
lemma dist_view (s) (hx:Good X) (hy:Good Y) :
    dist (view s X) (view s Y)=s.val.width*dist X Y:=by
  rw [dist_eq_d1,dist_eq_d1,d1_eq,d1_eq,mul_add,H.gap_view s hx hy,H.gap_view s hy hx]
lemma lipschitzOn (s) :
    LipschitzOnWith ⟨s.val.width,s.val.width_pos.le⟩ (view s) {X | Good X} :=
  LipschitzOnWith.of_dist_le_mul fun _ hx _ hy=>(H.dist_view s hx hy).le
lemma continuousOn (s):ContinuousOn (view s) {X | Good X} :=
  (H.lipschitzOn s).continuousOn
private lemma view_map_good (s) (hx:Good X) (h:T.Good D.n) :
    view s ((S.tape.act T).map X)=((S.slot s).vert T).map (view s X):=by
  simpa [H.view_bot] using (H.show_grade s hx H.bot h).2
private lemma view_comap_good (s) (hy:Good Y) (h:T.Good D.n) :
    view s ((S.tape.act T).comap Y)=((S.slot s).vert T).comap (view s Y):=by
  simpa [H.view_top] using (H.show_grade s H.top hy h).1
lemma scalar {a:NSA.Hy D.K} (ha:a≠0) (hr:(Op.scalar a:D.R).Rat D.n)
    (hx:Good X) :
    (S.tape.act (Op.scalar a)).map X=X∧(S.tape.act (Op.scalar a)).comap X=X:=by
  have h:(S.tape.act (Op.scalar a)).map X≤X :=
    S.tape.stable_scalar hr (Op.scalar_scalar _) (H.adm hx)
  have hi:(S.tape.act (Op.scalar a⁻¹)).map X≤X :=
    S.tape.stable_scalar hr.inv (Op.scalar_scalar _) (H.adm hx)
  constructor
  · refine h.antisymm ?_
    have e:=(S.tape.act (Op.scalar a)).map_mono hi
    rwa [← Obj.Hom.mul_map, ← S.tape.act_mul hr hr.inv, ← Op.scalar_mul,
      mul_inv_cancel₀ ha,Op.scalar_one,S.tape.act_one,Obj.Hom.one_map] at e
  · refine le_antisymm ?_ (Obj.Hom.gc _ _ _ |>.mp h)
    have e:=(S.tape.act (Op.scalar a)).comap_mono (Obj.Hom.gc _ _ _ |>.mp hi)
    rwa [← Obj.Hom.mul_comap, ← S.tape.act_mul hr.inv hr, ← Op.scalar_mul,
      inv_mul_cancel₀ ha,Op.scalar_one,S.tape.act_one,Obj.Hom.one_comap] at e
lemma map (hx:Good X) (h:T.Rat D.n):Good ((S.tape.act T).map X):=by
  obtain ⟨a,ha,hg,hga⟩:=h
  have h:T.Rat D.n:=⟨_,ha,hg,hga⟩
  have e:=(H.grade hx H.bot hga).2
  rwa [sup_bot_eq,(Op.scalar_commute a T).eq,S.tape.act_mul h hg.rat,
    Obj.Hom.mul_map,(H.scalar ha hg.rat hx).1] at e
lemma comap (hy:Good Y) (h:T.Rat D.n):Good ((S.tape.act T).comap Y):=by
  obtain ⟨a,ha,hg,hga⟩:=h
  have h:T.Rat D.n:=⟨_,ha,hg,hga⟩
  have e:=(H.grade H.top hy hga).1
  rwa [top_inf_eq,S.tape.act_mul hg.rat h,Obj.Hom.mul_comap,(H.scalar ha hg.rat hy).2] at e
lemma view_map (s) (hx:Good X) (h:T.Rat D.n) :
    view s ((S.tape.act T).map X)=((S.slot s).vert T).map (view s X):=by
  obtain ⟨a,ha,hg,hga⟩:=h
  have h:T.Rat D.n:=⟨_,ha,hg,hga⟩
  have e:=H.view_map_good s hx hga
  rwa [(Op.scalar_commute a T).eq,S.tape.act_mul h hg.rat,(S.slot s).vert_mul h hg.rat,
    Obj.Hom.mul_map,Obj.Hom.mul_map, ← H.view_map_good s hx hg,(H.scalar ha hg.rat hx).1] at e
lemma view_comap (s) (hy:Good Y) (h:T.Rat D.n) :
    view s ((S.tape.act T).comap Y)=((S.slot s).vert T).comap (view s Y):=by
  obtain ⟨a,ha,hg,hga⟩:=h
  have h:T.Rat D.n:=⟨_,ha,hg,hga⟩
  have e:=H.view_comap_good s hy hga
  rwa [S.tape.act_mul hg.rat h,(S.slot s).vert_mul hg.rat h,
    Obj.Hom.mul_comap,Obj.Hom.mul_comap, ← H.view_comap_good s hy hg,
    (H.scalar ha hg.rat hy).2] at e
lemma stable_view_iff (s) (hx:Good X) (h:T.Rat D.n) :
    ((S.slot s).vert T).Stable (view s X)↔S.tape.Stable T X:=by
  rw [Obj.Hom.Stable, ← H.view_map s hx h,H.view_le_view s (H.map hx h) hx];rfl
lemma stable_view_bop (s) (hx:Good X) {T:D.Bop} (h:T.Rat)
    (k:∀ σ,S.tape.Stable (T σ) X) :
    ((S.slot s).act T).Stable (view s X):=by
  apply (S.slot s).branch_le_imp_le
  intro σ
  rw [(S.slot s).branch_act σ h]
  exact (((S.slot s).vert (T σ)).map_mono (H.split s hx σ)).trans
    ((H.stable_view_iff s hx (h σ)).mpr (k σ))
end Core
end Square
namespace FinSum
variable (S:FinSum D)
@[simp] theorem good_bot:S.Good ⊥ := S.tie.bot
@[simp] theorem good_top:S.Good ⊤ := S.tie.top
lemma closed_good:IsClosed {X | S.Good X}:=S.tie.closed
@[simp] theorem view_bot (s):S.view s ⊥ = ⊥ := S.tie.view_bot s
@[simp] theorem view_top (s):S.view s ⊤ = ⊤ := S.tie.view_top s
variable {S} {X Y:S.tape.Cut} {T:D.R}
namespace Good
lemma inf (h:S.Good X) (k:S.Good Y):S.Good (X⊓Y):=S.tie.inf h k
lemma sup (h:S.Good X) (k:S.Good Y):S.Good (X⊔Y):=S.tie.sup h k
lemma map (h:S.Good X) (k:T.Rat D.n):S.Good ((S.tape.act T).map X) :=
  S.tie.map h k
lemma comap (h:S.Good X) (k:T.Rat D.n):S.Good ((S.tape.act T).comap X) :=
  S.tie.comap h k
lemma adm (h:S.Good X):S.tape.Adm X:=S.tie.adm h
lemma dense (h:S.Good X):X∈closure {Y | S.Fine Y} :=
  by
    refine closure_mono ?_ (S.tie.dense h)
    exact fun _ h=>⟨h.1,h.2⟩
end Good
lemma Fine.adm (h:S.Fine X):S.tape.Adm X:=h.good.adm
end FinSum
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS.FinSum
open OAI.NumberTheory.RankCircuits
variable {D:Script} [TapeTheory] (S:FinSum D) (s:S.menu)
inductive Mask:(S.slot s).obj.Cut→Prop
  | bot:Mask ⊥
  | top:Mask ⊤
  | view {X} (h:S.Fine X):Mask (S.view s X)
  | ker (t:S.menu) (h:t.val.Thin s.val):Mask (S.res s t).ker
  | inf {X Y} (hx:Mask X) (hy:Mask Y):Mask (X⊓Y)
  | sup {X Y} (hx:Mask X) (hy:Mask Y):Mask (X⊔Y)
  | map {X} {T:D.Bop} (h:Mask X) (r:T.Rat):Mask (((S.slot s).act T).map X)
  | comap {X} {T:D.Bop} (h:Mask X) (r:T.Rat):Mask (((S.slot s).act T).comap X)
end OAI.NumberTheory.RFS.FinSum
end
noncomputable section
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter Topology
open OAI.NumberTheory.RankCircuits.Square (Stamp)
variable {D:Script} [TapeTheory]
namespace FinSum
structure Bin (S:FinSum D) where
  H:S.tape.Hist
  lo:S.tape.Cut
  hi:S.tape.Cut
  a:ℝ
  δ:ℝ
  valid:S.Valid H
  fine_lo:S.Fine lo
  fine_hi:S.Fine hi
  le:lo≤hi
  a_nonneg:0≤a
  δ_nonneg:0≤δ
  opt_lo:S.tape.Opt H a lo
  opt_hi:S.tape.Opt H (a+δ) hi
  sp:H.On S.tape.Sp
  sp_lo:S.tape.Sp lo
  sp_hi:S.tape.Sp hi
namespace Bin
variable {S:FinSum D} (b:S.Bin)
structure Respects (e:Gate →* Gate):Prop where
  inj:Function.Injective e
  stable (g):b.H.On (S.tape.Stable (Op.gate (e g)))
  stable_lo (g):S.tape.Stable (Op.gate (e g)) b.lo
  stable_hi (g):S.tape.Stable (Op.gate (e g)) b.hi
def wt (X:S.tape.Cut):=len X - len b.lo
def mass:=b.wt b.hi
def score (B:S.tape.Hist) (X) :=
  S.tape.deg (B ++ b.H) X - S.tape.deg (B ++ b.H) b.lo+b.a*b.wt X
def count (B:S.tape.Hist) (X) (w) :=
  len (S.tape.sec (B ++ b.H) X (b.a+w)) -
    len (S.tape.sec (B ++ b.H) b.lo (b.a+w))
def value (B:S.tape.Hist) (w):=b.count B b.hi w
structure Good (X:S.tape.Cut):Prop where
  lo:b.lo≤X
  hi:X≤b.hi
  cut:S.Good X
structure Fine (X:S.tape.Cut):Prop where
  lo:b.lo≤X
  hi:X≤b.hi
  cut:S.Fine X
structure Valid (B:S.tape.Hist):Prop where
  active:B.Active
  fine:B.On b.Fine
end Bin
end FinSum
end OAI.NumberTheory.RFS
end
section
section
section
namespace OAI.NumberTheory.RFS
class ShowTheory [TapeTheory]:Prop where
  dense {D:Script} {S:Square D} (h:S.Show) :
    S.Dense (S.Frugal S.tape) (fun s X=>S.scene (S.tape.sat X) s)
end OAI.NumberTheory.RFS
end
end
end
noncomputable section
namespace OAI.NumberTheory.RFS
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace FinSum
variable {D:Script} [TapeTheory]
variable (S:FinSum D)
structure Nice (X:S.tape.Cut):Prop extends S.Fine X where
  inv:S.tape.Sp X
def states:CompleteSublattice S.tape.Cut :=
  sInf {L | (∀ ⦃X⦄, S.Nice X→X∈L)∧(∀ g ⦃X⦄, X∈L→S.tape.motion g X∈L)}
lemma states_le {L:CompleteSublattice S.tape.Cut}
    (h:∀ ⦃X⦄, S.Nice X→X∈L) (k:∀ g ⦃X⦄, X∈L→S.tape.motion g X∈L) :
    S.states≤L :=
  sInf_le ⟨h,k⟩
lemma Nice.mem_states {S:FinSum D} {X} (h:S.Nice X):X∈S.states :=
  CompleteSublattice.Family.mem_sInf.mpr fun _ hL=>hL.1 h
lemma stable_states (g) {X} (h:X∈S.states):S.tape.motion g X∈S.states :=
  CompleteSublattice.Family.mem_sInf.mpr fun L hL =>
    hL.2 g (CompleteSublattice.Family.mem_sInf.mp h L hL)
def motion:GateAction S.states:=S.tape.motion.restrict S.states S.stable_states
lemma coe_motion (g) (X:S.states) : ↑(S.motion g X)=S.tape.motion g X:=rfl
def realize (s:S.menu) (X:S.states):(S.slot s).obj.Cut:=S.view s X
def Cheap (X:S.states):Prop:=S.tape.Cheap X
lemma total_states:total S.states=1:=S.tape.total_cut
variable [FlagTheory.{1}]
abbrev State:=F S.states
lemma rate_state:rate S.State=1:=(rate_F S.states).trans S.total_states
def rawFlag (x:S.State):F S.tape.Cut:=push (Subtype.val:S.states→_) x
lemma cut_rawFlag (x:S.State) (t) :
    cut (S.rawFlag x) t=(cut x t:S.states).val :=
  S.states.embed.toPush.cut_push ..
end FinSum
structure Model (D:Script) [TapeTheory] [FlagTheory.{1}] extends FinSum D where
  meter:Meter toFinSum.State
  action:meter.action=toFinSum.motion
  cheap_dial (a t):toFinSum.Cheap (cut (meter.dial a) t)
abbrev Requested (D:Script) [TapeTheory] [FlagTheory.{1}] (M:Menu) :=
  {S:Model D // M≤S.menu}
namespace Model
variable {D:Script} [TapeTheory] [FlagTheory.{1}] (S:Model D)
lemma coe_action (g) (X:S.states) :
    (S.meter.action g X:S.states).val=S.tape.motion g X:=by
  rw [S.action]
  rfl
def raw:Meter (F S.tape.Cut) :=
  S.meter.map S.tape.motion S.states.embed S.coe_action
lemma action_raw:S.raw.action=S.tape.motion:=rfl
lemma dial_raw (a):S.raw.dial a=S.rawFlag (S.meter.dial a):=rfl
lemma eval_raw (z):S.raw.eval z=S.rawFlag (S.meter.eval z) :=
  S.meter.eval_map ..
lemma read_raw {α:Type*} (r:TapeBits→α) :
    S.raw.read r=S.rawFlag (S.meter.read r) :=
  S.meter.read_map ..
lemma tensor_raw (h:S.meter.Tensor):S.raw.Tensor :=
  S.meter.tensor_map _ _ _ h
end Model
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS.Tape
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Stage.Obj
variable {D:Script} {S:Square D} (t:Tape S)
variable {X Y:t.Cut} {f g:D.R}
@[simp] theorem lat_nil (v):t.lat [] v=0:=rfl
@[simp] theorem loss_nil (v X):t.loss [] v X=0:=(t.red v X).idx_self _
@[simp] theorem deg_nil (X):t.deg [] X = -t.ht X:=by simp [deg]
variable {t}
lemma Small.adm (h:t.Small X):t.Adm X:=subset_closure h
lemma Cheap.small (h:t.Cheap X):t.Small X:=h.1
lemma Cheap.adm (h:t.Cheap X):t.Adm X:=h.small.adm
lemma Cheap.ht (h:t.Cheap X):t.ht X=0:=h.2
lemma Small.defect_le (h:t.Small X) (w):w*len X - len (t.sat X w)≤t.ht X:=by
  obtain ⟨r,hr⟩:=h
  apply le_ciSup (f:=fun v=>v*len X - len (t.sat X v)) _ w
  exact ⟨r,by rintro _ ⟨v,rfl⟩;linarith [hr v]⟩
lemma Small.ht_nonneg (h:t.Small X):0≤t.ht X:=by
  simpa [S.zero_len_V le_rfl] using h.defect_le 0
lemma Stable.hom (h:t.Stable f X):(t.act f).Stable X:=h
lemma Stable.inf (h:t.Stable f X) (k:t.Stable f Y):t.Stable f (X⊓Y):=h.hom.inf k
lemma Stable.sup (h:t.Stable f X) (k:t.Stable f Y):t.Stable f (X⊔Y):=h.hom.sup k
lemma Sp.inf (h:t.Sp X) (k:t.Sp Y):t.Sp (X⊓Y) :=
  fun _ hf hp=>(h hf hp).inf (k hf hp)
lemma Sp.sup (h:t.Sp X) (k:t.Sp Y):t.Sp (X⊔Y) :=
  fun _ hf hp=>(h hf hp).sup (k hf hp)
lemma Sp.iSup {ι:Sort*} {F:ι→t.Cut} (h:∀ i,t.Sp (F i)):t.Sp (⨆ i,F i) :=
  fun _ hf hp=>Hom.Stable.iSup fun i=>h i hf hp
lemma Sp.iInf {ι:Sort*} {F:ι→t.Cut} (h:∀ i,t.Sp (F i)):t.Sp (⨅ i,F i) :=
  fun _ hf hp=>Hom.Stable.iInf fun i=>h i hf hp
variable (t)
@[simp] theorem stable_top (f):t.Stable f ⊤ := Hom.Stable.top
@[simp] theorem stable_bot (f):t.Stable f ⊥ := Hom.Stable.bot
@[simp] theorem sp_top:t.Sp ⊤ := fun _ _ _=>Hom.Stable.top
@[simp] theorem sp_bot:t.Sp ⊥ := fun _ _ _=>Hom.Stable.bot
lemma isClosed_stable (f):IsClosed {X | t.Stable f X}:=Hom.isClosed_stable _
lemma isClosed_sp:IsClosed {X | t.Sp X}:=by
  simp only [Sp,Set.ofPred_forall]
  exact isClosed_iInter fun _=>isClosed_iInter fun _=>isClosed_iInter fun _ =>
    t.isClosed_stable _
section Ring
variable [t.Register]
@[simp] theorem stable_one (X):t.Stable 1 X:=by simp [Stable,t.act_one]
@[simp] theorem act_zero:t.act 0=0:=by
  simpa using (t.act_add Op.rat_zero Op.rat_zero).symm
lemma act_neg (hf:f.Rat D.n):t.act (-f) = -t.act f:=by
  rw [eq_neg_iff_add_eq_zero, ← t.act_add hf.neg hf,neg_add_cancel,t.act_zero]
lemma act_sub (hf:f.Rat D.n) (hg:g.Rat D.n):t.act (f-g)=t.act f - t.act g:=by
  rw [sub_eq_add_neg,t.act_add hf hg.neg,t.act_neg hg,sub_eq_add_neg]
lemma act_sum {ι:Type*} (s:Finset ι) {F:ι→D.R} (h:∀ i∈s,(F i).Rat D.n) :
    t.act (∑ i∈s,F i) = ∑ i∈s,t.act (F i):=by
  classical
  induction s using Finset.induction_on with
  | empty=>simp
  | insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at h
    rw [Finset.sum_insert hi,t.act_add h.1 (Op.rat_sum h.2),ih h.2,Finset.sum_insert hi]
lemma act_commute (hf:f.Rat D.n) (hg:g.Rat D.n) (hc:Commute f g) :
    Commute (t.act f) (t.act g):=by rw [Commute,SemiconjBy,← t.act_mul hf hg,hc.eq,t.act_mul hg hf]
lemma act_scalar_bijective (hf:f.Rat D.n) (hsc:f.Scalar) (hne:f≠0) :
    Function.Bijective (t.act f):=by
  obtain ⟨g,hg,-,l,r⟩:=D.inverse_scalar hf hsc hne
  refine Hom.bijective_of_comp (g:=t.act g) ?_ ?_
  · change _*_=(1:(OAI.NumberTheory.RFS.Stage.Obj.Hom t.Reg t.Reg))
    rw [← t.act_mul hg hf,l,t.act_one]
  · change _*_=(1:(OAI.NumberTheory.RFS.Stage.Obj.Hom t.Reg t.Reg))
    rw [← t.act_mul hf hg,r,t.act_one]
lemma len_top:len (⊤ : t.Cut)=1:=t.total_cut
lemma len_le_one (X:t.Cut):len X≤1:=(len_mono le_top).trans_eq t.len_top
variable {t}
lemma Sp.motion (h:t.Sp X) (g:Gate):t.Sp (t.motion g X) :=
  fun _ hf hp=>(h hf hp).hom.map (t.act_commute hf.rat (Op.rat_gate _) (hp.commute g)).eq
end Ring
lemma isClosed_adm:IsClosed {X | t.Adm X}:=isClosed_closure
variable [t.Valid]
@[simp] theorem small_top:t.Small ⊤ := t.cheap_top.small
@[simp] theorem small_bot:t.Small ⊥ := t.cheap_bot.small
@[simp] theorem adm_top:t.Adm ⊤ := t.small_top.adm
@[simp] theorem adm_bot:t.Adm ⊥ := t.small_bot.adm
@[simp] theorem ht_top:t.ht ⊤ = 0:=t.cheap_top.ht
@[simp] theorem ht_bot:t.ht ⊥ = 0:=t.cheap_bot.ht
variable {t}
lemma Small.inf (h:t.Small X) (k:t.Small Y):t.Small (X⊓Y) :=
  (t.delay_good []).inf h k
lemma Small.sup (h:t.Small X) (k:t.Small Y):t.Small (X⊔Y) :=
  (t.delay_good []).sup h k
lemma Small.map (h:t.Small X) (hf:f.Good D.n):t.Small ((t.act f).map X) :=
  t.small_map hf h
lemma Small.comap (h:t.Small X) (hf:f.Good D.n):t.Small ((t.act f).comap X) :=
  t.small_comap hf h
lemma Small.motion (h:t.Small X) (g:Gate):t.Small (t.motion g X) :=
  h.map (Op.good_gate g)
variable (t)
lemma basis_small:IsBasisLattice {X | t.Small X} where
  supClosed _ h _ k:=Small.sup h k
  infClosed _ h _ k:=Small.inf h k
  bot_mem:=t.small_bot
  top_mem:=t.small_top
lemma basis_adm:IsBasisLattice {X | t.Adm X}:=t.basis_small.ofClosure
variable {t}
lemma Adm.inf (h:t.Adm X) (k:t.Adm Y):t.Adm (X⊓Y) :=
  t.basis_adm.inf_mem h k
lemma Adm.sup (h:t.Adm X) (k:t.Adm Y):t.Adm (X⊔Y) :=
  t.basis_adm.sup_mem h k
lemma Adm.iSup {ι:Sort*} {F:ι→t.Cut} (h:∀ i,t.Adm (F i)):t.Adm (⨆ i,F i) :=
  t.basis_small.complete.iSup_mem h
lemma Adm.iInf {ι:Sort*} {F:ι→t.Cut} (h:∀ i,t.Adm (F i)):t.Adm (⨅ i,F i) :=
  t.basis_small.complete.iInf_mem h
lemma Adm.map (h:t.Adm X) (hf:f.Good D.n):t.Adm ((t.act f).map X) :=
  Set.MapsTo.closure
    (show Set.MapsTo (t.act f).map {X | t.Small X} {X | t.Small X} from fun _ hx=>t.small_map hf hx)
    (t.act f).continuous_map h
lemma Adm.comap (h:t.Adm X) (hf:f.Good D.n):t.Adm ((t.act f).comap X) :=
  Set.MapsTo.closure
    (show Set.MapsTo (t.act f).comap {X | t.Small X} {X | t.Small X} from fun _ hx=>t.small_comap hf hx)
    (t.act f).continuous_comap h
lemma Adm.motion (h:t.Adm X) (g:Gate):t.Adm (t.motion g X) :=
  h.map (Op.good_gate g)
variable (t)
lemma ht_grade (hf:f.Good D.n) (h:t.Small X) (k:t.Small Y) :
    let K:=X⊓(t.act f).comap Y
    let I:=(t.act f).map X⊔Y
    t.ht K+t.ht I≤t.ht X+t.ht Y+f.cost D.n*(len I - len Y):=by
  have H:=t.deg_grade (B:=[]) hf (by simp) h k
  simp only [deg_nil] at H
  dsimp only
  linarith
lemma ht_submodular (h:t.Small X) (k:t.Small Y) :
    t.ht (X⊓Y)+t.ht (X⊔Y)≤t.ht X+t.ht Y:=by
  simpa [t.act_one] using t.ht_grade Op.good_one h k
lemma ht_map_le (hf:f.Good D.n) (h:t.Small X) :
    t.ht ((t.act f).map X)≤t.ht X+f.cost D.n*len ((t.act f).map X):=by
  have H:=t.ht_grade hf h t.small_bot
  simp only [ht_bot,sup_bot_eq,Cut.len_bot] at H
  linarith [(h.inf (t.small_bot.comap hf)).ht_nonneg]
lemma ht_comap_le (hf:f.Good D.n) (k:t.Small Y) :
    t.ht ((t.act f).comap Y)≤t.ht Y+f.cost D.n*(1 - len ((t.act f).comap Y)):=by
  have e:=(t.act f).gap_map ⊤ Y
  rw [gap_eq_sup,gap_eq,t.len_top,top_inf_eq] at e
  have H:=t.ht_grade hf t.small_top k
  simp only [ht_top,top_inf_eq,e] at H
  linarith [((t.small_top.map hf).sup k).ht_nonneg]
variable {t}
lemma Cheap.inf (h:t.Cheap X) (k:t.Cheap Y):t.Cheap (X⊓Y):=by
  have s:=h.small.inf k.small
  exact ⟨s,le_antisymm (by
    linarith [t.ht_submodular h.small k.small,h.ht,k.ht,(h.small.sup k.small).ht_nonneg]) s.ht_nonneg⟩
lemma Cheap.sup (h:t.Cheap X) (k:t.Cheap Y):t.Cheap (X⊔Y):=by
  have s:=h.small.sup k.small
  exact ⟨s,le_antisymm (by
    linarith [t.ht_submodular h.small k.small,h.ht,k.ht,(h.inf k).ht]) s.ht_nonneg⟩
lemma Cheap.map (h:t.Cheap X) (hf:f.Good D.n) (hc:f.cost D.n≤0) :
    t.Cheap ((t.act f).map X):=by
  have s:=h.small.map hf
  refine ⟨s,le_antisymm ((t.ht_map_le hf h.small).trans ?_) s.ht_nonneg⟩
  rw [h.ht,zero_add]
  exact mul_nonpos_of_nonpos_of_nonneg hc (Cut.len_nonneg _)
lemma Cheap.comap (h:t.Cheap X) (hf:f.Good D.n) (hc:f.cost D.n≤0) :
    t.Cheap ((t.act f).comap X):=by
  have s:=h.small.comap hf
  refine ⟨s,le_antisymm ((t.ht_comap_le hf h.small).trans ?_) s.ht_nonneg⟩
  rw [h.ht,zero_add]
  exact mul_nonpos_of_nonpos_of_nonneg hc (sub_nonneg.mpr (t.len_le_one _))
lemma Cheap.motion (h:t.Cheap X) (g:Gate):t.Cheap (t.motion g X) :=
  h.map (Op.good_gate g) (by simp)
variable (t)
lemma basis_cheap:IsBasisLattice {X | t.Cheap X} where
  supClosed _ h _ k:=Cheap.sup h k
  infClosed _ h _ k:=Cheap.inf h k
  bot_mem:=t.cheap_bot
  top_mem:=t.cheap_top
lemma isClosed_ht_le (r:ℝ):IsClosed {X | t.Small X∧t.ht X≤r}:=by
  have H:IsClosed {X | t.Small X ∧ -r≤t.deg [] X} :=
    (t.delay_good []).closed.preimage (f:=fun X=>(X,-r)) (by fun_prop)
  simpa only [deg_nil,neg_le_neg_iff] using H
lemma isClosed_cheap:IsClosed {X | t.Cheap X} :=
  (show {X | t.Cheap X} = {X | t.Small X∧t.ht X≤0} from Set.ext fun _ =>
    ⟨fun h=>⟨h.1,h.2.le⟩,fun h=>⟨h.1,h.2.antisymm h.1.ht_nonneg⟩⟩) ▸ t.isClosed_ht_le 0
private def cheapSub:CompleteSublattice t.Cut :=
  .rankOfClosed {X | t.Cheap X} t.cheap_bot t.cheap_top t.basis_cheap.sup_mem t.basis_cheap.inf_mem t.isClosed_cheap
variable {t}
lemma Cheap.iSup {ι:Sort*} {F:ι→t.Cut} (h:∀ i,t.Cheap (F i)) :
    t.Cheap (⨆ i,F i):=t.cheapSub.iSup_mem h
lemma Cheap.iInf {ι:Sort*} {F:ι→t.Cut} (h:∀ i,t.Cheap (F i)) :
    t.Cheap (⨅ i,F i):=t.cheapSub.iInf_mem h
end OAI.NumberTheory.RFS.Tape
end
noncomputable section
namespace OAI.NumberTheory.RFS.Tape
open OAI.NumberTheory.RankCircuits NSA Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {D:Script} {S:Square D} (t:Tape S) [t.Register]
  {ι:Type} [Fintype ι] (b:(Arr D.S (fixed ι)))
abbrev blocks:=t.specAction.blocks b
lemma blocks_block (i:ι) :
    (t.blocks b).block i=(t.act (Op.block b i)).range:=rfl
lemma blocks_mask (s:Set ι) :
    (t.blocks b).mask s=(t.act (Op.blocks b s)).range :=
  t.specAction.blocks_mask ..
lemma blocks_split (U) :
    (t.blocks b).Split U ↔ ∀ i,t.Stable (Op.block b i) U :=
  t.specAction.blocks_split ..
variable [FlagTheory.{1}]
abbrev offset:=(t.blocks b).flag
lemma cut_offset (s:ι→ℝ) (r:ℝ) :
    cut (t.offset b s) r=(t.act (Op.blocks b {i | r ≤ s i})).range :=
  t.specAction.cut_blocks_flag ..
end OAI.NumberTheory.RFS.Tape
end
noncomputable section
namespace OAI.NumberTheory.RFS
open Conjectures.Bsd.SeedC03.HeckeWeil.AR OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.RankCircuits.Square (Stamp)
open Stage Obj
variable {D:Script} {W:WC D.wt} [W.Sound] {s:Stamp}
namespace Board.Eye
lemma left_inverse {P:Board D W s} (e:P.Eye)
    {ι:Type*} (I:Finset ι)
    {A:D.Bop} (a:e.Valid A)
    {R:ι→D.Bop} (r:∀ i,e.Valid (R i))
    {L K:(P.loc e.v).Lat} (hR:∀ i∈I,(P.hot e.v (R i)).Sends L K)
    (hK:∀ {T:D.Bop},e.Valid T→T.BlockConst e.v.2→(P.hot e.v T).Sends K K)
    {C:ι→D.Bop} (c:∀ i,(C i).Local e.v.2∧(C i).BlockConst e.v.2)
    (s:∀ i,(C i).Safe e.safe)
    (h:(∑ i∈I,C i*R i)*A=1) :
    ∃ f:(OAI.NumberTheory.RFS.Stage.Obj.Hom e.bar e.bar),f*e.see A=1∧f.map (e.film L)≤e.film K:=by
  choose B b d k using fun i=>(c i).1.approx (s i) e.precision_nn
  let T := ∑ i∈I,B i*R i
  have bi (i):=(b i).mul (r i)
  have t:e.Valid T := .sum _ fun i _=>bi i
  refine ⟨e.see T, ?_, ?_⟩
  · rw [← e.see_mul t a, ← e.see_one]
    symm
    apply e.see_congr .one (t.mul a)
    rw [← h, ← sub_mul]
    apply Script.Bop.DivAt.mul_right _ a.integral
    unfold T
    rw [← Finset.sum_sub_distrib]
    refine .sum _ fun i _ => ?_
    rw [← sub_mul]
    exact (d i).mul_right (r i).integral
  · unfold T
    rw [e.see_sum _ (fun i _=>bi i)]
    refine Hom.sum_map_le fun i hi => ?_
    rw [e.see_mul (b i) (r i),Hom.mul_map]
    exact ((e.see _).map_mono (e.map_film_le (r i) (hR i hi))).trans
      (e.map_film_le (b i) (hK (b i) (k i (c i).2)))
end Board.Eye
namespace Plate
variable (P:Plate D W s) (v:FinPlace D.K)
abbrev gainAt (L:(P.loc v).Lat) (X:P.obj.Cut):=(P.red v X).idx (P.enf v) L
lemma gainAt_can_le (full:P.Full) (hr:0 ≤ s.ram D v.1) (X) :
    P.gainAt v (P.base v) X ≤ s.ram D v.1*len X :=
  (P.night v full hr).gain_le (P.ram v) (P.le_enf v) X
lemma gainAt_inertia (full:P.Full) (hr:0 ≤ s.ram D v.1)
    {L:(P.loc v).Lat} (hl:(P.enf v).down (s.ram D v.1)≤L)
    (hm:L≤P.base v)
    {g:Gauge D} (ok:g.OK)
    (I:Finset ℕ)
    (hL:∀ r∈I,(P.hot v (g.extra r)).Sends L (P.base v))
    {X:D.Bop} (x:X.Rat) (y:X.IntegralAt v.2)
    {U Z:P.obj.Cut} (hXZ:(P.act X).map Z≤U)
    (V:P.obj.Cut)
    {C:ℕ→D.Bop} (c:∀ r,(C r).Local v.2∧(C r).BlockConst v.2)
    (h:(∑ r∈I,C r*g.G r)*X=g.G 0) :
    P.gainAt v (P.base v) V - P.gainAt v L ((P.act (g.G 0)).map U) ≤
      s.ram D v.1*gap V ((P.act (g.G 0)).map Z):=by
  let e:=P.night v full hr
  have x':e.Valid X:=⟨x,y,Script.Bop.safe_top _⟩
  have g':e.Valid (g.G 0):=(ok.Ggood 0).valid (Script.Bop.safe_top _) _
  have b':e.Valid g.B:=ok.Bgood.valid (Script.Bop.safe_top _) _
  let A:=g.G 0*X*g.B
  have a:e.Valid A:=(g'.mul x').mul b'
  have r i:e.Valid (g.extra i):=(ok.extraGood i).valid (Script.Bop.safe_top _) _
  have hid:(∑ i∈I,C i*g.extra i)*A=1:=by
    simp only [Gauge.extra,A, ← mul_assoc, ← Finset.sum_mul]
    rw [mul_assoc _ g.B,ok.BG,mul_one,h,ok.GB]
  obtain ⟨f,hf,k⟩:=e.left_inverse I a r hL
    (fun a=>full.base_maps a.rat v a.integral) c (fun _=>Script.Bop.safe_top _) hid
  refine e.gain_transfer a hl hm (P.le_enf v) hf k ?_ V
  rw [← Hom.mul_map, ← P.act_mul a.rat g'.rat]
  unfold A
  rw [mul_assoc,ok.BG,mul_one,P.act_mul g'.rat x,Hom.mul_map]
  exact (P.act _).map_mono hXZ
end Plate
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
open Filter OAI.NumberTheory.RankCircuits Conjectures.Bsd.SeedC03.HeckeWeil.AR WC
open OAI.NumberTheory.RankCircuits.Square (Stamp)
open NSA
variable {D:Script}
def Fee.Probe.flat (s:Stamp):Fee.Probe D where
  N:=1
  block:=iconst _ (std (0:Fin 1))
  thinner:=fun _=>some s
  A:=1
  B:=1
  extra := ∅
  okA:=fun _=>⟨Op.good_one,Op.pure_one⟩
  okB:=fun _=>⟨Op.good_one,Op.pure_one⟩
  okExtra:=by simp
  inv₁:=mul_one _
  inv₂:=mul_one _
def Fee.p (f:Fee D):=f.probe.getD (.flat f.slot)
namespace Cabinet
variable (C:Cabinet D)
@[simp] theorem probe_flat (s:C.menu) :
    C.probe s (.flat s.val) = ⊥ := by simp [probe,web,Fee.Probe.flat,C.suffix_self]
@[simp] theorem extra_flat (s:C.menu) :
    C.extra s (.flat s.val)=C.ordinary s:=by rw [extra,probe_flat,Bundle.price_bot,sub_zero]
lemma fee_eq_extra {f:Fee D} (h:f.Valid C.menu) :
    C.fee f=C.extra ⟨_,h.mem⟩ f.p:=by
  rw [fee,dite_eq_left h,Fee.p]
  cases f.probe
  · exact (C.extra_flat ⟨_,h.mem⟩).symm
  · rfl
end Cabinet
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS.Cabinet
open Filter OAI.NumberTheory.RankCircuits NSA Conjectures.Bsd.SeedC03.HeckeWeil.AR OAI.NumberTheory.RFS.Stage OAI.NumberTheory.RFS.Stage.Obj
open OAI.NumberTheory.RankCircuits.Square (Stamp)
open WC.Bundle
variable {D:Script} (C:Cabinet D) (s:C.menu)
variable {ι:Type} (b:(Arr D.S (fixed ι))) (t:ι→Option Stamp)
lemma integral_block (w) (i) :
    ((C.slot s).can w).Integral ((C.slot s).can w) ((C.slot s).block b i) :=
  (C.full s).integral (Op.good_block ..) w w (by simp)
lemma good_block_suffix (i v) :
    (C.slot s).Good (((C.slot s).block b i).map (C.suffix s v)) :=
  (C.integral_block s b 0 i).rational.map (C.good_suffix s v)
lemma good_web [Finite ι]:(C.slot s).Good (C.web s b t):=by
  let:=Fintype.ofFinite ι
  rw [web, ←Finset.sup_univ_eq_iSup]
  exact Finset.sup_induction (C.slot s).good_bot (fun _ hx _=>Plate.Good.sup hx)
    (fun i _=>C.good_block_suffix s b i (t i))
lemma price_web [Fintype ι] (w) :
    ((C.slot s).can w).price (C.web s b t) =
      ∑ i,((C.slot s).can w).price (((C.slot s).block b i).map (C.suffix s (t i))) :=
  ((C.slot s).block_ortho b).price_iSup (C.integral_block s b w)
    (fun _=>Hom.map_le_range _ _) (fun i=>(C.good_block_suffix s b i _).can w)
lemma integral_perm (w) (π:HPerm D.S) :
    ((C.slot s).can w).Integral ((C.slot s).can w) ((C.slot s).vert (Op.perm π)) :=
  (C.full s).integral (Op.good_perm ..) w w (by simp)
def Even:Prop :=
  ∀ i j, ∃ π:HPerm D.S,
    (Op.perm π:D.R)*Op.block b i=Op.block b j*Op.perm π
lemma price_block_eq {X} {i j} {π}
    (e:(Op.perm π:D.R)*Op.block b i=Op.block b j*Op.perm π)
    (stab:((C.slot s).vert (Op.perm π)).Stable X) (w) :
    ((C.slot s).can w).price (((C.slot s).block b i).map X) =
    ((C.slot s).can w).price (((C.slot s).block b j).map X):=by
  have left (ρ:HPerm D.S):Function.LeftInverse
      ((C.slot s).vert (Op.perm ρ⁻¹)) ((C.slot s).vert (Op.perm ρ)):=by
    intro x
    rw [←Hom.mul_apply, ← BAction.vert_mul _ (Op.rat_perm ..) (Op.rat_perm ..),
      Op.perm_inv_mul,BAction.vert_one,Hom.one_apply]
  have ri:=left π⁻¹
  rw [inv_inv] at ri
  have a:=(C.integral_perm s w π).map_iso (C.integral_perm s w π⁻¹) (left π) ri
    (((C.slot s).block b i).map X)
  erw [BAction.block, ← Hom.mul_map, ← BAction.vert_mul _ (Op.rat_perm ..) (Op.rat_block ..),
    e,BAction.vert_mul _ (Op.rat_block ..) (Op.rat_perm ..),Hom.mul_map,
    stab.map_eq (left π).injective] at a
  unfold price
  exact congrArg _ a.symm
lemma price_block_suffix_eq (h:Even b) (i j v) (w) :
    ((C.slot s).can w).price (((C.slot s).block b i).map (C.suffix s v)) =
    ((C.slot s).can w).price (((C.slot s).block b j).map (C.suffix s v)):=by
  obtain ⟨π,e⟩:=h i j
  have stab:((C.slot s).vert (Op.perm π)).Stable (C.suffix s v) :=
    C.act_suffix s v (D.rat_lift (Op.rat_perm ..))
  exact C.price_block_eq s b e stab w
lemma price_suffix_eq (h:Even b) [Fintype ι] (i v) (w) :
    ((C.slot s).can w).price (C.suffix s v) =
    Fintype.card ι*((C.slot s).can w).price (((C.slot s).block b i).map (C.suffix s v)):=by
  rw [((C.slot s).block_ortho b).price_eq_sum (C.integral_block s b w)
      ((C.slot s).sum_block b) ((C.good_suffix s v).can w) (fun j=>C.block_suffix s b j v)]
  simpa using (Finset.sum_congr (rfl:Finset.univ=_)
    (fun j _=>C.price_block_suffix_eq s b h j i v w))
lemma price_web_lb [Fintype ι] [Nonempty ι] (h:Even b) (w) {x:ℝ}
    (hx:∀ i,x≤((C.slot s).can w).price (C.suffix s (t i))) :
    x≤((C.slot s).can w).price (C.web s b t):=by
  rw [C.price_web]
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<Fintype.card ι by positivity)
  rw [Finset.mul_sum]
  simpa using Finset.sum_le_sum (s:=Finset.univ)
    (fun i _=>(hx i).trans_eq (C.price_suffix_eq s b h i _ w))
end OAI.NumberTheory.RFS.Cabinet
end
noncomputable section
namespace OAI.NumberTheory.RFS
open Filter OAI.NumberTheory.RankCircuits NSA Conjectures.Bsd.SeedC03.HeckeWeil.AR OAI.NumberTheory.RFS.Stage OAI.NumberTheory.RFS.Stage.Obj
open OAI.NumberTheory.RankCircuits.Square (Stamp)
namespace Fee
def shorten (δ:ℝ):Option Stamp→Option Stamp
  | none=>none
  | some s=>if h:δ<s.t then some {s with t:=s.t - δ,t_pos:=by linarith} else none
end Fee
namespace Square
open Fee
variable {D:Script} (S:Square D) (hm:S.menu = ⊤) (s:S.menu)
include hm in
lemma suffix_len (t:Stamp) (h:t.Thin s.val) :
    len (S.suffix s (some t))=s.val.width - t.width:=by
  let v:S.menu:=⟨t,hm.symm ▸ Menu.mem_top t⟩
  have hv:v.val.Thin s.val:=h
  rw [S.suffix_some s hv]
  have a:=(S.res s v).rank ⊤
  rw [Hom.map_top,Hom.range_eq_top.mpr (S.res_surjective hv),top_inf_eq] at a
  simpa [eq_sub_iff_add_eq,S.slot_vol,add_comm] using a
include hm
lemma suffix_shorten {δ:ℝ} (hd:0≤δ) {v} (hv:∀ t,v=some t→t.Thin s.val) :
    S.suffix s v≤S.suffix s (shorten δ v) ∧
      len (S.suffix s (shorten δ v)) - len (S.suffix s v)≤δ*s.val.ell:=by
  cases v with
  | none=>exact ⟨le_rfl,(sub_self _).le.trans (mul_nonneg hd s.val.ell_pos.le)⟩
  | some t =>
    have h:=hv t rfl
    rw [shorten,S.suffix_len hm s t h]
    split
    · let v:S.menu:=⟨t,hm.symm ▸ Menu.mem_top _⟩
      let u:S.menu:=⟨{t with t:=t.t - δ,t_pos:=by linarith},hm.symm ▸ Menu.mem_top _⟩
      have k:u.val.Thin v.val:=⟨rfl,sub_le_self _ hd⟩
      refine ⟨S.suffix_anti k h, ?_⟩
      rw [S.suffix_len hm s _ (k.trans h)]
      unfold OAI.NumberTheory.RankCircuits.Square.Stamp.width
      simp only [u,h.1]
      exact le_of_eq (by ring)
    · refine ⟨le_top, ?_⟩
      simp [S.slot_vol]
      rw [OAI.NumberTheory.RankCircuits.Square.Stamp.width,h.1]
      exact mul_le_mul_of_nonneg_right (by linarith) s.val.ell_pos.le
lemma web_shorten {ι:Type} [Fintype ι] (b:(Arr D.S (fixed ι)))
    {δ:ℝ} (hd:0≤δ) {t} (h:∀ i v,t i=some v→v.Thin s.val) :
    S.web s b t≤S.web s b (shorten δ ∘ t) ∧
      len (S.web s b (shorten δ ∘ t)) - len (S.web s b t)≤δ*s.val.ell:=by
  refine ⟨S.web_mono s b (fun i=>(S.suffix_shorten hm s hd (h i)).1),?_⟩
  rw [S.len_web,S.len_web, ← Finset.sum_sub_distrib]
  simp_rw [←sub_mul]
  apply le_trans (Finset.sum_le_sum (fun i _ =>
    mul_le_mul_of_nonneg_right (S.suffix_shorten hm s hd (h i)).2 (Op.rank_nonneg _)))
  rw [← Finset.mul_sum,Op.sum_rank_block,mul_one]
end Square
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits Stage Stage.Obj Tower WC WC.Bundle Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
open OAI.NumberTheory.RankCircuits.Square (Stamp)
variable {D:Script} {W:WC D.wt} [W.Sound] {s t:Stamp}
namespace Plate.Dress
variable {P:Plate D W s} {Q:Plate D W t} {f:(OAI.NumberTheory.RFS.Stage.Obj.Hom P.obj Q.obj)}
  (d:P.Dress Q f)
include d in
lemma col_act (σ) {T:D.Bop} (h:T.Rat) :
    (d.board.act T).comp (f.comp (P.pr {σ})) =
      (f.comp (P.pr {σ})).comp (P.act T):=by
  change (Q.act T).comp _=_
  rw [← Obj.Hom.assoc, ← d.cloth.act h,Obj.Hom.assoc,Obj.Hom.assoc]
  exact congrArg f.comp (P.pr_commute _ h).symm.eq
lemma spec_sep {T:D.Bop} (h:T.Good) (w w' u) :
    (d.board.sep w).Spec (d.board.sep w') (Q.act T) u (Q.hot u T) :=
  ⟨d.board.sync h.rat w w' u,(d.cloth.tgt.sep_spec h w w' u).sends⟩
lemma olden:d.board.Olden:=by
  refine ⟨d.cloth.tgt.rank_vert, ?_,d.cloth.tgt.enf_maps,d.cloth.tgt.base_maps⟩
  intro T h w w' hc
  have good:=D.good_lift h
  refine (fee_modify_iff (A:=d.board.can w) (B:=d.board.can w') Q.enf Q.enf
    Q.enf_fin Q.enf_fin (fun u =>
      .inr ⟨_,⟨d.board.sync good.rat w w' u,d.cloth.tgt.base_maps good.rat u
        (good.integralAt _) (D.blockConst_lift _ _)⟩,(d.spec_sep good w w' u).sends⟩)).mp ?_
  refine d.test (X:=d.board.sep w') (fun u=>⟨_,d.spec_sep good w w' u⟩) (fun σ => ?_)
  rw [d.col_act σ good.rat]
  exact (d.column w' σ).comp (d.cloth.src.integral_sep h w w' hc)
lemma integral_pr (σ w):(d.board.sep w).Integral (d.board.sep w) (Q.pr {σ}):=by
  refine d.test (fun u=>⟨_,d.spec_sep (D.good_proj _) w w u⟩) (fun τ => ?_)
  rw [← Obj.Hom.assoc, ← d.cloth.act (D.rat_proj _),Obj.Hom.assoc]
  change (P.sep w).Integral (d.board.sep w) (f.comp (P.pr {σ}*P.pr {τ}))
  by_cases e:σ=τ
  · rw [e,P.pr_sq]
    exact d.column w τ
  · rw [P.ortho.mul e]
    have:f.comp (0:(OAI.NumberTheory.RFS.Stage.Obj.Hom P.obj P.obj))=0:=Obj.Hom.ext (fun _=>map_zero f)
    rw [this]
    exact integral_zero ..
lemma integral_twist (q x w) :
    (d.board.can w).Integral (d.board.tilt (w+x) (D.fiber q) x)
      (Q.vert (D.pow q x)):=by
  refine (d.olden.integral_twisted_iff q x w (w+x)).mp ?_
  refine d.test (fun u=>⟨_,d.olden.twisted_spec q x w (w+x) u⟩) (fun σ => ?_)
  rw [BAction.vert,d.col_act σ (D.rat_lift (D.rat_pow q x))]
  have i:P.Inter d.board (f.comp (P.pr {σ})) :=
    fun r y=>(d.col_act σ (D.rat_lift (D.rat_pow r y))).symm
  exact (i.integral_twisted (d.column (w+x) σ) q x).comp
    ((d.cloth.src.integral_twisted_iff q x w (w+x)).mpr (P.integral_twist q x w))
lemma calibrated:d.board.Cal ⊤ :=
  ⟨d.board.stable_top,Q.calibrated.eq⟩
lemma mass_le (w w') :
    (d.board.can w).mass≤(d.board.can w').mass+(w-w')*Q.capacity:=by
  let q:Nat.Primes:=⟨2,Nat.prime_two⟩
  let x:=w'-w
  have h:=(d.integral_twist q x w).map_inj (Q.vert_pow_bijective q x).1 ⊤
  rw [Obj.Hom.map_top,Obj.Hom.range_eq_top.mpr (Q.vert_pow_bijective q x).2,
      show w+x=w' from add_sub_cancel _ _,
      d.board.deg_tilt_stable _ _ _ d.calibrated.stable,
      deg_top,deg_top, ← WithBot.coe_add] at h
  simp only [d.calibrated.eq, ← Finset.sum_mul,D.sum_fiber_wt,
    one_mul,x,neg_sub,WithBot.coe_le_coe] at h
  exact h
lemma integral_id {w w'} (h:w≤w') :
    (d.board.can w).Integral (d.board.can w') Q.obj.id:=by
  have k:=d.olden.integral Op.good_one w w' (by simpa using h)
  rw [d.board.vert_one] at k
  exact k
abbrev plate:Plate D W t where
  toBoard:=d.board
  calibrated:=d.calibrated
  fee_id w w':=by
    rcases le_total w w' with h | h
    · rw [max_eq_right (sub_nonpos.mpr h),zero_mul]
      exact d.integral_id h
    · rw [max_eq_left (sub_nonneg.mpr h)]
      refine (Bundle.Fee.inverse (d.integral_id h) (fun _=>rfl) (fun _=>rfl)).mono ?_
      rw [zero_add,sub_le_iff_le_add,add_comm _ (d.board.can w').mass]
      exact d.mass_le _ _
  fee_pow:=d.olden.power
  pow_other:=Q.pow_other
  le_enf:=Q.le_enf
  ram:=Q.ram
lemma full:d.plate.Full where
  rank_vert:=d.olden.rank_vert
  integral:=d.olden.integral
  integral_pr:=d.integral_pr
  enf_maps:=d.olden.enf_maps
  base_maps:=d.olden.base_maps
end OAI.NumberTheory.RFS.Plate.Dress
end
noncomputable section
namespace OAI.NumberTheory.RFS
open Stage.Obj OAI.NumberTheory.RankCircuits
variable {p:Nat.Primes}
namespace Script
variable (D:Script) (v:VPlace D.K p) (d:ℝ)
lemma exists_spotOp :
    ∃ f:D.R,f.Good D.n∧f.Scalar∧(1-f).DivAt D.n v.rep d ∧
      ∀ w:VPlace D.K p,w≠v→f.DivAt D.n w.rep d:=by
  have hd:d ≤ max d 0:=le_max_left ..
  obtain ⟨f,hs,hf,_,l,r⟩:=Op.crt_one (S:=D.S) (G:=Gate) v.rep D.n (le_max_right d 0)
  exact ⟨f,hf,hs,l.mono hd,fun w h=>(r w.rep (by simpa)).mono hd⟩
def spotOp:D.R:=(D.exists_spotOp v d).choose
lemma spotGood:(D.spotOp v d).Good D.n:=(D.exists_spotOp v d).choose_spec.1
lemma spotScalar:(D.spotOp v d).Scalar:=(D.exists_spotOp v d).choose_spec.2.1
lemma spotHere:(1 - D.spotOp v d).DivAt D.n v.rep d :=
  (D.exists_spotOp v d).choose_spec.2.2.1
lemma spotElse {w} (h:w≠v):(D.spotOp v d).DivAt D.n w.rep d :=
  (D.exists_spotOp v d).choose_spec.2.2.2 w h
end Script
namespace Square
variable {D:Script} (S:Square D) {f g:D.R} {d:ℝ}
lemma lowAct_divAt (hf:f.Good D.n) (h:∀ v:VPlace D.K p,f.DivAt D.n v.rep d) :
    S.lowAct p d f=0:=by
  rcases le_total d 0 with hd|hd
  · exact Hom.ext fun _=>(S.subsingleton_V hd).elim ..
  have hg:(D.pow p (-d)*f).Good D.n :=
    hf.div fun w=>(h (VPlace.mk w)).congr (VPlace.mk_rep _)
  have e:=S.lowAct_mul p d (D.good_pow p hd) hg
  have k:D.pow p d*(D.pow p (-d)*f)=f:=Op.qpow_left_neg' ..
  rwa [k,S.lowAct_pow_zero p hd,zero_mul] at e
lemma lowAct_congr (hf:f.Good D.n) (hg:g.Good D.n)
    (h:∀ v:VPlace D.K p,(f-g).DivAt D.n v.rep d) :
    S.lowAct p d f=S.lowAct p d g:=by
  rw [← sub_eq_zero,← S.lowAct_sub p d hf hg,S.lowAct_divAt (hf.sub hg) h]
lemma lowAct_sum (p d) {ι:Type*} {s:Finset ι} {F:ι→D.R}
    (h:∀ i∈s,(F i).Good D.n) :
    S.lowAct p d (∑ i∈s,F i) = ∑ i∈s,S.lowAct p d (F i):=by
  classical
  induction s using Finset.induction_on with
  | empty=>simp [S.lowAct_zero]
  | insert i s hi ih =>
    rw [Finset.forall_mem_insert] at h
    rw [Finset.sum_insert hi,S.lowAct_add p d h.1 (Op.good_sum h.2),ih h.2,Finset.sum_insert hi]
def spot (v:VPlace D.K p) (d:ℝ):=S.lowAct p d (D.spotOp v d)
variable (v:VPlace D.K p)
lemma spot_commute (d) (hf:f.Good D.n) :
    Commute (S.spot v d) (S.lowAct p d f) :=
  S.lowAct_commute p d (D.spotGood v d) hf ((D.spotScalar v d).commute f)
lemma spot_zero (hf:f.Good D.n) (hv:f.DivAt D.n v.rep d) :
    S.spot v d*S.lowAct p d f=0:=by
  rw [spot, ← S.lowAct_mul p d (D.spotGood v d) hf]
  refine S.lowAct_divAt ((D.spotGood v d).mul hf) (fun w => ?_)
  by_cases e:w=v
  · subst w;exact hv.mul_left ((D.spotGood v d).integralAt _)
  · exact (D.spotElse v d e).mul_right (hf.integralAt _)
lemma spot_congr (hf:f.Good D.n) (hg:g.Good D.n) (hv:(f-g).DivAt D.n v.rep d) :
    S.spot v d*S.lowAct p d f=S.spot v d*S.lowAct p d g:=by
  rw [← sub_eq_zero,← mul_sub,← S.lowAct_sub p d hf hg,S.spot_zero v (hf.sub hg) hv]
lemma spot_sq (d):S.spot v d*S.spot v d=S.spot v d:=by
  simpa [spot,S.lowAct_one] using
    (S.spot_congr v Op.good_one (D.spotGood v d) (D.spotHere v d)).symm
lemma ortho_spot (p d):Ortho (fun v:VPlace D.K p=>S.spot v d) where
  sq v:=S.spot_sq v d
  mul {v w} h:=S.spot_zero v (D.spotGood w d) (D.spotElse w d h)
lemma sum_spot (p d) : ∑ v:VPlace D.K p,S.spot v d=1:=by
  classical
  have h (v:VPlace D.K p) (_:v∈Finset.univ):=D.spotGood v d
  unfold spot
  rw [← S.lowAct_sum p d h, ← S.lowAct_one p d]
  refine (S.lowAct_congr Op.good_one (Op.good_sum h) fun v => ?_).symm
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v), ← sub_sub]
  exact (D.spotHere v d).sub (Op.divAt_sum fun w hw =>
    D.spotElse w d (Finset.mem_erase.mp hw).1.symm)
lemma lowAct_eq_spot (hf:f.Good D.n)
    (hv:(1-f).DivAt D.n v.rep d)
    (he:∀ w:VPlace D.K p,w≠v→f.DivAt D.n w.rep d) :
    S.lowAct p d f=S.spot v d:=by
  refine S.lowAct_congr hf (D.spotGood v d) (fun w => ?_)
  by_cases e:w=v
  · subst w;simpa using (D.spotHere v d).sub hv
  · exact (he w e).sub (D.spotElse v d e)
lemma spot_long {e} (h:d≤e) :
    S.lowAct p d (D.spotOp v e)=S.spot v d :=
  S.lowAct_eq_spot v (D.spotGood v e) ((D.spotHere v e).mono h)
    (fun _ k=>(D.spotElse v e k).mono h)
lemma low_spot {e} (h:d≤e) :
    (S.low p d e).comp (S.spot v e)=(S.spot v d).comp (S.low p d e):=by
  rw [spot,S.low_lowAct p h (D.spotGood v e),S.spot_long v h]
end Square
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
namespace FinSum
open OAI.NumberTheory.RankCircuits Chi Tower
variable {D:Script} [TapeTheory] (S:FinSum D) (s:S.menu)
section
variable (w:FinPlace D.K)
private lemma guard_full (σ) (m:Move D.K S.tape.Cut) (h:m.v≠D.here w σ) :
    ((S.slot s)).branch σ ⊤ ≤ S.guard S.view s m w:=by
  classical
  let a:={τ | D.here w τ≠m.v}
  let R:=(((S.slot s)).pr a).map ⊤
  have r:((S.slot s)).Split R:=((S.slot s)).split_top.map (D.rat_proj a)
  rw [Square.guard, ← Stage.Obj.Hom.map_top]
  refine le_sup_of_le_right ?_
  simpa only [R,((S.slot s)).branch_pr,ite_eq_left (show σ∈a from h.symm)] using r σ
private lemma guard_here (σ) (m:Move D.K S.tape.Cut) (h:m.v=D.here w σ) :
    ((S.slot s)).branch σ (S.guard S.view s m w)=((S.slot s)).branch σ (S.view s m.X):=by
  rw [Square.guard,((S.slot s)).branch_sup, ← Stage.Obj.Hom.map_top,((S.slot s)).branch_pr,ite_eq_right,sup_bot_eq]
  exact fun ht=>ht h.symm
private lemma skips (σ) {A:S.tape.Hist} (h:A.At (· ≠ D.here w σ)) (B:S.tape.Hist)
    {K} (m:Matches (((S.slot s)).flow w) (((S.slot s)).bp w σ) (S.bases B s w) K) :
    Matches (((S.slot s)).flow w) (((S.slot s)).bp w σ) (S.bases (A ++ B) s w) K:=by
  induction A with
  | nil=>exact m
  | cons x A ih =>
    rw [List.cons_append,bases,Square.basesWith,Square.adjust_cons]
    split
    · refine (ih h.tail).skip (fun y => ?_) x.nonneg
      exact ((S.slot s)).red_mono w (guard_full S s w σ x h.head)
        (((S.slot s)).bp_carries w σ ⊤ (by simp))
    · exact ih h.tail
end
lemma track {p} (hp:Unram D.K p) (w:FinEmb D.K p) (g:Levels)
    (f:VPlace D.K p→Fin g.n→S.tape.Cut)
    (split:∀ v i,((S.slot s)).Split (S.view s (f v i)))
    (X:Fin g.n→((S.slot s)).obj.Cut) (split':∀ i,((S.slot s)).Split (X i))
    (stable:∀ i,((S.slot s)).Stable (X i))
    (br:∀ i σ,((S.slot s)).branch σ (X i) =
      ((S.slot s)).branch σ (S.view s (f (VPlace.mk (D.emb w σ)) i))) :
    Track (((S.slot s)).flow ⟨p,w⟩) g (fun j=>S.bases (g.rush f j) s ⟨p,w⟩)
      (fun i=>((S.slot s)).red ⟨p,w⟩ (X i)):=by
  let u:FinPlace D.K:=⟨p,w⟩
  refine Chi.track (((S.slot s)).bp u) (((S.slot s)).sum_bp_apply u) (fun σ => ?_) (fun σ i m => ?_)
  · rw [g.rush_zero]
    have h:((S.slot s)).SplitLat u (((S.slot s)).base u):=by
      rw [← ((S.slot s)).enf_eq (u:=u) hp]
      exact (S.full s).splitLat_enf _
    exact ⟨((S.slot s)).hot_commute_power u (D.rat_proj _),h σ,h σ,fun _=>((S.slot s)).shift_pos u⟩
  · let v:=VPlace.mk (D.emb w σ)
    let z:=g.step f v i
    obtain ⟨a,b,e,ha,hb⟩:=g.burst_split f i v
    rw [g.rush_succ,e,List.append_assoc,List.cons_append]
    apply skips S s u σ ha
    rw [bases,Square.basesWith,Square.adjust_cons,ite_eq_left (show u.1=z.v.1 from rfl)]
    refine (skips S s u σ hb _ m).both (U:=((S.slot s)).red u (S.guard S.view s z u))
      ?_ ?_ (((S.slot s)).stable_red u (stable i)) _
    · have h:((S.slot s)).branch σ (S.guard S.view s z u)≤X i:=by
        rw [guard_here S s u σ z rfl]
        exact (br i σ).ge.trans (split' i σ)
      exact fun _ hx=>((S.slot s)).red_mono u h (((S.slot s)).bp_carries u σ _ hx)
    · have h:((S.slot s)).branch σ (X i)≤S.guard S.view s z u:=by
        rw [br,Square.guard]
        exact (split v i σ).trans le_sup_left
      exact fun _ hx=>((S.slot s)).red_mono u h (((S.slot s)).bp_carries u σ _ hx)
end FinSum
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS.FinSum
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable [TapeTheory] {D:Script} (S:FinSum D) (s:S.menu)
def goodCuts:CompleteSublattice S.tape.Cut :=
  .rankOfClosed {X | S.Good X} S.good_bot S.good_top
    (fun _ _ h k=>S.tie.sup h k) (fun _ _ h k=>S.tie.inf h k)
    S.closed_good
abbrev Stock:=WProd (fun _:D.Br=>S.goodCuts) (fun _=>⟨1,one_pos⟩)
def weave (X:S.Stock):(S.slot s).obj.Cut :=
  (S.slot s).patch fun σ=>S.view s (X σ)
lemma weave_embed:Embed (s.val.width/D.g) (S.weave s) where
  nonneg:=div_nonneg s.val.width_pos.le D.g_pos.le
  mono _ _ h:=iSup_mono fun σ=>(S.slot s).branch_mono _
    ((S.tie.view_le_view s (Subtype.property _) (Subtype.property _)).mpr (h σ))
  top:=((S.slot s).split_patch _).eq_of_branch_eq (S.slot s).split_top fun σ=>by
    rw [(S.slot s).branch_patch]
    congr 1
    exact S.view_top s
  len_eq X:=by
    rw [weave,((S.slot s).split_patch _).len,WProd.len_eq,Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [(S.slot s).branch_patch,S.tie.len_branch s σ (X σ).property,one_mul]
    rfl
  inf X Y:=by
    unfold weave
    let P:=S.slot s
    refine (P.split_patch _).eq_of_branch_eq ((P.split_patch _).inf (P.split_patch _))
      fun σ => ?_
    rw [P.branch_inf σ (P.split_patch _) (P.split_patch _),P.branch_patch,P.branch_patch,
      P.branch_patch, ← P.branch_inf _ (S.tie.split _ (X σ).property)
      (S.tie.split _ (Y σ).property), ← S.tie.view_inf s (X σ).property (Y σ).property]
    rfl
variable [FlagTheory.{1}]
structure Transport (x:D.Br→F S.tape.Cut) (X:F (S.slot s).obj.Cut):Prop where
  good (σ t):S.Good (cut (x σ) t)
  split (t):(S.slot s).Split (cut X t)
  branch (σ t):(S.slot s).branch σ (cut X t) =
    (S.slot s).branch σ (S.view s (cut (x σ) t))
abbrev Exposes (x:F S.tape.Cut):=S.Transport s (fun _=>x)
lemma transport_stock (x:F S.Stock) :
    S.Transport s (fun σ=>pushSub (WProd.get x σ)) (pushF (S.weave s) x) where
  good σ t:=by
    rw [cut_pushSub]
    exact Subtype.property _
  split t:=by
    rw [(S.weave_embed s).toPush.cut_push]
    exact (S.slot s).split_patch _
  branch σ t:=by
    rw [(S.weave_embed s).toPush.cut_push,cut_pushSub,WProd.cut_get]
    exact (S.slot s).branch_patch σ _
variable {S} {x y:D.Br→F S.tape.Cut}
lemma exists_stock (h:∀ σ t,S.Good (cut (x σ) t)) :
    ∃ z:F S.Stock,x=(fun σ=>pushSub (WProd.get z σ)):=by
  have e (σ):Lives S.goodCuts (x σ):=h σ
  exact ⟨WProd.join (fun σ=>(e σ).restrict),funext fun σ=>by
    rw [WProd.get_join,(e σ).pushSub_restrict]⟩
lemma exists_transport (h:∀ σ t,S.Good (cut (x σ) t)) :
    ∃ X,S.Transport s x X:=by
  obtain ⟨z,rfl⟩:=exists_stock h
  exact ⟨_,S.transport_stock s z⟩
variable {s} {X Y:F (S.slot s).obj.Cut}
namespace Transport
lemma unique (h:S.Transport s x X) (k:S.Transport s x Y):X=Y :=
  cut_ext fun t=>(h.split t).eq_of_branch_eq (k.split t) fun σ =>
    (h.branch σ t).trans (k.branch σ t).symm
lemma via (h:S.Transport s x X) :
    ∃ z:F S.Stock,x=(fun σ=>pushSub (WProd.get z σ))∧X=pushF (S.weave s) z:=by
  obtain ⟨z,rfl⟩:=exists_stock h.good
  exact ⟨z,rfl,h.unique (S.transport_stock s z)⟩
lemma cadd (h:S.Transport s x X) (k:S.Transport s y Y) :
    S.Transport s (fun σ=>cadd (x σ) (y σ)) (cadd X Y):=by
  obtain ⟨a,rfl,rfl⟩:=h.via
  obtain ⟨b,rfl,rfl⟩:=k.via
  rw [← (S.weave_embed s).push_cadd]
  convert S.transport_stock s (Conjectures.Bsd.SeedC03.HeckeWeil.AR.cadd a b) using 1
  ext1 σ
  rw [WProd.get_cadd]
  exact (S.goodCuts.embed.push_cadd ..).symm
lemma dist_sq_eq (h:S.Transport s x X) (k:S.Transport s y Y) :
    dist X Y^2 =
      s.val.width/D.g * ∑ σ,dist (x σ) (y σ)^2:=by
  obtain ⟨a,rfl,rfl⟩:=h.via
  obtain ⟨b,rfl,rfl⟩:=k.via
  rw [(S.weave_embed s).dist_push_sq,WProd.dist_sq_get]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun σ _ => ?_)
  exact (S.goodCuts.embed.dist_push_sq
    (X:=F S.goodCuts) (Y:=F S.tape.Cut) ..).symm
lemma gap_eq (h:S.Transport s x X) (k:S.Transport s y Y) :
    gap X Y =
      s.val.width/D.g * ∑ σ,gap (x σ) (y σ):=by
  obtain ⟨a,rfl,rfl⟩:=h.via
  obtain ⟨b,rfl,rfl⟩:=k.via
  rw [(S.weave_embed s).gap_push,WProd.gap_get]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun σ _ => ?_)
  exact (S.goodCuts.embed.gap_push
    (X:=F S.goodCuts) (Y:=F S.tape.Cut) ..).symm
lemma pair_eq (h:S.Transport s x X) (k:S.Transport s y Y) :
    pair X Y =
      s.val.width/D.g * ∑ σ,pair (x σ) (y σ):=by
  obtain ⟨a,rfl,rfl⟩:=h.via
  obtain ⟨b,rfl,rfl⟩:=k.via
  rw [(S.weave_embed s).pair_push,WProd.pair_get]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun σ _ => ?_)
  exact (S.goodCuts.embed.pair_push
    (X:=F S.goodCuts) (Y:=F S.tape.Cut) ..).symm
open Function
variable {b:D.Bop}
lemma warped (h:S.Transport s x X) (hb:b.Rat)
    (he:∀ σ,Bijective (S.tape.act (b σ)))
    (H:Bijective ((S.slot s).act b)) :
    S.Transport s (fun σ=>warp (S.tape.act (b σ)) (x σ))
      (warp ((S.slot s).act b) X) where
  good σ t:=by rw [cut_warp (he σ)];exact (h.good σ t).map (hb σ)
  split t:=by rw [cut_warp H];exact (h.split t).map hb
  branch σ t:=by
    rw [cut_warp H,cut_warp (he σ),(S.slot s).branch_act σ hb,h.branch σ,
      S.tie.view_map s (h.good σ t) (hb σ),(S.slot s).branch_vert σ (hb σ)]
lemma unwarped (h:S.Transport s x X) (hb:b.Rat)
    (he:∀ σ,Bijective (S.tape.act (b σ)))
    (H:Bijective ((S.slot s).act b)) :
    S.Transport s (fun σ=>unwarp (S.tape.act (b σ)) (x σ))
      (unwarp ((S.slot s).act b) X):=by
  have g σ t:S.Good (cut (unwarp (S.tape.act (b σ)) (x σ)) t):=by
    rw [cut_unwarp (he σ)]
    exact (h.good σ t).comap (hb σ)
  obtain ⟨Z,k⟩:=exists_transport s g
  have l:=k.warped hb he H
  simp only [warp_unwarp] at l
  rwa [h.unique l,unwarp_warp]
end Transport
variable {x y:F S.tape.Cut}
lemma Exposes.shows (h:S.Exposes s x X) (t) :
    cut X t=S.view s (cut x t) :=
  (h.split t).eq_of_branch_eq (S.tie.split _ (h.good 1 t)) fun σ=>h.branch σ t
lemma exposes_of (g:∀ t,S.Good (cut x t))
    (e:∀ t,cut X t=S.view s (cut x t)):S.Exposes s x X where
  good _:=g
  split t:=by rw [e];exact S.tie.split _ (g t)
  branch σ t:=by rw [e]
lemma exists_exposes (s:S.menu) (g:∀ t,S.Good (cut x t)) :
    ∃ X,S.Exposes s x X :=
  exists_transport s (fun _=>g)
lemma Exposes.clip (h:S.Exposes s x X) (a b:ℝ) :
    S.Exposes s (clip x a b) (clip X a b) :=
  exposes_of
    (fun t=>by
      rw [cut_clip];split_ifs
      · exact S.good_top
      · exact h.good 1 t
      · exact S.good_bot)
    (fun t=>by
      rw [cut_clip,cut_clip];split_ifs
      · exact (S.view_top _).symm
      · exact h.shows t
      · exact (S.view_bot _).symm)
lemma Exposes.pairwise (h:S.Exposes s x X) (k:S.Exposes s y Y) :
    pair X Y=s.val.width*pair x y:=by
  rw [h.pair_eq k,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,D.card_br,
    ← mul_assoc,div_mul_cancel₀ _ D.g_pos.ne']
end OAI.NumberTheory.RFS.FinSum
end
noncomputable section
namespace OAI.NumberTheory.RFS.Activation
open OAI.NumberTheory.RankCircuits EC Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable [TapeTheory] [FlagTheory.{1}]
variable {E:Geo} {u:Param}
structure Scene (d:ActData E u) where
  S:Model d.script
  menu:targetMenu≤S.menu
  q:ℚ
  M:Type
  α:Type
  l:Layout u M
  tag:VPlace d.K d.arena.p→M→α
  balanced (v):Balanced (tag v ∘ l.mark)
  entropy_lo:u.h≤Real.log (Nat.card α)
  entropy_hi:Real.log (Nat.card α)≤u.L^(0.001:ℝ)*u.h
namespace Scene
variable {d:ActData E u} (c:Scene d)
abbrev slot:c.S.menu:=⟨actSlot c.q,c.menu (actSlot_mem _)⟩
abbrev P:=c.S.slot c.slot
abbrev Cut:=c.P.obj.Cut
abbrev Flag:=F c.Cut
lemma full:c.P.Full:=c.S.full _
lemma vol:c.P.obj.vol=(actSlot c.q).width:=c.S.slot_vol _
def marker (v:VPlace d.K d.arena.p):c.S.State:=c.S.meter.f u (c.tag v ∘ c.l.mark)
def target (v:VPlace d.K d.arena.p):c.S.State:=dil (scale c.q*u.P*u.L) (c.marker v)
def cash:ℝ:=scale c.q*u.P^2*u.L
def signal:c.S.State:=dil (√u.g)⁻¹ (c.S.meter.read c.l.y)
abbrev showFlag (x:c.S.State):c.Flag:=pushF (c.S.realize c.slot) x
def key (w:FinEmb d.K d.arena.p) (σ:d.script.Br):c.M→c.α :=
  c.tag (VPlace.mk (w.comp σ))
end Scene
end OAI.NumberTheory.RFS.Activation
end
section
section
section
namespace OAI.NumberTheory.RFS
class InitialTheory [TapeTheory] [FlagTheory.{1}]:Prop where
  start:∃ C:ℝ,1≤C ∧ ∀ (D:Script),Init.Invites D→Room D.S D.n →
    ∃ S:Model D,S.menu = ⊤ ∧ Opening C D S.fee
end OAI.NumberTheory.RFS
end
end
end
noncomputable section
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits Conjectures.Bsd.SeedC03.HeckeWeil.AR Stage
open OAI.NumberTheory.RankCircuits.Square (Stamp)
variable {D:Script}
variable [TapeTheory]
namespace FinSum
variable (S:FinSum D)
@[simp] theorem fine_top:S.Fine ⊤ := ⟨S.good_top,S.tape.small_top⟩
@[simp] theorem fine_bot:S.Fine ⊥ := ⟨S.good_bot,S.tape.small_bot⟩
variable {S} {X Y:S.tape.Cut} {T:D.R}
namespace Fine
lemma inf (h:S.Fine X) (k:S.Fine Y):S.Fine (X⊓Y) :=
  ⟨h.good.inf k.good,h.small.inf k.small⟩
lemma sup (h:S.Fine X) (k:S.Fine Y):S.Fine (X⊔Y) :=
  ⟨h.good.sup k.good,h.small.sup k.small⟩
lemma map (hx:S.Fine X) (h:T.Rat D.n):S.Fine ((S.tape.act T).map X):=by
  refine ⟨hx.good.map h,?_⟩
  obtain ⟨a,ha,hg,hga⟩:=h
  have h:T.Rat D.n:=⟨_,ha,hg,hga⟩
  have e:=hx.small.map hga
  rwa [(Op.scalar_commute a T).eq,S.tape.act_mul h hg.rat,
    Obj.Hom.mul_map,(S.tie.scalar ha hg.rat hx.good).1] at e
lemma comap (hx:S.Fine X) (h:T.Rat D.n):S.Fine ((S.tape.act T).comap X):=by
  refine ⟨hx.good.comap h,?_⟩
  obtain ⟨a,ha,hg,hga⟩:=h
  have h:T.Rat D.n:=⟨_,ha,hg,hga⟩
  have e:=hx.small.comap hga
  rwa [S.tape.act_mul hg.rat h,Obj.Hom.mul_comap,
    (S.tie.scalar ha hg.rat hx.good).2] at e
end Fine
variable {B:S.tape.Hist} {m:Move D.K S.tape.Cut}
lemma Valid.good (h:S.Valid B):B.On S.Good :=
  h.fine.imp fun _=>Fine.good
lemma Valid.small (h:S.Valid B):B.On S.tape.Small :=
  h.fine.imp fun _=>Fine.small
lemma Valid.adm (h:S.Valid B):B.On S.tape.Adm :=
  h.fine.imp fun _=>Fine.adm
variable (S) in
@[simp] theorem valid_nil:S.Valid [] :=
  ⟨History.at_nil _,History.on_nil _⟩
lemma Valid.cons (h:S.Valid B) (ha:Unram D.K m.v.1) (hf:S.Fine m.X) :
    S.Valid (m :: B):=⟨h.active.cons ha,h.fine.cons hf⟩
lemma Valid.tail (h:S.Valid (m :: B)):S.Valid B :=
  ⟨h.active.tail,h.fine.tail⟩
lemma Valid.fine_hn (h:S.Valid B) (w):S.Fine (S.tape.hn B w) :=
  ⟨S.tie.good_hn h.active h.good w,((S.tape.delay_good B).opt_leader w).1⟩
end FinSum
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {D:Script} [TapeTheory]
namespace FinSum
variable (S:FinSum D)
@[simp] lemma nice_top:S.Nice ⊤ := ⟨⟨S.good_top,S.tape.small_top⟩,S.tape.sp_top⟩
@[simp] lemma nice_bot:S.Nice ⊥ := ⟨⟨S.good_bot,S.tape.small_bot⟩,S.tape.sp_bot⟩
namespace Nice
variable {S} {X Y:S.tape.Cut}
lemma inf (h:S.Nice X) (k:S.Nice Y):S.Nice (X⊓Y) :=
  ⟨⟨h.good.inf k.good,h.small.inf k.small⟩,h.inv.inf k.inv⟩
lemma sup (h:S.Nice X) (k:S.Nice Y):S.Nice (X⊔Y) :=
  ⟨⟨h.good.sup k.good,h.small.sup k.small⟩,h.inv.sup k.inv⟩
lemma motion (h:S.Nice X) (g):S.Nice (S.tape.motion g X) :=
  ⟨⟨h.good.map (Op.rat_gate g),h.small.motion g⟩,h.inv.motion g⟩
end Nice
lemma basis_nice:IsBasisLattice {X | S.Nice X} where
  supClosed _ h _ k:=Nice.sup h k
  infClosed _ h _ k:=Nice.inf h k
  top_mem:=S.nice_top
  bot_mem:=S.nice_bot
lemma mem_states {X}:X∈S.states↔X∈closure {X | S.Nice X}:=by
  constructor
  · intro h
    refine S.states_le (L:=S.basis_nice.complete)
      (fun _ h=>S.basis_nice.subset_complete h) (fun g Y k => ?_) h
    exact Set.MapsTo.closure (fun _ h=>Nice.motion h g)
      (S.tape.motion g).toPush.continuous k
  · exact fun h=>closure_minimal (fun _ h=>Nice.mem_states h) S.states.rankIsClosed h
lemma good (X:S.states):S.Good X :=
  closure_minimal (s:={X | S.Nice X}) (fun _ (h:S.Nice _)=>h.good) S.closed_good
    ((S.mem_states).mp X.property)
lemma inv (X:S.states):S.tape.Sp X :=
  closure_minimal (s:={X | S.Nice X}) (fun _ (h:S.Nice _)=>h.inv) S.tape.isClosed_sp
    ((S.mem_states).mp X.property)
lemma adm (X:S.states):S.tape.Adm X:=(S.good X).adm
lemma nice_iff (X:S.states):S.Nice X↔S.tape.Small X :=
  ⟨fun h=>h.small,fun h=>⟨⟨S.good X,h⟩,S.inv X⟩⟩
def fin:Set S.states:={X | S.Nice X}
lemma basis_fin:IsBasisLattice S.fin:=S.basis_nice.restrict S.states
lemma dense_fin:Dense S.fin :=
  Subtype.dense_iff.mpr (by
    intro _ hx
    refine closure_mono ?_ (S.mem_states.mp hx)
    exact fun X (h:S.Nice X)=>⟨⟨X,h.mem_states⟩,h,rfl⟩)
lemma embed_realize (s:S.menu):Embed s.val.width (S.realize s) where
  nonneg:=s.val.width_pos.le
  top:=S.view_top s
  mono X Y:=(S.tie.view_le_view s (S.good X) (S.good Y)).mpr
  len_eq X:=S.tie.len_view s (S.good X)
  inf X Y:=S.tie.view_inf s (S.good X) (S.good Y)
lemma realize_motion (s:S.menu) (g) (X:S.states) :
    S.realize s (S.motion g X)=((S.slot s).vert (Op.gate g)).map (S.realize s X) :=
  S.tie.view_map s (S.good X) (Op.rat_gate g)
@[simp] lemma cheap_bot:S.Cheap ⊥ := S.tape.cheap_bot
@[simp] lemma cheap_top:S.Cheap ⊤ := S.tape.cheap_top
namespace Cheap
variable {S} {X Y:S.states}
lemma raw (h:S.Cheap X):S.tape.Cheap X:=h
lemma nice (h:S.Cheap X):S.Nice X:=(S.nice_iff X).mpr h.raw.small
lemma inf (h:S.Cheap X) (k:S.Cheap Y):S.Cheap (X⊓Y) :=
  h.raw.inf k
lemma sup (h:S.Cheap X) (k:S.Cheap Y):S.Cheap (X⊔Y) :=
  h.raw.sup k
lemma motion (h:S.Cheap X) (g):S.Cheap (S.motion g X) :=
  h.raw.motion g
end Cheap
lemma basis_cheap:IsBasisLattice {X | S.Cheap X} :=
  S.tape.basis_cheap.restrict _
lemma isClosed_cheap:IsClosed {X | S.Cheap X} :=
  S.tape.isClosed_cheap.preimage continuous_subtype_val
def cheapLattice:CompleteSublattice S.states :=
  .rankOfClosed {X | S.Cheap X} S.cheap_bot S.cheap_top S.basis_cheap.sup_mem
    S.basis_cheap.inf_mem S.isClosed_cheap
lemma mem_cheapLattice {X}:X∈S.cheapLattice↔S.Cheap X:=Iff.rfl
variable [FlagTheory.{1}] (x y:S.State)
lemma rate_raw:rate (F S.tape.Cut)=1:=(rate_F _).trans S.tape.total_cut
lemma isometry_rawFlag:Isometry S.rawFlag:=S.states.embed.isometry_push
lemma len_rawFlag:len (S.rawFlag x)=len x :=
  (S.states.embed.toGrade.len_push x).trans (one_mul _)
lemma pair_rawFlag:pair (S.rawFlag x) (S.rawFlag y)=pair x y :=
  (S.states.embed.pair_push x y).trans (one_mul _)
lemma rawFlag_le_rawFlag:S.rawFlag x≤S.rawFlag y↔x≤y:=by
  simp only [le_iff_cut,cut_rawFlag]
  rfl
lemma rawFlag_indic (X:S.states):S.rawFlag (indic X)=indic (X:S.tape.Cut) :=
  S.states.embed.toPush.push_ind _
lemma rawFlag_zero:S.rawFlag 0=0:=S.states.embed.toPush.push_zero
lemma rawFlag_shift (a):S.rawFlag (shift x a)=shift (S.rawFlag x) a :=
  S.states.embed.toPush.push_shift ..
lemma rawFlag_act (k:Gate):S.rawFlag (gateAct S.motion k x) =
    gateAct S.tape.motion k (S.rawFlag x) :=
  S.states.embed.toPush.push_gateAct (S.coe_motion k) x
end FinSum
namespace Model
variable [FlagTheory.{1}] (S:Model D)
lemma cheap_action {X} (h:S.Cheap X) (g):S.Cheap (S.meter.action g X):=by
  rw [S.action]
  exact h.motion g
lemma cheap_eval (z t):S.Cheap (cut (S.meter.eval z) t):=by
  rw [Meter.eval,Meter.act,gateAct,(S.meter.action _).toPush.cut_push]
  exact S.cheap_action (S.cheap_dial ..) _
lemma cheap_read {α:Type*} (r:TapeBits→α) (t) :
    S.Cheap (cut (S.meter.read r) t) :=
  S.cheap_eval ..
end Model
end OAI.NumberTheory.RFS
end
section
section
section
namespace OAI.NumberTheory.RFS.Tape
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {D:Script} {S:Square D} (t:Tape S) {X Y:t.Cut}
lemma deg_le_neg_ht (B X):t.deg B X ≤ - t.ht X:=by
  simpa only [List.append_nil,deg_nil] using t.deg_append_le B [] X
lemma deg_nonpos (h:t.Small X) (B):t.deg B X≤0 :=
  (t.deg_le_neg_ht ..).trans (neg_nonpos.mpr h.ht_nonneg)
variable [t.Valid]
lemma red_bot (v):t.red v ⊥ = ⊥ :=
  (Tower.Sub.eq_of_rank bot_le (by rw [t.rank_red _ t.adm_bot,len_bot,Tower.Sub.rank_bot])).symm
lemma red_top (v):t.red v ⊤ = ⊤ :=
  Tower.Sub.eq_of_rank le_top (by
    rw [t.rank_red _ t.adm_top,t.len_top,Tower.Sub.rank_top,t.vert_rank])
@[simp]
lemma loss_bot (B v):t.loss B v ⊥ = 0:=by
  rw [loss,red_bot,Tower.Sub.idx_bot]
@[simp]
lemma deg_bot (B):t.deg B ⊥ = 0:=by simp [deg]
variable {m:Move D.K t.Cut}
lemma deg_cons_of_le (hX:t.Adm X) (hm:t.Adm m.X) (h:X ≤ m.X) (B) :
    t.deg (m :: B) X=t.deg B X:=by
  rw [deg_cons,Tower.Sub.move,Tower.Sub.idx_part_zero (t.red_mono _ hX hm h)
    (Tower.Lat.down_le _ m.nonneg),mul_zero,sub_zero]
lemma deg_cons_of_ge (hX:t.Adm X) (hm:t.Adm m.X) (h:m.X≤X) (B) :
    t.deg (m :: B) X=t.deg B X - m.cost*(len X - len m.X):=by
  rw [t.deg_cons_rank (t.red_mono _ hm hX h),t.rank_red _ hX,t.rank_red _ hm]
lemma deg_cons_top (hm:t.Adm m.X) (B) :
    t.deg (m :: B) ⊤ = t.deg B ⊤ - m.cost*(1 - len m.X):=by
  rw [t.deg_cons_of_ge t.adm_top hm le_top,t.len_top]
lemma rel_deg_mono {A B} (h:∀ v,t.lat A v≤t.lat B v)
    (hx:t.Adm X) (hy:t.Adm Y) (hxy:X≤Y) :
    t.deg A Y - t.deg A X≤t.deg B Y - t.deg B X:=by
  linarith [t.deg_diff_mono h (fun v=>t.red_mono v hx hy hxy)]
lemma rel_deg_append_le (hx:t.Adm X) (hy:t.Adm Y) (hxy:X≤Y) (A B) :
    t.deg (A ++ B) Y - t.deg (A ++ B) X≤t.deg B Y - t.deg B X :=
  t.rel_deg_mono (t.lat_append_le _ _) hx hy hxy
lemma le_rel_deg_cons (hx:t.Adm X) (hy:t.Adm Y) (hxy:X≤Y)
    (m:Move D.K t.Cut) (B) :
    t.deg B Y - t.deg B X - m.cost*(len Y - len X) ≤
      t.deg (m :: B) Y - t.deg (m :: B) X:=by
  let L:=t.lat B m.v
  let K:=(t.red m.v m.X).move m.d L
  let U:=t.red m.v X
  let V:=t.red m.v Y
  have k:=Tower.Sub.idx_mono (show U≤V from t.red_mono _ hx hy hxy)
    (show L.down m.d≤K from Tower.Sub.down_le_move ..)
  have r:U.rank=len X:=t.rank_red _ hx
  have s:V.rank=len Y:=t.rank_red _ hy
  have a:=U.idx_add L K (L.down m.d)
  have b:=V.idx_add L K (L.down m.d)
  rw [U.idx_down,r] at a
  rw [V.idx_down,s] at b
  rw [deg_cons,deg_cons,Move.cost]
  have hw:=m.v.2.weight_pos
  linear_combination m.v.2.weight*(b - a+k)
lemma le_rel_deg_append (hx:t.Adm X) (hy:t.Adm Y) (hxy:X≤Y)
    (A:t.Hist) (B) :
    t.deg B Y - t.deg B X - A.cost*(len Y - len X) ≤
      t.deg (A ++ B) Y - t.deg (A ++ B) X:=by
  induction A with
  | nil=>simp
  | cons m A ih =>
    rw [History.cost_cons,List.cons_append]
    linear_combination ih+t.le_rel_deg_cons hx hy hxy m (A ++ B)
lemma opt_of_forall_le {B s} (hX:t.Small X)
    (h:∀ ⦃Y⦄, t.Small Y→t.deg B Y+s*len Y≤t.deg B X+s*len X) :
    t.Opt B s X:=by
  change (t.delay B).Opt s X
  obtain ⟨Y,hY,eq⟩:=(t.delay_good B).attain s
  exact ⟨hX,((t.delay_good B).bound hX s).antisymm (eq ▸ h hY)⟩
lemma opt_top (B:t.Hist):t.Opt B B.cost ⊤ := by
  refine t.opt_of_forall_le t.small_top fun Y hy => ?_
  have k:=t.le_rel_deg_append hy.adm t.adm_top le_top B []
  rw [List.append_nil,deg_nil,deg_nil,t.ht_top] at k
  linarith [hy.ht_nonneg]
lemma opt_bot (B:t.Hist):t.Opt B 0 ⊥ := by
  refine t.opt_of_forall_le t.small_bot fun Y hy => ?_
  simpa using t.deg_nonpos hy B
lemma hn_top {B:t.Hist} {s} (h:B.cost ≤ s):t.hn B s = ⊤ :=
  top_unique <| (Delay.Good.le_leader (D:=t.delay B) (t.opt_top B)).trans
    ((t.delay_good B).mono h)
lemma hn_bot (B:t.Hist) {s} (h:s<0):t.hn B s = ⊥ :=
  bot_unique <| (t.delay_good B).opt_mono ((t.delay_good B).opt_leader s) (t.opt_bot B) h
end OAI.NumberTheory.RFS.Tape
end
end
end
noncomputable section
namespace OAI.NumberTheory.RFS.Tape
open Stage.Obj Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter Topology
variable {D:Script} {S:Square D} (t:Tape S) [t.Valid]
variable (q:Nat.Primes) {d:ℝ} {X Y:t.Cut}
lemma digAct_eq_send (d) {f:D.R} (hf:f.Good D.n) (hc:f.cost D.n≤0) :
    t.digAct q d f=S.send f d d:=by
  have h:=t.digit_act q d hf (show d+f.cost D.n≤d by linarith)
  rw [t.digit_self] at h
  exact h.symm
@[simp] theorem digAct_one (d):t.digAct q d 1=1:=by
  rw [t.digAct_eq_send q d Op.good_one (by simp),S.send_one_self]
lemma neutral_read (d) (h:t.Adm X):(S.V d).Neutral (t.read q d X) :=
  t.deg_read q d h
lemma len_read' (d) (h:t.Adm X):len (t.read q d X)=max d 0*len X:=by
  rcases le_total 0 d with hd|hd
  · rw [t.len_read q hd h,max_eq_left hd]
  · rw [S.zero_len_V hd,max_eq_right hd,zero_mul]
@[simp] theorem read_top (d):t.read q d ⊤ = ⊤ :=
  eq_of_len_eq le_top (by rw [t.len_read' q d t.adm_top,t.len_top,mul_one,Stage.Obj.len_top,S.V_vol])
@[simp] theorem read_bot (d):t.read q d ⊥ = ⊥ :=
  len_eq_zero.mp (by rw [t.len_read' q d t.adm_bot,Cut.len_bot,mul_zero])
lemma read_motion (d g) (h:t.Adm X) :
    t.read q d (t.motion g X)=S.sendMotion d g (t.read q d X):=by
  have k:=t.read_map q d (Op.good_gate g) h (h.motion g) le_rfl
  rw [t.digAct_eq_send q d (Op.good_gate g) (by simp)] at k
  symm
  refine eq_of_len_eq (show S.sendMotion d g _≤_ from k) ?_
  rw [(S.sendMotion d g).len_eq,t.len_read' q d h,t.len_read' q d (h.motion g),(t.motion g).len_eq]
lemma gap_read_le (hd:0≤d) (h:t.Adm X) (k:t.Adm Y) :
    gap (t.read q d X) (t.read q d Y)≤d*gap X Y:=by
  rw [gap_eq,gap_eq,mul_sub,t.len_read q hd h,← t.len_read q hd (h.inf k)]
  exact sub_le_sub_left (len_mono (le_inf
    (t.read_mono q d (h.inf k) h inf_le_left)
    (t.read_mono q d (h.inf k) k inf_le_right))) _
lemma dist_read_le (hd:0≤d) (h:t.Adm X) (k:t.Adm Y) :
    dist (t.read q d X) (t.read q d Y)≤d*dist X Y:=by
  rw [dist_eq_d1,dist_eq_d1,d1,d1,mul_add]
  exact add_le_add (t.gap_read_le q hd h k) (t.gap_read_le q hd k h)
lemma read_inf (d) (h:t.Cheap X) (k:t.Cheap Y) :
    t.read q d (X⊓Y)=t.read q d X⊓t.read q d Y:=by
  rw [t.read_cheap q d (h.inf k),t.read_cheap q d h,t.read_cheap q d k,t.sat_inf]
  rfl
lemma gap_read (hd:0≤d) (h:t.Cheap X) (k:t.Cheap Y) :
    gap (t.read q d X) (t.read q d Y)=d*gap X Y:=by
  rw [gap_eq,gap_eq,mul_sub,← t.read_inf q d h k,t.len_read q hd h.adm,t.len_read q hd (h.inf k).adm]
lemma read_sup (d) (h:t.Cheap X) (k:t.Cheap Y) :
    t.read q d (X⊔Y)=t.read q d X⊔t.read q d Y:=by
  have a:=(h.sup k).adm
  symm
  refine eq_of_len_eq (sup_le (t.read_mono q d h.adm a le_sup_left)
    (t.read_mono q d k.adm a le_sup_right)) ?_
  rcases le_total 0 d with hd|hd
  · have H:=t.gap_read q hd h k
    rw [gap_eq_sup,gap_eq_sup,mul_sub,t.len_read q hd k.adm,sub_left_inj] at H
    rw [H,t.len_read q hd a]
  · rw [S.zero_len_V hd,S.zero_len_V hd]
lemma sum_gap_read_loss_le (s:Finset Nat.Primes) {d:Nat.Primes→ℝ}
    (hd:∀ q∈s,0≤d q) (h:t.Small X) (k:t.Small Y) :
    ∑ q∈s,(d q*gap X Y - gap (t.read q (d q) X) (t.read q (d q) Y))≤t.ht X+t.ht Y:=by
  have H:=t.read_rebate s Op.good_one h k d
  simp only [t.act_one,Hom.one_map,t.digAct_one,Op.cost_one,add_zero] at H
  refine Eq.trans_le (Finset.sum_congr rfl fun q hq => ?_) H
  have a:=(h.sup k).adm
  rw [gap_eq_sup X Y,gap_eq_sup (t.read q (d q) X),gap_eq,
    inf_eq_right.mpr (sup_le (t.read_mono q _ h.adm a le_sup_left)
      (t.read_mono q _ k.adm a le_sup_right)),
    t.len_read q (hd q hq) k.adm,t.len_read q (hd q hq) a]
  ring
lemma tendsto_gap_read_small (hd:0≤d) (h:t.Small X) (k:t.Small Y) :
    Tendsto (fun q=>gap (t.read q d X) (t.read q d Y)) cofinite (𝓝 (d*gap X Y)):=by
  have H:Summable (fun q=>d*gap X Y - gap (t.read q d X) (t.read q d Y)) :=
    summable_of_sum_le (fun q=>sub_nonneg.mpr (t.gap_read_le q hd h.adm k.adm))
      (fun s=>t.sum_gap_read_loss_le s (d:=fun _=>d) (fun _ _=>hd) h k)
  simpa using H.tendsto_cofinite_zero.const_sub (d*gap X Y)
lemma tendsto_gap_read (hd:0≤d) (h:t.Adm X) (k:t.Adm Y) :
    Tendsto (fun q=>gap (t.read q d X) (t.read q d Y)) cofinite (𝓝 (d*gap X Y)):=by
  refine tendsto_order.mpr ⟨fun r hr => ?_,fun r hr =>
    Eventually.of_forall fun q=>(t.gap_read_le q hd h k).trans_lt hr⟩
  have H:(X,Y)∈closure ({X | t.Small X} ×ˢ {Y | t.Small Y}):=by
    rw [closure_prod_eq];exact ⟨h,k⟩
  have hopen:IsOpen {p:t.Cut×t.Cut |
      d*gap p.1 X+r+d*gap Y p.2<d*gap p.1 p.2} :=
    isOpen_lt (((continuous_const.mul (continuous_fst.gap continuous_const)).add
      continuous_const).add (continuous_const.mul (continuous_const.gap continuous_snd)))
      (continuous_const.mul continuous_gap)
  obtain ⟨⟨U,V⟩,huv,hu,hv⟩:=mem_closure_iff.mp H _ hopen (by simpa)
  change t.Small U at hu
  change t.Small V at hv
  change d*gap U X+r+d*gap Y V<d*gap U V at huv
  filter_upwards [(t.tendsto_gap_read_small hd hu hv).eventually_const_lt huv] with q hq
  linarith [t.gap_read_le q hd hu.adm h,t.gap_read_le q hd k hv.adm,
    gap_triangle (t.read q d U) (t.read q d X) (t.read q d V),
    gap_triangle (t.read q d X) (t.read q d Y) (t.read q d V)]
end OAI.NumberTheory.RFS.Tape
end
noncomputable section
namespace OAI.NumberTheory.RFS
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Stage.Obj
variable {D:Script}
lemma Script.pow_ne_zero (D:Script) (q d):D.pow q d≠0:=by
  intro h
  have e:=D.pow_add q d (-d)
  rw [add_neg_cancel,D.pow_zero,h,zero_mul] at e
  exact one_ne_zero e
lemma Square.ev_long (S:Square D) (n:ℕ) :
    Function.Bijective (S.ev (S.long n) (n+1)):=by
  rw [← S.long_width]
  exact S.ev_bijective _
namespace Tape
variable {S:Square D} (t:Tape S)
variable {X Y:t.Cut} {B:t.Hist}
variable {w w':ℝ} {f:D.R}
section Register
variable [t.Register]
lemma take_mono:Monotone t.take :=
  fun _ _ h=>inf_eq_left.mp (by rw [← t.take_inf,inf_eq_left.mpr h])
lemma generic_mono:Monotone t.generic :=
  fun _ _ h=>t.take_mono (fun _=>Hom.map_mono _ (h _))
@[simp] theorem generic_bot:t.generic ⊥ = ⊥ := by
  rw [generic,show S.evalLong ⊥ = ⊥ from funext fun _=>Hom.map_bot _,t.take_bot]
@[simp] theorem generic_top:t.generic ⊤ = ⊤ := by
  have H:S.evalLong ⊤ = ⊤ := funext fun n=>Hom.range_eq_top.mpr (S.ev_long n).2
  rw [generic,H,t.take_top]
end Register
section Saturation
variable [t.Saturation]
lemma len_sat_le (X) (hw:0≤w):len (t.sat X w)≤w*len X :=
  (t.len_le_generic (t.module_sat X) hw).trans (mul_le_mul_of_nonneg_left
    (len_mono (t.generic_sat_le X)) hw)
lemma len_sat_cheap (h:t.Cheap X) (hw:0≤w):len (t.sat X w)=w*len X :=
  (t.len_sat_le _ hw).antisymm (sub_nonpos.mp ((h.small.defect_le w).trans_eq h.ht))
@[simp] theorem sat_bot:t.sat ⊥ = ⊥ := by
  funext w
  change t.sat ⊥ w = ⊥
  rcases le_total 0 w with hw|hw
  · exact len_eq_zero.mp (le_antisymm (by simpa using t.len_sat_le ⊥ hw) (Cut.len_nonneg _))
  · exact S.bot_V hw _
lemma map_sat_le (hf:f.Good D.n) (hw:w+f.cost D.n≤w') (h:(t.act f).map X≤Y) :
    (S.send f w w').map (t.sat X w)≤t.sat Y w':=by
  rw [(S.send f w w').gc,← t.sat_act hf hw]
  exact t.sat_mono (((t.act f).gc ..).mp h) w
lemma comap_sat_pow (q) {d} (hd:0≤d) (hw:w+d≤w') (X) :
    (S.send (D.pow q d) w w').comap (t.sat X w')=t.sat X w :=
  t.comap_sat_scalar (D.good_pow q hd) (D.scalar_pow ..) (D.pow_ne_zero q d) (D.wc_pow q hd hw) X
lemma prefixClosed_sat (X):S.PrefixClosed (t.sat X) :=
  fun _ _ hw=>t.comap_sat_scalar Op.good_one Op.scalar_one' one_ne_zero (D.wc_one hw) X
variable [t.Register]
lemma sat_iInf {ι:Sort*} (X:ι→t.Cut) :
    t.sat (⨅ i,X i) = ⨅ i,t.sat (X i):=by
  refine le_antisymm (le_iInf fun i=>t.sat_mono (iInf_le _ _)) ?_
  exact t.le_sat (.iInf fun i=>t.module_sat (X i))
    (show S.Neutral _ from .iInf fun i=>t.neutral_sat _)
    (le_iInf fun i=>(t.generic_mono (iInf_le _ i)).trans (t.generic_sat_le _))
lemma sat_motion (g X w) :
    t.sat (t.motion g X) w=S.sendMotion w g (t.sat X w):=by
  rw [S.sendMotion_apply]
  apply Hom.map_comap_of_surjective (S.send_gate_bijective w g).2 _ |>.symm.trans
  rw [← t.sat_act (Op.good_gate g) (D.wc_gate g le_rfl),t.motion_apply,
    Hom.comap_map_of_injective (t.act_gate_bijective g).1]
end Saturation
lemma neutral_sol [t.Solutions] (B):S.Neutral (t.sol B):=t.deg_sol B
lemma neutral_sec [t.Solutions] (B X):S.Neutral (t.sec B X) :=
  (t.neutral_sol B).inf (t.neutral_sat X)
lemma module_sec [t.Solutions] (B X):S.Module (t.sec B X) :=
  (t.module_sol B).inf (t.sat_module X)
@[simp] theorem sec_nil [t.Solutions] (X):t.sec [] X=t.sat X:=by
  funext w
  rw [sec,t.sol_nil]
  exact top_inf_eq _
variable [t.Saturation]
@[simp] theorem sec_bot (B):t.sec B ⊥ = ⊥ :=
  bot_unique ((t.sec_le_sat B ⊥).trans t.sat_bot.le)
variable [t.Solutions]
lemma prefixClosed_sec (B X):S.PrefixClosed (t.sec B X) :=
  (t.prefixClosed_sol B).inf (t.prefixClosed_sat X)
lemma sec_kernel (hf:f.Good D.n) (hB:B.On (t.Stable f))
    (hw:w+f.cost D.n≤w') (X Y) :
    t.sec B (X⊓(t.act f).comap Y) w =
      t.sec B X w⊓(S.send f w w').comap (t.sec B Y w'):=by
  have h:=((S.send f w w').gc ..).mp (t.sol_act hf hB hw)
  rw [sec,sec,sec,t.sat_inf,Pi.inf_apply,t.sat_act hf hw,Hom.comap_inf,
    inf_inf_inf_comm,inf_eq_left.mpr h]
lemma map_sec_le (hf:f.Good D.n) (hB:B.On (t.Stable f))
    (hw:w+f.cost D.n≤w') (h:(t.act f).map X≤Y) :
    (S.send f w w').map (t.sec B X w)≤t.sec B Y w' :=
  le_inf (((S.send f w w').map_mono (t.sec_le_sol _ _ _)).trans (t.sol_act hf hB hw))
    (((S.send f w w').map_mono (t.sec_le_sat _ _ _)).trans (t.map_sat_le hf hw h))
lemma comap_sec_block {q} (hq:B.At (fun v=>v.1≠q)) {d}
    (hd:0≤d) (hw:w+d≤w') (X) :
    (S.send (D.pow q d) w w').comap (t.sec B X w')=t.sec B X w:=by
  rw [sec,sec,Hom.comap_inf,t.comap_sol_block hq hd hw,t.comap_sat_pow q hd hw]
variable [t.Register]
omit [t.Saturation] in
lemma sol_motion (g B w) :
    t.sol (B.instCut (t.motion g)) w=S.sendMotion w g (t.sol B w) :=
  t.sol_gate g B w
lemma sec_motion (g B X w) :
    t.sec (B.instCut (t.motion g)) (t.motion g X) w=S.sendMotion w g (t.sec B X w):=by
  rw [sec,t.sol_motion,t.sat_motion]
  exact ((S.sendMotion w g).toOrderIso.map_inf ..).symm
end Tape
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS.Tape
open Op Stage Obj
variable {D:Script} {S:Square D} {t:Tape S} [t.Register]
    {f:D.R} {U:t.Cut}
lemma Sp.stable (h:t.Sp U) (hf:f.Rat D.n) (hp:f.Pure) :
    t.Stable f U:=by
  obtain ⟨x,hx,hg,hg'⟩:=hf
  have e:=t.act_scalar_bijective hg.rat (scalar_scalar _) (scalar_ne_zero hx)
  have hle:=h hg' ((pure_scalar _).mul hp)
  unfold Stable at *
  rw [t.act_mul hg.rat ⟨x,hx,hg,hg'⟩,Hom.mul_map,Hom.gc,
    (h hg (pure_scalar _)).hom.comap_eq e.1] at hle
  exact hle
lemma Sp.spec (h:t.Sp U):SpecAction.Stable D.n t.act U :=
  fun _=>h.stable
lemma Sp.stable_of_supported (h:t.Sp U) (hf:f.Rat D.n)
    {H:Set Gate} (hs:f.Supported H)
    (hg:∀ g∈H,t.Stable (gate g) U) :
    t.Stable f U :=
  h.spec.supported t.specAction hf hs hg
end OAI.NumberTheory.RFS.Tape
end
noncomputable section
namespace OAI.NumberTheory.RFS.FinSum
open Filter OAI.NumberTheory.RankCircuits Conjectures.Bsd.SeedC03.HeckeWeil.AR WC
open OAI.NumberTheory.RankCircuits.Square (Stamp)
variable {D:Script} [TapeTheory] (S:FinSum D) (B:S.tape.Hist) (s:S.menu)
  (p:Fee.Probe D)
open Classical in
def clips:(S.slot s).Bases:=fun u =>
  if Unram D.K u.1 then S.bases B s u else S.shrink s p u
lemma clips_fin:∀ᶠ u in cofinite,S.clips B s p u=(S.slot s).base u:=by
  filter_upwards [S.bases_fin B s,S.shrink_fin s p] with u hu hv
  simp only [clips,hu,hv,ite_self]
abbrev clipped (w:ℝ):S.W.Bundle :=
  ((S.slot s).can w).modify (S.clips B s p) (S.clips_fin B s p)
def prong (X:S.tape.Cut) (w:ℝ):ℝ :=
  (S.charged B s w).price (S.view s X) -
    (S.clipped B s p w).price (S.probe s p⊓S.view s X)
def pot (X:S.tape.Cut):ℝ :=
  S.prong B s p X s.val.width -
    (1 - p.keep S.menu s.val)*s.val.nu*S.tape.deg B X
open Classical in
def phi (f:Fee D) (X:S.tape.Cut):ℝ :=
  if h:f.Valid S.menu then S.pot B ⟨_,h.mem⟩ f.p X else 0
lemma phi_eq_pot {f:Fee D} (h:f.Valid S.menu) (X) :
    S.phi B f X=S.pot B ⟨_,h.mem⟩ f.p X:=dite_eq_left h
end OAI.NumberTheory.RFS.FinSum
end
noncomputable section
namespace OAI.NumberTheory.RFS.Cabinet
open Filter OAI.NumberTheory.RankCircuits NSA Conjectures.Bsd.SeedC03.HeckeWeil.AR OAI.NumberTheory.RFS.Stage OAI.NumberTheory.RFS.Stage.Obj
open OAI.NumberTheory.RankCircuits.Square (Stamp)
variable {D:Script} (C:Cabinet D) (s:C.menu) (p:Fee.Probe D)
lemma good_probe:(C.slot s).Good (C.probe s p) :=
  (C.good_web s _ _).map (C.full s) p.okA.rat
lemma good_shrunk {w X} :
    (C.shrunk s p w).Good X↔(C.slot s).Good X :=
  ((C.slot s).can w).good_modify.trans ((C.slot s).good_can w)
lemma good_shrunk_probe (w) :
    (C.shrunk s p w).Good (C.probe s p) :=
  (C.good_shrunk s p).mpr (C.good_probe s p)
lemma probe_sep_lb (w) {x} (hx:0≤x) (h:Script.Bop.Costs (D:=D) p.A x) :
    ((C.slot s).sep w).price (C.web s p.block p.thinner) ≤
      ((C.slot s).sep w).price (C.probe s p)+x*(C.slot s).capacity:=by
  have a:=((C.full s).fee_sep p.okA.good h w w).map (C.web s p.block p.thinner)
  rw [Hom.ker_eq_bot.mpr (p.bijective_A _).1,inf_bot_eq,WC.Bundle.deg_bot,zero_add,add_sub_cancel_left,max_eq_left hx,((C.good_web s _ _).sep w).price] at a
  rw [← WithBot.coe_le_coe,WithBot.coe_add, ← ((C.good_probe s p).sep w).price]
  exact a
end OAI.NumberTheory.RFS.Cabinet
end
noncomputable section
namespace OAI.NumberTheory.RFS.Square
open Stage.Obj
variable {D:Script} (S:Square D) (q:Nat.Primes) {s t k m n:ℝ}
def vstep (m n s:ℝ) :=
  (S.lowAct q n (D.pow q s)).comp (S.low q n m)
lemma vstep_zero (m n):S.vstep q m n 0=S.low q n m:=by
  rw [vstep,D.pow_zero,S.lowAct_one]
  rfl
lemma vstep_low (hs:0 ≤ s) (h:n ≤ m+s) (w) :
    (S.vstep q m n s).comp (S.low q m w)=S.vstep q w n s:=by
  rcases le_total n 0 with hn|hn
  · exact Hom.ext fun _=>(S.subsingleton_V hn).elim ..
  unfold vstep
  rcases le_total n s with e|e
  · rw [S.lowAct_pow_long q hn e]
    simp
  rw [S.lowAct_pow q (sub_nonneg.mpr e) hs (sub_add_cancel n s)]
  have nm:n-s ≤ m:=by linarith
  have nn:n-s≤n:=by linarith
  rw [Hom.assoc _ _ (S.low q n m),Hom.assoc _ _ (S.low q n w),S.low_low q nn,
    S.low_low q nn,Hom.assoc,S.low_low q nm]
lemma vstep_lowAct (hs:0 ≤ s) (h:n ≤ m+s) {f:D.R} (hf:f.Good D.n) :
    (S.vstep q m n s).comp (S.lowAct q m f)=(S.lowAct q n f).comp (S.vstep q m n s):=by
  rw [S.lowAct_eq q m hf le_rfl, ← Hom.assoc,S.vstep_low q hs h,vstep,vstep,
    Hom.assoc,S.low_send q n hf le_rfl]
  have c:(S.lowAct q n (D.pow q s)).comp (S.lowAct q n f)=Hom.comp _ _ :=
    (S.lowAct_commute q n (D.good_pow q hs) hf ((D.scalar_pow ..).commute f)).eq
  rw [← Hom.assoc,c,Hom.assoc]
lemma vstep_spot (v:VPlace D.K q) (hs:0 ≤ s) (h:n ≤ m+s) :
    (S.vstep q m n s).comp (S.spot v m)=(S.spot v n).comp (S.vstep q m n s):=by
  rw [← S.spot_long v (le_max_left m n), ← S.spot_long v (le_max_right m n),
    S.vstep_lowAct q hs h (D.spotGood ..)]
lemma vstep_comp (hs:0 ≤ s) (ht:0≤t) (h:n ≤ m+t) (k) :
    (S.vstep q m n t).comp (S.vstep q k m s)=S.vstep q k n (s+t):=by
  nth_rw 2 [vstep]
  rw [← Hom.assoc,S.vstep_lowAct q ht h (D.good_pow q hs),
    Hom.assoc,S.vstep_low q ht h,vstep, ← Hom.assoc,
    vstep,D.pow_add,S.lowAct_mul q n (D.good_pow q hs) (D.good_pow q ht)]
  rfl
lemma vstep_full (hs:0 ≤ s) (h:n=m+s) :
    S.vstep q m n s=S.send (D.pow q s) m n:=by
  rw [vstep, ← S.low_send q n (D.good_pow q hs) (D.wc_pow q hs h.ge),S.low_self]
  rfl
lemma vstep_exact (hs:0 ≤ s) (h:n=m+s) :
    (S.vstep q m n s).range=(S.low q s n).ker:=by
  rw [S.vstep_full q hs h,S.low_ker q hs n]
  rw [show n-s=m by linarith]
section Local
variable {q:Nat.Primes} (v:VPlace D.K q)
abbrev piece (m):=(S.spot v m).range.sub
def ontoPiece (m):(OAI.NumberTheory.RFS.Stage.Obj.Hom ((S.V m).obj) (S.piece v m)) :=
  (S.spot v m).restrict _ le_rfl
lemma surj_ontoPiece (m):Function.Surjective (S.ontoPiece v m):=by
  intro y
  obtain ⟨x,hx⟩:=Hom.mem_range.mp y.property
  exact ⟨x,Subtype.ext hx⟩
lemma spot_piece (x:S.piece v m):S.spot v m x.val=x.val:=by
  obtain ⟨y,rfl⟩:=S.surj_ontoPiece v m x
  exact DFunLike.congr_fun (S.spot_sq v m) y
lemma ontoPiece_val (x:S.piece v m):S.ontoPiece v m x.val=x :=
  Subtype.ext (S.spot_piece v x)
def pieceHom (f:(OAI.NumberTheory.RFS.Stage.Obj.Hom ((S.V m).obj) ((S.V n).obj))):(OAI.NumberTheory.RFS.Stage.Obj.Hom (S.piece v m) (S.piece v n)) :=
  (S.ontoPiece v n).comp (f.comp (S.spot v m).range.incl)
lemma val_pieceHom {f:(OAI.NumberTheory.RFS.Stage.Obj.Hom ((S.V m).obj) ((S.V n).obj))}
    (h:f.comp (S.spot v m)=(S.spot v n).comp f) (x) :
    (S.pieceHom v f x).val=f x.val:=by
  change ((S.spot v n).comp f) x.val=_
  rw [← h,Hom.comp_apply,S.spot_piece]
lemma pieceHom_onto {f:(OAI.NumberTheory.RFS.Stage.Obj.Hom ((S.V m).obj) ((S.V n).obj))}
    (h:f.comp (S.spot v m)=(S.spot v n).comp f) (x) :
    S.pieceHom v f (S.ontoPiece v m x)=S.ontoPiece v n (f x):=by
  apply Subtype.ext
  rw [S.val_pieceHom v h]
  exact DFunLike.congr_fun h x
lemma pieceHom_exact {f:(OAI.NumberTheory.RFS.Stage.Obj.Hom ((S.V k).obj) ((S.V m).obj))}
    {g:(OAI.NumberTheory.RFS.Stage.Obj.Hom ((S.V m).obj) ((S.V n).obj))}
    (hf:f.comp (S.spot v k)=(S.spot v m).comp f)
    (hg:g.comp (S.spot v m)=(S.spot v n).comp g) (h:f.range=g.ker) :
    (S.pieceHom v f).range=(S.pieceHom v g).ker:=by
  apply Cut.ext;intro y
  rw [Hom.mem_range,Hom.mem_ker, ← Subtype.val_injective.eq_iff,
    S.val_pieceHom v hg]
  change _↔g y.val=0
  rw [← Hom.mem_ker, ← h,Hom.mem_range]
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨_,(S.val_pieceHom v hf x).symm⟩
  · rintro ⟨x,hx⟩
    exact ⟨_,(S.pieceHom_onto v hf x).trans (by rw [hx,S.ontoPiece_val])⟩
end Local
end OAI.NumberTheory.RFS.Square
end
noncomputable section
namespace OAI.NumberTheory.RFS.FinSum
variable {D:Script} [TapeTheory] (S:FinSum D)
abbrev masks (s:S.menu):={X | S.Mask s X}
lemma basis_masks (s:S.menu):IsBasisLattice (S.masks s) where
  bot_mem:=Mask.bot
  top_mem:=Mask.top
  infClosed _ h _ k:=Mask.inf h k
  supClosed _ h _ k:=Mask.sup h k
end OAI.NumberTheory.RFS.FinSum
namespace OAI.NumberTheory.RFS.Activation.Scene
open OAI.NumberTheory.RankCircuits EC Param Stage Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable [TapeTheory] [FlagTheory.{1}]
variable {E:Geo} {u:Param} {d:ActData E u} (c:Scene d)
abbrev critical:=c.P.can (actSlot c.q).width
lemma funded:c.critical.Funded:=c.S.deg_le_ordinary _
lemma goodCost:GoodCost c.critical.stock c.critical.debt :=
  c.funded.goodCost
end OAI.NumberTheory.RFS.Activation.Scene
end
noncomputable section
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits EC
open OAI.NumberTheory.RankCircuits.Square (Stamp)
namespace Plate
variable {D:Script} {W:WC D.wt} [W.Sound] {s:Stamp}
def dawn (P:Plate D W s) (full:P.Full) (v:FinPlace D.K) (hv:Unram D.K v.1)
    {d:ℝ} (hd:0≤d):P.Eye :=
  let k:=(d+s.err v.1)*s.b
  have hk:0≤k:=mul_nonneg (add_nonneg hd (s.err_nonneg _)) s.pos'.le
  have he:s.lo v.1 k=d:=by
    rw [s.lo_pos _ hk,mul_div_cancel_right₀ _ s.pos'.ne',add_sub_cancel_right]
  { family:=P.base
    v:=v
    depth:=d
    precision:=k
    safe:=⊤
    depth_nn:=hd
    precision_nn:=hk
    power:=by simpa only [he] using P.pow_lo v k
    sends a:=full.sends_base_unram a.rat hv a.integral }
end Plate
namespace Activation.Scene
variable [TapeTheory] [FlagTheory.{1}]
variable {E:Geo} {u:Param} {d:ActData E u} (c:Scene d)
abbrev dawn (w:FinEmb d.K d.arena.p) {t:ℝ} (ht:0≤t):c.P.Eye :=
  c.P.dawn c.full ⟨_,w⟩ d.arena.unram ht
end Activation.Scene
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS.Activation.Scene
open OAI.NumberTheory.RankCircuits EC Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable [TapeTheory] [FlagTheory.{1}]
variable {E:Geo} {u:Param} {d:ActData E u} (c:Scene d)
structure Pulse (Y:c.Flag):Prop where
  size_sq:size Y^2 ≤ scale c.q
  fixed (g:d.script.Br→Gate) (hg:∀ σ,(g σ).On c.l.mark.bits) :
    c.P.route g Y=Y
  ortho {x:c.S.State} (hx:c.S.meter.Ch c.l.mark.bits x) :
    pair Y (c.showFlag x)=0
  absorb (v) (a:d.script.Br→c.α→u.Γ) :
    let H:=cadd Y (c.showFlag (c.marker v))
    dist (c.P.route (fun σ=>c.l.shift (a σ ∘ c.tag v)) H) H^2 ≤
      scale c.q/u.L^(0.2:ℝ)
def ripple (w) (a:d.script.Br→c.α→u.Γ) (σ:d.script.Br) :=
  c.l.shift (a σ ∘ c.key w σ)
end OAI.NumberTheory.RFS.Activation.Scene
end
noncomputable section
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits Conjectures.Bsd.SeedC03.HeckeWeil.AR Tower WC Filter
open OAI.NumberTheory.RankCircuits.Square (Stamp)
variable {D:Script} [TapeTheory]
namespace Square
variable (S:Square D)
  (view:∀ s,S.tape.Cut→(S.slot s).obj.Cut)
  (B:S.tape.Hist) (s:S.menu)
structure Current (Good:S.tape.Cut→Prop)
    (view:∀ s,S.tape.Cut→(S.slot s).obj.Cut)
    (B:S.tape.Hist):Prop where
  core:S.Core Good view
  active:B.Active
  good:B.On Good
def Honors (u:FinPlace D.K) (T:D.Bop):Prop :=
  ∀ m∈B, ∀ σ,D.here u σ=m.v→S.tape.Stable (T σ) m.X
lemma view_le_guard (m u):view s m.X≤S.guard view s m u:=le_sup_left
open Classical in
lemma branch_guard (m u σ) :
    (S.slot s).branch σ (S.guard view s m u) =
      if D.here u σ=m.v then (S.slot s).branch σ (view s m.X)
      else (S.slot s).branch σ ⊤ := by
  rw [guard,BAction.branch_sup,Stage.Obj.Hom.range,
    (S.slot s).branch_pr]
  by_cases h:D.here u σ=m.v
  · simp [h]
  · simpa [h] using (S.slot s).branch_mono σ (le_top (a:=view s m.X))
variable {Good:S.tape.Cut→Prop}
variable {S view B}
namespace Core
variable (H:S.Core Good view)
include H
lemma cal_view {X} (hx:Good X):(S.slot s).Cal (view s X) :=
  (S.full s).cal_split (H.split s hx) fun σ=>H.cal_branch s σ hx
variable {m:Move D.K S.tape.Cut}
lemma split_guard (hm:Good m.X) (u):(S.slot s).Split (S.guard view s m u) :=
  (H.split s hm).sup ((S.slot s).split_top.map (D.rat_proj _))
lemma cal_guard (hm:Good m.X) (u):(S.slot s).Cal (S.guard view s m u):=by
  apply (S.full s).cal_split (H.split_guard s hm u)
  intro σ
  rw [S.branch_guard]
  split
  · exact H.cal_branch s σ hm
  · simpa only [H.view_top] using H.cal_branch s σ H.top
lemma stable_guard (hm:Good m.X) {u} {T:D.Bop} (ht:T.Rat)
    (h:∀ σ,D.here u σ=m.v→S.tape.Stable (T σ) m.X) :
    ((S.slot s).act T).Stable (S.guard view s m u):=by
  refine (H.split_guard s hm u).le_iff.mpr ?_
  intro σ
  rw [(S.slot s).branch_act σ ht,S.branch_guard]
  split <;> rw [← (S.slot s).branch_vert σ (ht σ)] <;> apply (S.slot s).branch_mono
  · exact (H.stable_view_iff s hm (ht σ)).mpr (h σ ‹_›)
  · exact le_top
end Core
lemma honors_lift {T:D.R} (h:B.On (S.tape.Stable T)) (u) :
    S.Honors B u (D.lift T) :=
  fun m hm _ _=>h m hm
namespace Current
variable (H:S.Current Good view B)
include H
lemma adm:B.On S.tape.Adm:=H.good.imp fun _=>H.core.adm
lemma honors_scalar {T:D.Bop} (ht:T.Rat) (hs:T.Scalar) (u):S.Honors B u T :=
  fun m hm σ _=>S.tape.stable_scalar (ht σ) (hs σ) (H.adm m hm)
lemma honors_pow (q d u):S.Honors B u (D.lift (D.pow q d)) :=
  H.honors_scalar (D.rat_lift (D.rat_pow ..)) (D.scalar_lift (D.scalar_pow ..)) u
lemma honors_proj (A u):S.Honors B u (D.proj A):=by
  refine H.honors_scalar (D.rat_proj A) (fun σ => ?_) u
  rw [D.proj_apply]
  split
  · exact Op.scalar_one'
  · exact Op.scalar_zero'
omit H in
lemma tail {m} (h:S.Current Good view (m :: B)):S.Current Good view B :=
  ⟨h.core,h.active.tail,h.good.tail⟩
end Current
end Square
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS.Tape
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable [FlagTheory.{1}] {D:Script} {S:Square D} (t:Tape S)
def price (B:t.Hist):F t.Cut :=
  assemble (F t.Cut) fun s=>t.hn B (-s)
variable [t.Valid]
lemma atPrice (B:t.Hist):(t.delay B).AtPrice (t.price B) :=
  (t.delay_good B).atPrice (t.deg_bot B) (t.opt_bot B) (t.opt_top B)
lemma cut_price (B s):cut (t.price B) s=t.hn B (-s) :=
  (t.atPrice B).cut_eq s
lemma deg_le_pair (B) {X} (h:t.Small X) :
    t.deg B X≤pair (t.price B) (indic X) :=
  (t.atPrice B).support h
lemma deg_eq_pair {B s X} (h:t.Opt B s X) :
    t.deg B X=pair (t.price B) (indic X) :=
  (t.atPrice B).eq_pair h
lemma len_price (B):len (t.price B)=t.deg B ⊤ :=
  (t.atPrice B).deg_top.symm
lemma anchor_le_price (B:t.Hist):anchor (-B.cost)≤t.price B:=by
  rw [anchor_le_iff,cut_price,neg_neg]
  exact t.hn_top le_rfl
lemma price_nonpos (B):t.price B≤0:=by
  rw [← anchor_zero,le_anchor_iff]
  intro s hs
  rw [cut_price,t.hn_bot B (neg_neg_of_pos hs)]
@[simp]
lemma price_nil:t.price []=0 :=
  (t.price_nonpos []).antisymm (by simpa using t.anchor_le_price [])
end OAI.NumberTheory.RFS.Tape
end
noncomputable section
namespace OAI.NumberTheory.RFS.FinSum
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter Topology
variable {D:Script} [TapeTheory] (S:FinSum D) (q:Nat.Primes) {d:ℝ}
def readout (d) (X:S.states):=S.tape.read q d X
lemma neutral_readout (d X):(S.V d).Neutral (S.readout q d X) :=
  S.tape.neutral_read q d (S.adm X)
lemma grade_readout (hd:0≤d):Grade d (S.readout q d) where
  nonneg:=hd
  top:=S.tape.read_top ..
  mono:=fun X Y=>S.tape.read_mono q d (S.adm X) (S.adm Y)
  len_eq X:=S.tape.len_read q hd (S.adm X)
lemma readout_motion (d g X) :
    S.readout q d (S.motion g X)=S.sendMotion d g (S.readout q d X) :=
  S.tape.read_motion q d g (S.adm X)
lemma gap_readout_tendsto (hd:0≤d) (X Y:S.states) :
    Tendsto (fun q=>gap (S.readout q d X) (S.readout q d Y))
      cofinite (𝓝 (d*gap X Y)) :=
  S.tape.tendsto_gap_read hd (S.adm X) (S.adm Y)
variable [FlagTheory.{1}]
lemma dist_push_readout_tendsto (hd:0≤d) (x y:S.State) :
    Tendsto (fun q=>dist (pushF (S.readout q d) x) (pushF (S.readout q d) y)^2)
      cofinite (𝓝 (d*dist x y^2)):=by
  have:IsCountablyGenerated (cofinite:Filter Nat.Primes):=by
    rw [← (show Function.Injective (fun q:Nat.Primes=>q.val) from Subtype.val_injective).comap_cofinite_eq,
      Nat.cofinite_eq_atTop]
    infer_instance
  exact Push.dist_push_sq_tendsto (fun q=>(S.grade_readout q hd).toPush) (S.gap_readout_tendsto hd) x y
lemma cut_push_readout (hd:0≤d) (x:S.State) (t) :
    cut (pushF (S.readout q d) x) t=S.readout q d (cut x t) :=
  (S.grade_readout q hd).toPush.cut_push x t
lemma push_readout_motion (hd:0≤d) (g) (x:S.State) :
    pushF (S.readout q d) (gateAct S.motion g x) =
      gateAct (S.sendMotion d) g (pushF (S.readout q d) x):=by
  refine cut_ext fun t => ?_
  rw [cut_gateAct,S.cut_push_readout q hd,S.cut_push_readout q hd,cut_gateAct,S.readout_motion]
open MeasureTheory
lemma dist_push_readout_cheap (hd:0≤d) {x y:S.State}
    (hx:∀ t,S.Cheap (cut x t)) (hy:∀ t,S.Cheap (cut y t)) :
    dist (pushF (S.readout q d) x) (pushF (S.readout q d) y)^2=d*dist x y^2:=by
  refine dist_sq_of_displ hd (displ_scale_of_call hd (fun r => ?_))
  rw [call,call,← integral_gap_cut,← integral_gap_cut y,← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [cut_shift,S.cut_push_readout q hd]
  exact S.tape.gap_read q hd (hy _) (hx _)
lemma push_readout_cadd (hd:0≤d) {x y:S.State}
    (hx:∀ t,S.Cheap (cut x t)) (hy:∀ t,S.Cheap (cut y t)) :
    pushF (S.readout q d) (cadd x y) =
      cadd (pushF (S.readout q d) x) (pushF (S.readout q d) y) :=
  (S.grade_readout q hd).toPush.push_cadd (S.dist_push_readout_cheap q hd hx hy)
end OAI.NumberTheory.RFS.FinSum
end
noncomputable section
namespace OAI.NumberTheory.RFS.Arch
open Stage Obj Paint
variable {D:Script} {S:Square D}
structure Canvas (t:Tape S) (n:ℕ) (w:ℝ) where
  q:Nat.Primes
  wide:0<w
  many:0<n
  palette:t.Color q (w/n) (4*n)
lemma Canvas.nonempty (t:Tape S) [t.Colors] {w n} (hw:0<w) (hn:0<n) :
    Nonempty (Canvas t n w) :=
  ⟨⟨⟨2,Nat.prime_two⟩,hw,hn,
    (t.exists_color _ (by positivity) (by positivity)).some⟩⟩
namespace Canvas
variable {n:ℕ} {w:ℝ} {t:Tape S} (c:Canvas t n w)
    {i j:Stripe n} {f g:D.R}
def span (_c:Canvas t n w) (p:ℕ):=p*(w/n)
@[simp] lemma span_zero:c.span 0=0:=by simp [span]
lemma span_nonneg (p):0≤c.span p:=by
  have:=c.wide;unfold span;positivity
lemma span_add (p r):c.span (p+r)=c.span p+c.span r:=by simp [span,add_mul]
@[simp] lemma span_full:c.span n=w :=
  mul_div_cancel₀ _ (by exact_mod_cast c.many.ne')
lemma span_le {p} (hp:p≤n):c.span p≤w:=by
  apply le_trans _ c.span_full.le
  have:=c.wide;unfold span;gcongr
def tiles:Tiles t.Reg (Stripe n) where
  e:=c.palette.proj
  ortho:=⟨fun i=>by simp [c.palette.ortho],fun h=>by simp [c.palette.ortho,h]⟩
  sum_one:=c.palette.sum
def compress:=c.tiles.keep (fun i j=>i.stripe=j.stripe)
lemma speed {p} (hf:f.Good D.n) (hc:f.cost D.n≤c.span p)
    (h:c.tiles.cell (t.act f) i j≠0) :
    ∃ a≤p,j.walk a=i:=by
  by_contra! hn
  exact h (c.palette.speed hf hc j i fun a ha e=>hn a ha (Fin.ext e.symm))
variable [t.Register]
lemma shift (i:Stripe n) (p) :
    t.act (D.pow c.q (c.span p))*c.tiles.e i =
      c.tiles.e (i.walk p)*t.act (D.pow c.q (c.span p)):=by
  induction p with
  | zero=>rw [Stripe.walk_zero,span_zero,D.pow_zero,t.act_one,one_mul,mul_one]
  | succ p ih =>
    have e :
        t.act (D.pow c.q (c.span 1))*c.tiles.e (i.walk p) =
          c.tiles.e (i.walk (p+1))*t.act (D.pow c.q (c.span 1)):=by
      rw [Stripe.walk_add,show c.span 1=w/n by simp [span]]
      exact c.palette.shift _ _ rfl
    rw [c.span_add,add_comm (c.span p),D.pow_add,t.act_mul (D.rat_pow ..) (D.rat_pow ..),
      mul_assoc,ih, ← mul_assoc,e,mul_assoc]
lemma shift_ne (hf:f.Rat D.n) (p) (h:c.tiles.cell (t.act f) i j≠0) :
    c.tiles.cell (t.act (D.pow c.q (c.span p)*f)) (i.walk p) j≠0:=by
  rw [Tiles.cell,t.act_mul (D.rat_pow ..) hf, ← mul_assoc, ← c.shift,
    mul_assoc _ _ (t.act f),mul_assoc]
  intro he
  apply h
  have hi:=(t.act_scalar_bijective (D.rat_pow c.q (c.span p))
    (D.scalar_pow ..) (D.pow_ne_zero _ _)).1
  apply DFunLike.ext;intro x
  apply hi
  rw [Tiles.cell, ← Hom.mul_apply,he,Hom.zero_apply,map_zero]
lemma recedes {p k} (hk:k≤p) (hf:f.Rat D.n)
    (hg:(D.pow c.q (c.span p)*f).Good D.n)
    (hc:(D.pow c.q (c.span p)*f).cost D.n≤c.span k)
    (h:c.tiles.cell (t.act f) i j≠0) :
    ∃ d,p-k≤d∧d≤p∧i.walk d=j:=by
  obtain ⟨a,ha,e⟩:=c.speed hg hc (c.shift_ne hf p h)
  refine ⟨p-a,by omega,by omega,Stripe.walk_cancel (d:=a) ?_⟩
  rw [← Stripe.walk_add,Nat.sub_add_cancel (ha.trans hk),e]
variable {M N:Paint D}
lemma recedes_ticket (hf:Ticket M c.q w w f)
    (h:c.tiles.cell (t.act f) i j≠0):∃ d≤n,i.walk d=j:=by
  obtain ⟨d,_,hd,e⟩:=c.recedes (le_refl n) hf.rat (by rw [span_full];exact hf.cost.1)
    (by rw [span_full];exact hf.cost.2) h
  exact ⟨_,hd,e⟩
lemma compress_zero (hf:Ticket 0 c.q w (w+w) f):c.compress (t.act f)=0:=by
  refine c.tiles.keep_eq_zero fun i j h hs => ?_
  obtain ⟨d,hlo,hhi,e⟩:=c.recedes (show n≤n+n by omega) hf.rat
    (by rw [span_add,span_full];exact hf.cost.1)
    (by rw [span_add,span_full];simpa using hf.cost_of_zero (by linarith [c.wide])) h
  have:=Stripe.nowrap e (by omega) hs
  omega
lemma compress_eq (hf:Ticket M c.q w (w+w) f) (hg:Ticket M c.q w (w+w) g) :
    c.compress (t.act f)=c.compress (t.act g):=by
  have hz:=hf.sub hg
  rw [sub_self] at hz
  rw [compress, ← sub_eq_zero, ← Tiles.keep_sub, ← t.act_sub hf.rat hg.rat]
  exact c.compress_zero hz
lemma compress_mul (hf:Ticket M c.q w w f) (hg:Ticket N c.q w w g) :
    c.compress (t.act (f*g))=c.compress (t.act f)*c.compress (t.act g):=by
  rw [t.act_mul hf.rat hg.rat]
  refine c.tiles.keep_mul fun i j k h h' => ?_
  obtain ⟨_,hd,e⟩:=c.recedes_ticket hf h
  obtain ⟨_,hd',e'⟩:=c.recedes_ticket hg h'
  exact Stripe.together hd hd' e e'
end Canvas
end OAI.NumberTheory.RFS.Arch
end
noncomputable section
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits NSA Conjectures.Bsd.SeedC03.HeckeWeil.AR Stage Obj
variable {D:Script}
namespace Cabinet
lemma send_sum (C:Cabinet D) {ι:Type*} {v w:ℝ} (h:v≤w)
    (s:Finset ι) {F:ι→D.R} (hg:∀ i∈s,(F i).Good D.n)
    (hw:∀ i∈s,v+(F i).cost D.n≤w) :
    C.send (∑ i∈s,F i) v w = ∑ i∈s,C.send (F i) v w:=by
  classical
  induction s using Finset.induction_on with
  | empty=>simpa using C.send_zero h
  | insert i s hi ih =>
    rw [Finset.forall_mem_insert] at hg hw
    rw [Finset.sum_insert hi,C.send_add hg.1 (Op.good_sum hg.2) hw.1,
      ih hg.2 hw.2,Finset.sum_insert hi]
    rw [add_comm, ← le_sub_iff_add_le]
    exact Op.cost_sum_le hg.2 (sub_nonneg.mpr h)
      (fun j hj=>by linarith only [hw.2 _ hj])
lemma send_prefix (C:Cabinet D) {v v' w w':ℝ} {f:D.R}
    (hv:v'≤v) (hw:w'≤w)
    (hg:f.Good D.n) (h:v+f.cost D.n≤w)
    (hf:f=0∨v'+f.cost D.n≤w') :
    (C.send f v w).map (C.send 1 v' v).range≤(C.send 1 w' w).range:=by
  rcases hf with rfl|hf
  · rw [C.send_zero (by simpa using h)]
    simp
  rw [← Hom.map_top, ← Hom.comp_map,C.send_comp_one hg h hv, ← C.one_comp_send hg hw hf,
    Hom.comp_map]
  exact Hom.map_le_range ..
end Cabinet
variable {ι:Type}
lemma Script.wc_block (D:Script) (b:(Arr D.S (fixed ι))) {v w} (h:v≤w) (i:ι) :
    v+(Op.block b i:D.R).cost D.n≤w:=by
  simpa [Op.cost_block]
namespace Square
variable (S:Square D) (b:(Arr D.S (fixed ι)))
lemma ortho (w:ℝ):Ortho (fun i=>S.send (Op.block b i) w w):=by
  have mul (i j:ι) :
      S.send (Op.block b i) w w*S.send (Op.block b j) w w =
      S.send (Op.block b i*Op.block b j) w w :=
    (S.send_mul (Op.good_block ..) (Op.good_block ..)
      (D.wc_block b le_rfl i) (D.wc_block b le_rfl j)).symm
  classical
  exact ⟨fun i=>by rw [mul,Op.block_idem],
    fun hij=>by rw [mul,Op.block_mul,ite_eq_right hij,S.send_zero le_rfl]⟩
variable [Fintype ι]
lemma sum_send_block (w:ℝ) : ∑ i,S.send (Op.block b i) w w=1:=by
  rw [← S.send_sum le_rfl _ (fun _ _=>Op.good_block ..) (fun i _=>D.wc_block b le_rfl i),
    Op.sum_block,S.send_one_self]
def blocks (w:ℝ):=(S.ortho b w).blocks (S.sum_send_block b w)
def mold (w:ℝ) (a:ι→ℝ) :=
  (S.blocks b w).glue fun i=>(S.send 1 (a i) w).range
lemma send_mold {f:D.R} (hg:f.Good D.n) {v w}
    {a c:ι→ℝ} (ha:∀ i,a i≤v) (hc:∀ i,c i≤w)
    (hw:v+f.cost D.n≤w)
    (hf:∀ i j,let y:=Op.block b i*f*Op.block b j;
                 y≠0→a j+y.cost D.n≤c i) :
    (S.send f v w).map (S.mold b v a)≤S.mold b w c:=by
  classical
  rw [mold,Blocks.glue,Hom.map_iSup]
  refine iSup_le fun j=>Ortho.le_of_map_le (S.sum_send_block b w) fun i => ?_
  rw [mold,Blocks.glue]
  refine le_iSup_of_le i (le_inf (Hom.map_le_range ..) ?_)
  have gi:=(Op.good_block b i _).mul hg
  have wi:=D.wc_mul (Op.good_block ..) hg (D.wc_block b le_rfl i) hw
  rw [← Hom.comp_map, ← S.send_mul (Op.good_block ..) hg (D.wc_block b le_rfl i) hw]
  refine Hom.map_le.mpr fun x hx => ?_
  have hj:=(S.ortho b v).apply_of_mem_block (S.sum_send_block b v) hx.1 j
  rw [ite_eq_left rfl] at hj
  rw [← hj, ← Hom.comp_apply, ← S.send_mul gi (Op.good_block ..) wi (D.wc_block b le_rfl j)]
  exact Hom.map_le.mp (S.send_prefix (ha j) (hc i) (gi.mul (Op.good_block ..))
    (D.wc_mul gi (Op.good_block ..) wi (D.wc_block b le_rfl j))
    (or_iff_not_imp_left.mpr (hf i j))) hx.2
end Square
namespace Tape
variable {S:Square D} (t:Tape S) [t.Valid]
lemma send_inj {f:D.R} (hg:f.Good D.n) (hi:Function.Injective (t.act f)) {v w}
    (hw:v+f.cost D.n≤w) :
    Function.Injective (S.send f v w):=by
  rw [← Hom.ker_eq_bot,Hom.ker]
  have e:=t.sat_act hg hw ⊥
  rw [← Hom.ker,Hom.ker_eq_bot.mpr hi,t.sat_bot] at e
  exact e.symm
variable [Fintype ι] (b:(Arr D.S (fixed ι)))
lemma cheap_block (i:ι):t.Cheap ((t.blocks b).block i):=by
  rw [blocks_block, ← Hom.map_top]
  exact t.cheap_top.map (Op.good_block ..) (Op.cost_block ..).le
lemma sat_block (i:ι) (w:ℝ) :
    t.sat ((t.blocks b).block i) w=(S.blocks b w).block i:=by
  have le (i:ι) :
      (S.blocks b w).block i≤t.sat ((t.blocks b).block i) w:=by
    have h:=t.map_sat_le (Op.good_block ..) (D.wc_block b (le_refl w) i)
      ((Hom.map_top _).le)
    rw [t.sat_top,Pi.top_apply,Hom.map_top] at h
    exact h
  symm
  rcases le_total w 0 with hw|hw
  · exact (S.bot_V hw _).trans (S.bot_V hw _).symm
  refine eq_of_len_eq (le i) ((Finset.sum_eq_sum_iff_of_le
    (fun j _=>len_mono (le j))).mp ?_ i (Finset.mem_univ _))
  simp_rw [t.len_sat_cheap (t.cheap_block b _) hw]
  rw [(S.blocks b w).mass, ← Finset.mul_sum,(t.blocks b).mass,
    t.total_cut,mul_one]
  exact S.V_vol_eq hw
end Tape
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS.Square
open Filter Topology Conjectures.Bsd.SeedC03.HeckeWeil.AR OAI.NumberTheory.RankCircuits
open Stage Stage.Obj Tower WC WC.Bundle
variable {D:Script} {S:Square D} [TapeTheory]
variable {s:S.menu} {X Y:S.tape.Cut} {f:D.R}
variable {d w w' r:ℝ} {u:FinPlace D.K}
variable (S)
abbrev pic (s) (X):=S.scene (S.tape.sat X) s
private lemma forward_one {w w'} (hw:w≤w') (X) :
    (S.send 1 w w').map (S.tape.sat X w)≤S.tape.sat X w' :=
  S.tape.map_sat_le Op.good_one (D.wc_one hw) (by simp [S.tape.act_one])
lemma mono_sat_image {V:S.W.C.Obj} (g:(w:ℝ)→(OAI.NumberTheory.RFS.Stage.Obj.Hom ((S.V w).obj) V))
    (hg:∀ {w w'},w≤w'→(g w').comp (S.send 1 w w')=g w) (X) :
    Monotone (fun w=>(g w).map (S.tape.sat X w)):=by
  intro w w' hw
  dsimp only
  rw [← hg hw,Hom.comp_map]
  exact (g w').map_mono (S.forward_one hw X)
lemma tendsto_pic (s X) :
    Tendsto (fun w=>(S.ev s w).map (S.tape.sat X w)) atTop (𝓝 (S.pic s X)) :=
  tendsto_atTop_iSup (S.mono_sat_image _ (S.ev_send_one s) X)
lemma tendsto_digit (p d) (hx:S.tape.Small X) :
    Tendsto (fun w=>(S.tape.digit p d w).map (S.tape.sat X w))
      atTop (𝓝 (S.tape.read p d X)):=by
  rw [S.tape.read_sat p d hx]
  exact tendsto_atTop_iSup (S.mono_sat_image _ (S.tape.digit_prefix p d) X)
lemma ev_le_pic (s w X) :
    (S.ev s w).map (S.tape.sat X w)≤S.pic s X :=
  le_iSup (fun w=>(S.ev s w).map (S.tape.sat X w)) w
lemma substantial_pic (s w X) :
    ((S.slot s).can w).Substantial (S.pic s X) :=
  mem_closure_of_tendsto (S.tendsto_pic s X) (Eventually.of_forall fun w'=>by
    have k:=(S.integral_ev s w').rational.map (S.tape.neutral_sat X w').good
    exact ((S.slot s).good_can w).mpr (((S.slot s).good_can w').mp k))
lemma pic_mono (s):Monotone (S.pic s) :=
  fun _ _ h=>iSup_mono fun w=>(S.ev s w).map_mono (S.tape.sat_mono h w)
lemma pic_bot (s):S.pic s ⊥ = ⊥ := by simp [pic,scene]
lemma vert_pic (s) (hf:f.Good D.n) (h:(S.tape.act f).map X≤Y) :
    ((S.slot s).vert f).map (S.pic s X)≤S.pic s Y:=by
  rw [pic,scene,Hom.map_iSup]
  refine iSup_le fun w => ?_
  rw [← Hom.comp_map, ← S.ev_send s hf le_rfl,Hom.comp_map]
  exact (Hom.map_mono _ (S.tape.map_sat_le hf le_rfl h)).trans (S.ev_le_pic ..)
lemma scalar_pic (s) (hf:f.Good D.n) (hs:f.Scalar) (hx:S.tape.Adm X) :
    ((S.slot s).vert f).Stable (S.pic s X) :=
  S.vert_pic s hf (S.tape.stable_scalar hf.rat hs hx)
lemma stable_pic (s) (hx:S.tape.Adm X):(S.slot s).Stable (S.pic s X):=by
  intro q d
  have aux {r:ℝ} (hr:0≤r) :
      ((S.slot s).vert (D.pow q r)).map (S.pic s X)=S.pic s X :=
    eq_of_len_eq (S.scalar_pic s (D.good_pow q hr) (D.scalar_pow ..) hx)
      (Hom.len_map_of_injective ((S.slot s).vert_pow_bijective q r).1 _)
  rcases le_total 0 d with h|h
  · exact (aux h).le
  · calc
      ((S.slot s).vert (D.pow q d)).map (S.pic s X)
          = ((S.slot s).vert (D.pow q d)).map
              (((S.slot s).vert (D.pow q (-d))).map (S.pic s X)):=by
            rw [aux (neg_nonneg.mpr h)]
      _≤S.pic s X:=by
        rw [← Hom.mul_map, ← (S.slot s).vert_mul (D.rat_pow ..) (D.rat_pow ..),
          ← D.pow_add,add_neg_cancel,D.pow_zero,(S.slot s).vert_one,Hom.one_map]
end OAI.NumberTheory.RFS.Square
end
noncomputable section
namespace OAI.NumberTheory.RFS
open Stage.Obj Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter Topology
variable {D:Script} {S:Square D}
lemma Square.len_radix (S:Square D) (q) {v w u} (hv:0≤v) (hw:0≤w)
    (hu:u=v+w) (U:(S.V v).obj.Cut) (V:(S.V w).obj.Cut) :
    len ((S.send 1 v u).map U⊔(S.send (D.pow q v) w u).map V)=len U+len V:=by
  have a:v≤u:=by simpa [hu]
  have b:w+v≤u:=((add_comm ..).trans hu.symm).le
  have l:=len_val ((S.send 1 v u).map U) ((S.send (D.pow q v) w u).map V)
  rw [Hom.len_map_of_injective (S.send_one_inj a),
    Hom.len_map_of_injective (S.send_pow_inj q hv b),bot_unique (le_trans
      (inf_le_inf (Hom.map_le_range ..) (Hom.map_le_range ..)) (S.radix q hv hw hu).le),
    Cut.len_bot,zero_add] at l
  exact l
lemma Square.Module.len_add {T} (h:S.Module T) {v w} (hv:0≤v) (hw:0≤w) :
    len (T v)+len (T w)≤len (T (v+w)):=by
  let q:Nat.Primes:=⟨2,Nat.prime_two⟩
  have a:v≤v+w:=by simpa
  have b:w+v≤v+w:=(add_comm ..).le
  refine le_trans ?_ (Conjectures.Bsd.SeedC03.HeckeWeil.AR.len_mono (sup_le (h.one a) (h.pow q hv b)))
  exact (S.len_radix q hv hw rfl _ _).ge
namespace Tape
lemma rank_eq {L:Type*} [RankLat L] {X Y:L} (h:X≤Y) (k:len Y≤len X):X=Y :=
  eq_of_len_eq h ((len_mono h).antisymm k)
lemma rank_iSup_le {L:Type*} [RankLat L] {ι:Type*} [Preorder ι] [Nonempty ι]
    [IsDirectedOrder ι] {U:ι→L} (hm:Monotone U) {r} (h:∀ i,len (U i)≤r) :
    len (⨆ i,U i)≤r :=
  le_of_tendsto (continuous_len.continuousAt.tendsto.comp (tendsto_atTop_iSup hm)) (.of_forall h)
variable (t:Tape S) [t.Register]
variable {T:S.Sections}
lemma generic_inf' (U V):t.generic (U⊓V)=t.generic U⊓t.generic V:=by
  unfold generic
  rw [← t.take_inf]
  exact congrArg t.take (funext fun n=>Hom.map_inf_of_injective (S.ev_long n).1 _ _)
lemma generic_sup' (U V):t.generic (U⊔V)=t.generic U⊔t.generic V:=by
  unfold generic
  rw [← t.take_sup]
  exact congrArg t.take (funext fun _=>Hom.map_sup ..)
lemma len_generic_of_slope {r} (h:Slope (fun w=>len (T w)) r):len (t.generic T)=r:=by
  refine t.len_take _ ?_
  refine (h.tendsto.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)).congr
    (fun n => ?_)
  rw [Square.evalLong,Hom.len_map_of_injective (S.ev_long n).1]
  rfl
lemma slope_generic (h:S.Module T):Slope (fun w=>len (T w)) (len (t.generic T)):=by
  obtain ⟨r,hr⟩:=Slope.exists_superadditive (Cut.len_nonneg _) h.len_mono
    (fun _ _=>h.len_add) (fun _ hw=>S.V_len_le hw _)
  rwa [t.len_generic_of_slope hr]
lemma len_le_generic' (h:S.Module T) {w} (hw:0≤w) :
    len (T w)≤w*len (t.generic T) :=
  (t.slope_generic h).lower hw (by
    filter_upwards [eventually_ge_atTop 0] with x hx
    exact h.len_add hx hw)
lemma len_generic_le (h:S.Module T) {r} (k:∀ w,0≤w→len (T w)≤w*r) :
    len (t.generic T)≤r :=
  (t.slope_generic h).le (Slope.linear _) ((eventually_ge_atTop 0).mono k)
lemma generic_iSup {ι:Type*} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
    {U:ι→S.Sections} (hm:Monotone U) (h:∀ i,S.Module (U i)) :
    t.generic (⨆ i,U i) = ⨆ i,t.generic (U i):=by
  refine (rank_eq (iSup_le fun i=>t.generic_mono (le_iSup U i))
    (t.len_generic_le (.iSup h) ?_)).symm
  intro w hw
  rw [iSup_apply]
  refine rank_iSup_le (fun _ _ e=>hm e w) (fun i=>(t.len_le_generic' (h i) hw).trans ?_)
  exact mul_le_mul_of_nonneg_left (len_mono (le_iSup (fun j=>t.generic (U j)) i)) hw
lemma generic_sat_le' (X):t.generic (t.sat X)≤X:=by
  let ι:={U:S.Sections // S.Module U∧S.Neutral U∧t.generic U≤X}
  have:Nonempty ι:=⟨⊥, S.module_bot,S.neutral_bot,(t.generic_bot.le.trans bot_le)⟩
  have:IsDirectedOrder ι:=by
    constructor
    intro U V
    refine ⟨⟨U.val⊔V.val,U.property.1.sup V.property.1,U.property.2.1.sup V.property.2.1,?_⟩,
      le_sup_left (a:=U.val),le_sup_right (b:=V.val)⟩
    rw [t.generic_sup']
    exact sup_le U.property.2.2 V.property.2.2
  have e:t.sat X ≤ ⨆ i:ι,i.val :=
    iSup_le fun U=>iSup_le fun hm=>iSup_le fun hn=>iSup_le fun k =>
      le_iSup (fun i:ι=>i.val) ⟨U,hm,hn,k⟩
  refine (t.generic_mono e).trans ?_
  rw [t.generic_iSup (U:=fun i:ι=>i.val) (fun _ _ k=>k) (fun i=>i.property.1)]
  exact iSup_le fun i=>i.property.2.2
lemma generic_sat' {X} (hX:t.Small X):t.generic (t.sat X)=X:=by
  obtain ⟨c,h⟩:=hX
  refine rank_eq (t.generic_sat_le' _) ((Slope.affine _ c).le
    (t.slope_generic (t.sat_module X)) (.of_forall fun w => ?_))
  exact sub_le_iff_le_add.mpr (h w)
lemma sat_inf' (X Y):t.sat (X⊓Y)=t.sat X⊓t.sat Y:=by
  refine le_antisymm (le_inf (t.sat_mono inf_le_left) (t.sat_mono inf_le_right))
    (t.le_sat_of_neutral ((t.sat_module X).inf (t.sat_module Y))
      ((t.neutral_sat X).inf (t.neutral_sat Y)) ?_)
  rw [t.generic_inf']
  exact inf_le_inf (t.generic_sat_le' X) (t.generic_sat_le' Y)
end Tape
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS.Tape
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Stage.Obj Filter Topology
variable {D:Script} {S:Square D} (t:Tape S)
variable {B:t.Hist} {X Y:t.Cut} {s w:ℝ}
section Bound
variable [t.Profiles]
lemma le_len_sec (B) (h:t.Small X) (w) :
    t.deg B X+w*len X≤len (t.sec B X w):=by
  rw [← le_sub_iff_add_le]
  apply le_of_tendsto (t.sec_growth B h)
  filter_upwards [eventually_ge_atTop w] with v hv
  linarith [t.len_sec_le B h hv]
lemma le_len_sol (B) (h:t.Small X) (w) :
    t.deg B X+w*len X≤len (t.sol B w) :=
  (t.le_len_sec B h w).trans (len_mono (t.sec_le_sol ..))
end Bound
variable {t}
lemma Opt.small (h:t.Opt B s X):t.Small X:=h.1
lemma Opt.eq (h:t.Opt B s X):t.deg B X+s*len X=len (t.sol B s):=h.2
lemma Opt.le_hn (h:t.Opt B s X):X≤t.hn B s :=
  Delay.Good.le_leader (D:=t.delay B) h
variable (t) [t.Valid]
lemma opt_hn (B s):t.Opt B s (t.hn B s):=(t.delay_good B).opt_leader s
lemma small_hn (B s):t.Small (t.hn B s):=(t.opt_hn B s).small
lemma hn_mono (B):Monotone (t.hn B):=(t.delay_good B).mono
variable {t}
namespace Opt
lemma len_sec (h:t.Opt B s X) (hw:s≤w) :
    len (t.sec B X w)=t.deg B X+w*len X:=by
  refine le_antisymm ((t.len_sec_le B h.small hw).trans ?_) (t.le_len_sec B h.small w)
  linarith [len_mono (t.sec_le_sol B X s),h.eq]
lemma sec_eq (h:t.Opt B s X) (hw:w ≤ s):t.sec B X w=t.sol B w:=by
  have hs:t.sec B X s=t.sol B s :=
    eq_of_len_eq (t.sec_le_sol ..) ((h.len_sec le_rfl).trans h.eq)
  rw [← t.prefixClosed_sec B X hw,hs,t.prefixClosed_sol B hw]
lemma sol_le_sat (h:t.Opt B s X) (hw:w ≤ s):t.sol B w≤t.sat X w :=
  h.sec_eq hw ▸ t.sec_le_sat B X w
lemma span_le (h:t.Opt B s X):t.span (t.sol B) s≤X :=
  (t.generic_mono (((t.module_sat X).gen_le_iff (t.sol B) s).mpr
    (h.sol_le_sat le_rfl))).trans (t.generic_sat_le X)
lemma mono (h:t.Opt B s X) (k:t.Opt B w Y) (hw:s<w):X≤Y :=
  (t.delay_good B).opt_mono h k hw
lemma hn_le (h:t.Opt B s X) (hw:w<s):t.hn B w≤X :=
  (t.opt_hn B w).mono h hw
end Opt
end OAI.NumberTheory.RFS.Tape
end
noncomputable section
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits Conjectures.Bsd.SeedC03.HeckeWeil.AR
lemma Script.exists_active (D:Script) {L:Type*} (X:L) {c:ℝ} (hc:0≤c) :
    ∃ m:Move D.K L,m.X=X∧Unram D.K m.v.1∧m.cost=c:=by
  obtain ⟨q,hq⟩:=(cofinite_unram D.K).exists
  obtain ⟨v⟩:=(inferInstance:Nonempty (VPlace D.K q))
  exact ⟨⟨⟨q,v⟩,c/v.weight,div_nonneg hc v.weight_pos.le,X⟩,rfl,hq,
    mul_div_cancel₀ _ v.weight_pos.ne'⟩
namespace Tape
variable {D:Script} {S:Square D} (t:Tape S) [t.Valid]
  {B:t.Hist} {m:Move D.K t.Cut} {X Y:t.Cut} {a:ℝ}
lemma super (B) (hx:t.Small X) (hy:t.Small Y) :
    t.deg B X+t.deg B Y≤t.deg B (X⊓Y)+t.deg B (X⊔Y) :=
  (t.delay_good B).super hx hy
lemma opt_of_nested (hx:t.Small X)
    (h:∀ Y,t.Small Y→(X≤Y∨Y≤X) →
      t.deg B Y+a*len Y≤t.deg B X+a*len X):t.Opt B a X:=by
  refine t.opt_of_forall_le hx fun Y hy => ?_
  linear_combination h _ (hx.inf hy) (.inr inf_le_left) +
    h _ (hx.sup hy) (.inl le_sup_left)+t.super B hx hy - a*len_val X Y
lemma sec_cons_of_le (hm:t.Small m.X) (hle:X ≤ m.X) (B) :
    t.sec (m :: B) X=t.sec B X:=by
  funext w
  exact le_antisymm
    (inf_le_inf (t.sol_anti m B w) le_rfl)
    (le_inf ((t.sec_mono B hle w).trans (t.sol_cons hm B w)) inf_le_right)
namespace Opt
variable {t}
lemma bound (h:t.Opt B a X) (hy:t.Small Y) :
    t.deg B Y+a*len Y≤t.deg B X+a*len X :=
  (t.le_len_sol B hy a).trans h.eq.ge
lemma cons_le (h:t.Opt B a X) (hm:t.Adm m.X) (hle:X ≤ m.X) :
    t.Opt (m :: B) a X :=
  t.opt_of_forall_le h.small fun Y hy=>by
    rw [t.deg_cons_of_le h.small.adm hm hle]
    exact (add_le_add_left (t.deg_cons_le ..) _).trans (h.bound hy)
lemma cons_ge (h:t.Opt B a X) (hm:t.Adm m.X) (hle:m.X≤X) :
    t.Opt (m :: B) (a+m.cost) X:=by
  refine t.opt_of_nested h.small fun Y hy k => ?_
  rcases k with k|k
  · rw [t.deg_cons_of_ge h.small.adm hm hle,
      t.deg_cons_of_ge hy.adm hm (hle.trans k)]
    linear_combination h.bound hy
  · linear_combination h.bound hy+t.le_rel_deg_cons hy.adm h.small.adm k m B
end Opt
variable {t}
lemma leak (hm:t.Small m.X) (h:t.Opt (m :: B) a Y) :
    (m.cost - a)*gap Y m.X ≤ -t.deg B m.X∧a*gap m.X Y ≤ -t.deg B m.X:=by
  have k:=t.super (m :: B) hm h.small
  have i:=h.bound (hm.inf h.small)
  have s:=h.bound (hm.sup h.small)
  rw [t.deg_cons_of_le hm.adm hm.adm le_rfl] at k
  constructor
  · rw [t.deg_cons_of_ge (hm.sup h.small).adm hm.adm le_sup_left] at k
    have e:gap Y m.X=len (m.X⊔Y) - len m.X:=by
      rw [gap,inf_comm]
      linarith [len_val m.X Y]
    rw [e]
    linear_combination k+i+t.deg_nonpos (hm.sup h.small) B - a*len_val m.X Y
  · rw [gap]
    linear_combination k+s+t.deg_nonpos (hm.inf h.small) (m :: B) - a*len_val m.X Y
lemma heavy (hm:t.Small m.X) (h:t.Opt (m :: B) a Y)
    (ha:1≤a) (hc:a+a*a ≤ m.cost) :
    dist Y m.X≤2*(-t.deg B m.X/a) ∧
    t.deg B m.X - (-t.deg B m.X/a)≤t.deg (m :: B) Y:=by
  have ha':0<a:=zero_lt_one.trans_le ha
  obtain ⟨i,j⟩:=leak hm h
  have p:a*gap Y m.X ≤ -t.deg B m.X/a:=by
    rw [le_div_iff₀' ha',← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (by linarith:a*a ≤ m.cost-a) (gap_nonneg ..)).trans i
  constructor
  · rw [dist_eq_d1,d1_eq,two_mul]
    exact add_le_add ((le_mul_of_one_le_left (gap_nonneg ..) ha).trans p)
      ((le_div_iff₀' ha').mpr j)
  · have k:=h.bound hm
    rw [t.deg_cons_of_le hm.adm hm.adm le_rfl] at k
    rw [gap] at p
    linear_combination p+k+a*len_mono (inf_le_right (a:=Y) (b:=m.X))
end Tape
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS.FinSum
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {D:Script} [TapeTheory] (S:FinSum D)
def wholeBin:S.Bin where
  H:=[]
  lo:=⊥
  hi:=⊤
  a:=0
  δ:=0
  valid:=S.valid_nil
  fine_lo:=S.fine_bot
  fine_hi:=S.fine_top
  le:=bot_le
  a_nonneg:=le_rfl
  δ_nonneg:=le_rfl
  opt_lo:=S.tape.opt_bot []
  opt_hi:=by simpa using S.tape.opt_top []
  sp:=History.on_nil _
  sp_lo:=S.tape.sp_bot
  sp_hi:=S.tape.sp_top
lemma respects_wholeBin {e:Gate →* Gate} (h:Function.Injective e) :
    S.wholeBin.Respects e where
  inj:=h
  stable _:=History.on_nil _
  stable_lo _:=S.tape.stable_bot _
  stable_hi _:=S.tape.stable_top _
lemma wt_wholeBin (X):S.wholeBin.wt X=len X:=by
  simp only [Bin.wt,wholeBin,len_bot,sub_zero]
lemma mass_wholeBin:S.wholeBin.mass=1:=by
  rw [Bin.mass,wt_wholeBin];exact S.tape.total_cut
lemma score_wholeBin (B X):S.wholeBin.score B X=S.tape.deg B X:=by
  simp only [Bin.score,wholeBin,List.append_nil,S.tape.deg_bot,sub_zero,zero_mul,add_zero]
lemma value_wholeBin (B w):S.wholeBin.value B w=len (S.tape.sol B w):=by
  change len (S.tape.sec (B ++ []) ⊤ (0+w)) - len (S.tape.sec (B ++ []) ⊥ (0+w))=_
  rw [zero_add,List.append_nil,S.tape.sec_top,S.tape.sec_bot,Pi.bot_apply,len_bot,sub_zero]
lemma good_wholeBin {X} (h:S.Good X):S.wholeBin.Good X:=⟨bot_le,le_top,h⟩
lemma fine_wholeBin {X} (h:S.Fine X):S.wholeBin.Fine X:=⟨bot_le,le_top,h⟩
lemma deg_nil_lb {B w X} (h:S.tape.Opt B w X) : -|w| ≤ S.tape.deg [] X:=by
  rw [S.tape.deg_nil]
  apply le_trans _ (S.tape.deg_le_neg_ht B X)
  have p:w*len X ≤ |w| :=
    (mul_le_mul (le_abs_self _) (S.tape.len_le_one X) (len_nonneg _) (abs_nonneg _)).trans_eq
      (mul_one _)
  linarith [h.eq,len_nonneg (S.tape.sol B w)]
end OAI.NumberTheory.RFS.FinSum
end
noncomputable section
namespace OAI.NumberTheory.RFS
open Stage.Obj Filter Topology Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace Script
variable (D:Script)
structure Clears (v:AllVPlace D.K) (d:ℝ) (f:D.R):Prop where
  good:f.Good D.n
  scalar:f.Scalar
  ne:f≠0
  cost:f.cost D.n≤v.2.weight*d
  divAt:f.DivAt D.n v.2.rep d
lemma exists_clears (v:AllVPlace D.K) {d} (hd:0≤d):∃ f,D.Clears v d f:=by
  obtain ⟨f,hne,hsc,hg,hc,h⟩ :=
    Op.small_scalar (S:=D.S) (G:=Gate) v.2.rep D.n hd
  rw [VPlace.mk_rep] at hc
  exact ⟨f,hg,hsc,hne,hc,h⟩
end Script
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory
namespace RankCircuits.NSA
namespace FProb
open Finset Real
variable {I J:Type*}
private lemma exists_good (P:FProb J) {f:J->ℝ} {a:ℝ}
  (hf:P.eval f<=a):∃ j∈P.supp,f j<=a:=by
 by_contra! h
 obtain ⟨j,hj⟩:=P.supp_nonempty
 exact (P.mono_on_strict (f:=λ _=>a) (λj m=>(h j m).le)
  ⟨j,hj,h j hj⟩).not_ge (by simpa)
private lemma greedy [Fintype I] (P:FProb J) (g:I->J->ℝ)
    (mgf:∀ i,P.eval (λj=>exp (g i j))<=1) (n:ℕ) :
    ∃ x:Fin n->J,(∀ k,x k∈P.supp) ∧
      ∑ i,exp (∑ k,g i (x k))<=Nat.card I:=by
  induction n with
  | zero =>
    exact ⟨Fin.elim0,λk=>k.elim0,by simp [Nat.card_eq_fintype_card]⟩
  | succ n ih =>
    obtain ⟨x,m,h⟩:=ih
    let e i:=exp (∑ k,g i (x k))
    have next:P.eval (λj => ∑ i,e i*exp (g i j))<=Nat.card I:=by
      rw [FMeasure.eval_sum]
      refine le_trans (sum_le_sum λi _ => ?_) h
      rw [FMeasure.eval_mul]
      exact mul_le_of_le_one_right (exp_pos _).le (mgf i)
    obtain ⟨j,mj,t⟩:=P.exists_good next
    exact ⟨Fin.snoc x j,λk=>by cases k using Fin.lastCases <;> simp [m,mj],
      by simpa [e,Fin.sum_univ_castSucc,exp_add] using t⟩
private lemma shift (P:FProb J) (f:J->ℝ) (z:P.eval f=0)
  {b:ℝ} (hb:10<=b) (u:∀ j∈P.supp, |f j| <= 2*b) :
  P.eval (λj=>exp ((b^5)⁻¹*(f j - 1/(2*b))))<=1:=by
 have bp:0<b:=by linarith
 have next j (m:j∈P.supp) :
   exp ((b^5)⁻¹*(f j - 1/(2*b)))<=1+(b^5)⁻¹*f j:=by
  have sm : |(b^5)⁻¹*(f j - 1/(2*b))| <= 3/b^4:=by
   rw [abs_le]
   have h:=abs_le.mp (u j m)
   have hl:=mul_le_mul_of_nonneg_right h.1 bp.le
   have hr:=mul_le_mul_of_nonneg_right h.2 bp.le
   constructor <;> field_simp <;> nlinarith only [hb,hl,hr]
  have a:=(abs_le.mp (abs_exp_sub_one_sub_id_le (sm.trans (by
   field_simp
   exact (by linarith:3<=b).trans (le_self_pow₀ (by linarith) (by decide)))))).2
  have c:=a.trans (sq_le_sq.mpr (sm.trans (le_abs_self _)))
  have e:=c.trans (show (3/b^4)^2<=(b^5)⁻¹*(1/(2*b)) by field_simp;nlinarith only [hb])
  linarith only [e]
 exact (P.mono_on next).trans (by rw [FMeasure.eval_add,eval_const,FMeasure.eval_mul,z];simp)
lemma empirical [Finite I] (P:FProb J) (f:I->J->ℝ)
  {b:ℝ} (hb:10<=b) (u:∀ i j,j∈P.supp -> |f i j| <= b)
  (hc:log (Nat.card I)<=b) {n:ℕ} (hn:b^8<=n) :
  ∃ x:Fin n->J,(∀ k,x k∈P.supp) ∧
    ∀ i, |(∑ k,f i (x k))/n - P.eval (f i)| <= 1/b:=by
 let:=Fintype.ofFinite I
 have bp:0<b:=by linarith
 have np:0<(n:ℝ):=(pow_pos bp _).trans_le hn
 let f' (p:I×Bool) (j:J):=if p.2 then f p.1 j else -f p.1 j
 have ub p j (m:j∈P.supp) : |f' p j| <= b:=by
  unfold f';split <;> simpa using u p.1 j m
 let g p j:=(b^5)⁻¹*(f' p j - P.eval (f' p) - 1/(2*b))
 have sh p:P.eval (λj=>exp (g p j))<=1:=by
  apply shift P (λj=>f' p j - P.eval (f' p)) _ hb
  · have l : -b<=P.eval (f' p):=by
      rw [← P.eval_const (-b)]
      exact P.mono_on (λj m=>(abs_le.mp (ub p j m)).1)
    have r:P.eval (f' p)<=b :=
      (P.mono_on (λj m=>(abs_le.mp (ub p j m)).2)).trans (P.eval_const _).le
    intro j m;rw [abs_le];constructor <;> linarith only [abs_le.mp (ub p j m),l,r]
  · simp [FMeasure.eval_sub]
 obtain ⟨x,m,t⟩:=P.greedy g sh n
 refine ⟨x,m,λi => ?_⟩
 have step p:(∑ k,f' p (x k))/n - P.eval (f' p)<=1/b:=by
  let:Nonempty I:=⟨i⟩
  have cp:0<(Nat.card I:ℝ):=Nat.cast_pos.mpr Nat.card_pos
  have h : ∑ k,g p (x k)<=2*b:=by
    have w:=(single_le_sum (f:=λp=>exp (∑ k,g p (x k))) (λ _ _=>(exp_pos _).le)
      (mem_univ p)).trans t
    rw [Nat.card_prod,show Nat.card Bool=2 by simp,Nat.cast_mul,Nat.cast_ofNat,
      <- le_log_iff_exp_le (by positivity),log_mul cp.ne' (by norm_num)] at w
    linarith [log_le_sub_one_of_pos (by norm_num:(0:ℝ)<2)]
  unfold g at h
  rw [← Finset.mul_sum,sum_sub_distrib,sum_sub_distrib,sum_const,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,nsmul_eq_mul] at h
  field_simp at h ⊢
  have:4*b^7<=n:=le_trans (by
    rw [pow_succ' b 7]
    gcongr;linarith) hn
  linarith only [h,this]
 refine abs_le.mpr ⟨?_,step (i,true)⟩
 have l:=step (i,false)
 simp [f',FMeasure.eval_neg,neg_div] at l
 rw [one_div]
 linarith
end FProb
end OAI.NumberTheory.RankCircuits.NSA
end
