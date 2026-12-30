import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P085
/- SPDX-License-Identifier: Apache-2.0
Modified for this proof from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
CGandGameEngineLearner/goldbach-proofs@e1d01966a06688ad52742408695dc1c57c922722
and cadamcat/tate-shafarevich-finiteness-lean4@7f684fc5d47bc2c0db67b59a84d9485c237994bf.
https://www.apache.org/licenses/LICENSE-2.0 -/
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo
open scoped Classical
namespace Rise
variable {p:Stage} (r:Rise p)
def code (a:r.Pass) (j:RID p) (m:ℕ):StateSpace p :=
 ⟨r.state a j m,(r.state_ok a j m).trans_le (r.width_range m).2⟩
def Partial (σ:Design p) (a:r.Pass) (x:Fin p.e.d->ℝ) (m:ℕ) (j:RID p) :=
 ∀ i:Fin p.e.d,i.val < m -> |x i - r.cx σ a j i| <= r.side/2
def scan (σ:Design p) (m:ℕ) (a:r.Pass) (x:Fin p.e.d->ℝ):Stamp p :=
 if h:∃ j,r.Partial σ a x m j then some (r.code a h.choose m) else none
variable {a b:r.Pass} {x y:Fin p.e.d->ℝ} {S:Suite p} {σ:Design p}
 {m:ℕ} {j l:RID p} {s:StateSpace p} {i:Fin p.e.d}
set_option maxRecDepth 4096 in
lemma partial_unique (hj:r.Partial σ a x m j) (hl:r.Partial σ a x m l) :
    ∀ i:Fin p.e.d,i.val < m->j i=l i:=by
  intro i h
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    refine r.xmid_unique (hj i h) ?_
    rw [r.state_prefix a i.isLt.le (λk g=>ih k g (lt_trans g h))]
    exact hl i h
set_option maxRecDepth 4096 in
lemma scan_code (hm:m<=p.e.d) (hj:r.Partial σ a x m j) :
  r.scan σ m a x=some (r.code a j m):=by
 have h:∃ l,r.Partial σ a x m l:=⟨j,hj⟩
 rw [scan,dite_eq_left h]
 exact congrArg some (Fin.ext (r.state_prefix a hm (r.partial_unique h.choose_spec hj)))
set_option maxRecDepth 4096 in
lemma of_scan (h:r.scan σ m a x=some s) :
   ∃ j,r.Partial σ a x m j/\r.code a j m=s:=by
 unfold scan at h
 split at h
 · rename_i e
   exact ⟨_,e.choose_spec,Option.some.inj h⟩
 · contradiction
set_option maxRecDepth 4096 in
lemma scan_start (σ a x b y):r.scan σ 0 a x=r.scan σ 0 b y:=by
 rw [r.scan_code (j:=0) (Nat.zero_le _) (by simp [Partial]),
   r.scan_code (j:=0) (Nat.zero_le _) (by simp [Partial])]
 simp [code]
set_option maxRecDepth 4096 in
lemma scan_final:r.keepX σ a x↔r.scan σ p.e.d a x≠none:=by
 constructor
 · rintro ⟨j,h⟩
   rw [r.scan_code (j:=j) le_rfl (λi _=>h i)]
   simp
 · unfold scan
   split
   · rename_i e
     obtain ⟨j,h⟩:=e
     exact λ _=>⟨j,λi=>h i i.isLt⟩
   · simp
set_option maxRecDepth 4096 in
lemma extend (h:r.Partial σ b y i l) {k}
   (g : |y i - r.xmid σ i (r.state b l i) k| <= r.side/2) :
   ∃ l',r.Partial σ b y (i.val+1) l'∧l' i=k/\r.state b l' i=r.state b l i:=by
 let l':=Function.update l i k
 have same (m:Fin p.e.d) (lt:m < i):l' m=l m :=
   Function.update_of_ne lt.ne _ _
 have prev:=r.state_prefix b i.isLt.le same
 have now:l' i=k:=Function.update_self ..
 refine ⟨l',λm lt => ?_,now,prev⟩
 rcases (show m <= i from Nat.le_of_lt_succ lt).eq_or_lt with eq|le
 · rw [eq,cx,prev,now]
   exact g
 · rw [cx,r.state_prefix b m.isLt.le (λn hn=>same n (lt_trans (show n < m from hn) le)),
    same m le]
   exact h m le
variable {t:Fin p.tests}
end Rise
end Geo
end EllipticRank
end NumberTheory
end OAI
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.Growth
namespace OAI
namespace NumberTheory
namespace RankCircuits
namespace XTR
namespace Vertical
open NSA Growth HX HX.Obj
variable {G H D:Scale} {κ:HX.Sig G} {C:HX G κ} {κ₂:HX.Sig H} {E:HX H κ₂}
variable {V:E.Obj} {O:C.Obj} (v:Vertical D V O)
open Tally
variable {N:(fixed ℤ)} (cap:FitsZ G N)
def bill (x:(fixed ℤ)->V.Sector) (i:(fixed ℤ)):H.R :=
 letI:=(cap.mono v.fine).seg
 Scale.sum λj:ZSeg 0 N =>
  if 0<ZSeg.val j/\ZSeg.val j <= i then v.toll (x (ZSeg.val j)) else 0
lemma legal_bill:Legal (@bill G H D κ C κ₂ E V O v):=by
 refine legal_fun λ _ N hN=>plot_fun λ _ a c _ =>
  plot_fun λ _ b _ hx=>plot_fun λQ r _ hi => ?_
 have hN':=((hN.reindex a).reindex b).reindex r
 unfold bill
 refine (((Scale.legal_sum Q).app (Transfer.Prog.plot_readType Wh2 whseg
  (ZSeg.whplot (legal_auto 0 Q) hN'))).app
   (plot_proof λk=>((c (b (r k))).mono v.fine).seg)).app ?_
 refine plot_fun λU t _ hj => ?_
 have hz:=ZSeg.whplotval (legal_auto 0 U) (hN'.reindex t) hj
 exact plot_ite ((legal_and.map (legal_truth.map (Lift.plot_map₂ (λa b:ℤ=>a<b)
  (legal_auto 0 U) hz))).app (legal_truth.map (Lift.plot_map₂ (λa b:ℤ=>a<=b) hz
   (hi.reindex t)))) (v.legal_toll.map (((hx.reindex r).reindex t).app hz)) (legal_auto _ U)
variable {x:(fixed ℤ)->V.Sector} (lx:Legal x)
include lx
private lemma billLeg (i) :
  Legal (λj:ZSeg 0 N =>
   if 0<ZSeg.val j/\ZSeg.val j <= i then v.toll (x (ZSeg.val j)) else 0):=by
 refine legal_fun λP _ j=>plot_ite ?_
  (v.legal_toll.map (lx.map (ZSeg.legal_val.map j))) (legal_auto _ P)
 exact (legal_and.map (legal_truth.map
  (Lift.plot_map₂ (λa b:ℤ=>a<b) (legal_auto _ P) (ZSeg.legal_val.map j)))).app
   (legal_truth.map (Lift.plot_map₂ (λa b:ℤ=>a<=b) (ZSeg.legal_val.map j) (legal_auto _ P)))
lemma bill_zero:v.bill cap x 0=0:=by
 have:=(cap.mono v.fine).seg
 unfold bill
 have z:Scale.sum (λ _:ZSeg 0 N=>(0:H.R))=0:=by rw [Scale.sum_const,mul_zero]
 apply Eq.trans _ z
 apply congrArg Scale.sum
 funext j
 exact ite_eq_right (λh=>not_lt_of_ge h.2 h.1)
lemma bill_nonneg (i):0<=v.bill cap x i:=by
 have:=(cap.mono v.fine).seg
 refine Scale.sum_nonneg (v.billLeg (N:=N) lx i) ?_
 intro j;split;exact v.toll_nonneg _;exact le_rfl
lemma bill_mono:Monotone (v.bill cap x):=by
 have:=(cap.mono v.fine).seg
 intro i j hij
 refine Scale.sum_mono (v.billLeg (N:=N) lx i) (v.billLeg (N:=N) lx j) ?_
 intro k
 split
 · next h=>rw [ite_eq_left ⟨h.1,h.2.trans hij⟩]
 · split;exact v.toll_nonneg _;exact le_rfl
lemma bill_step {i} (hi:0 <= i) (ni:i<N) :
   v.bill cap x (i+1)=v.bill cap x i+v.toll (x (i+1)):=by
 classical
 have:=(cap.mono v.fine).seg
 have e:0 < i+1:=add_pos_of_nonneg_of_pos hi zero_lt_one
 let j:=ZSeg.mk (i+1) e.le (show i+1<=N by (revert ni;refine (ask (ad (ad start i) N) _).use ?_;rintro ⟨⟨_,i⟩,N⟩ ni);omega)
 have ej:ZSeg.val j=i+1:=by simp [j]
 rw [← delta j (v.toll _)]
 have ld:Legal (λk:ZSeg 0 N=>if k=j then v.toll (x (i+1)) else 0) :=
   legal_fun λQ _ hk=>plot_ite ((((legal_internal_eq Q).app (legal_auto _ Q)).app hk).app
    (legal_auto j Q)) (legal_auto _ Q) (legal_auto _ Q)
 unfold bill
 rw [←Scale.sum_add (v.billLeg (N:=N) lx i) ld]
 apply congrArg Scale.sum
 funext k
 by_cases h:k=j
 · subst k;simp [ej,e,not_le.mpr (show i < i+1 by linarith)]
 · have nz:=ZSeg.val_injective.ne h
   rw [ej] at nz
   have:ZSeg.val k <= i+1↔ZSeg.val k <= i:=by (revert nz;refine (ask (ad (ad (ad start N) k) i) _).use ?_;rintro ⟨⟨⟨_,N⟩,k⟩,i⟩ nz);omega
   simp [h,this]
end Vertical
namespace Vertical
open NSA Growth HX HX.Obj
variable {G H D:Scale} {κ:HX.Sig G} {C:HX G κ} {κ₂:HX.Sig H} {E:HX H κ₂}
variable {V:E.Obj} {O:C.Obj} (v:Vertical D V O)
structure Ready (n:(fixed ℤ)) (x:(fixed ℤ)->V.Sector):Prop where
 leg:Legal x
 anti:Antitone x
 below {i}:i<=0->x i=v.north
 above {i}:n < i->x i=v.south
def clean (x:(fixed ℤ)->V.Sector):=∀ i,v.Tight (x i)
def nil (i:(fixed ℤ)):=if i<=0 then v.north else v.south
lemma legal_nil:Legal v.nil:=legal_fun λQ _ hi =>
 plot_ite (legal_truth.map (Lift.plot_map₂ (λi j:ℤ=>i<=j) hi (legal_auto 0 Q)))
  (legal_auto v.north Q) (legal_auto v.south Q)
lemma ready_nil:v.Ready 0 v.nil where
 leg:=v.legal_nil
 anti i j h:=by
  unfold nil;split
  · next e=>rw [ite_eq_left (h.trans e)]
  · split;exact v.ord;exact le_rfl
 below e:=ite_eq_left e
 above e:=ite_eq_right (not_le.mpr e)
lemma clean_nil:v.clean v.nil:=by
 intro i;unfold nil;split;exact v.tight_north;exact v.tight_south
variable {v} {N m n:(fixed ℤ)} {x y:(fixed ℤ)->V.Sector}
namespace Ready
variable (h:v.Ready n x)
include h
lemma mono (le:n <= m):v.Ready m x :=
 ⟨h.leg,h.anti,h.below,λk=>h.above (le.trans_lt k)⟩
lemma lower (i):v.south<=x i :=
 (h.above (lt_of_lt_of_le (show n<n+1 by linarith) (le_max_left _ i))).symm.trans_le
   (h.anti (le_max_right ..))
lemma upper (i):x i<=v.north :=
 (h.anti (min_le_right 0 i)).trans_eq (h.below (min_le_left ..))
lemma clean_of (cap:FitsZ G N) (size:n<=N)
  (l:(AlmostLE (H.res G.v) (v.bill cap x n) 0)):v.clean x:=by
 intro i
 rcases le_or_gt i 0 with lo|lo
 · rw [h.below lo];exact v.tight_north
 rcases lt_or_ge n i with hi|hi
 · rw [h.above hi];exact v.tight_south
 obtain ⟨j,j0,rfl⟩:∃ j,0<=j/\i=j+1:=by
  revert lo
  refine (ask (ad start i) _).use ?_
  rintro ⟨_,i⟩ lo
  change 0<(i:ℤ) at lo
  change ∃ j:ℤ,0<=j/\i=j+1
  exact ⟨i-1,sub_nonneg.mpr ((show ∀ j:ℤ,0<j->1<=j by omega) i lo),(sub_add_cancel i 1).symm⟩
 have lt:j<N:=by linarith
 have e:=v.bill_mono cap h.leg hi
 rw [v.bill_step cap h.leg j0 lt] at e
 exact v.tight_iff.mpr ⟨h.lower _,h.upper _,by
  (apply AlmostLE.balance l;linarith only [bill_nonneg v cap h.leg j,e])⟩
end Ready
lemma clean.bill (cx:v.clean x) (cap:FitsZ G N) (lx:Legal x) (n) :
  (AlmostLE (H.res G.v) (v.bill cap x n) 0):=by
 have:=(cap.mono v.fine).seg
 have:=cap.seg
 have e:=Scale.sum_nonpos_thru v.fine
  (λj:ZSeg 0 N =>
   if 0<ZSeg.val j/\ZSeg.val j<=n then v.toll (x (ZSeg.val j)) else 0) (v.billLeg lx n) (by
    intro j;split
    · have a:=(valResAle (x:=v.toll (x (ZSeg.val j))) (y:=0) v.fine).mp
       (v.toll_tight (cx (ZSeg.val j)))
      exact a
    · (apply AlmostLE.of_le;positivity))
 change (AlmostLE G.v ((v.bill cap x n).val) _) at e
 exact (valResAle v.fine).mpr e
end OAI.NumberTheory.RankCircuits.XTR.Vertical
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA
open Pin21
namespace OAI.NumberTheory.RankCircuits.XTR.Vertical
open NSA Growth HX HX.Obj
variable {G H D:Scale} {κ:HX.Sig G} {C:HX G κ} {κ₂:HX.Sig H} {E:HX H κ₂}
variable {V:E.Obj} {O:C.Obj} (v:Vertical D V O)
variable {N:(fixed ℤ)} (cap:FitsZ G N)
def gate (n i j:(fixed ℤ)) (a:V.Sector) :=
 if i<=0 then v.north else
  if i<=j/\j<=n then a⊓v.north⊔v.south else v.south
def form (n:(fixed ℤ)) (z:ZSeg 0 N->V.Sector) (i:(fixed ℤ)) :=
 letI:=(cap.mono v.fine).seg
 Sector.join λj=>v.gate n i (ZSeg.val j) (z j)
lemma legal_gate:Legal v.gate:=by
 refine legal_fun λ _ _ hn=>plot_fun λ _ r _ hi =>
  plot_fun λ _ t _ hj=>plot_fun λQ u _ ha => ?_
 have a:=((hn.reindex r).reindex t).reindex u
 have b:=(hi.reindex t).reindex u
 have c:=hj.reindex u
 exact plot_ite (legal_truth.map (Lift.plot_map₂ (λx y:ℤ=>x<=y) b (legal_auto 0 Q)))
  (legal_auto v.north Q) (plot_ite
   ((legal_and.map (legal_truth.map (Lift.plot_map₂ (λx y:ℤ=>x<=y) b c))).app
    (legal_truth.map (Lift.plot_map₂ (λx y:ℤ=>x<=y) c a)))
   ((((Sector.legal_sup Q).app (legal_auto V Q)).app
    ((((Sector.legal_inf Q).app (legal_auto V Q)).app ha).app (legal_auto v.north Q))).app
    (legal_auto v.south Q)) (legal_auto v.south Q))
lemma legal_form:Legal (@form G H D κ C κ₂ E V O v):=by
 refine legal_fun λ _ N hN=>plot_fun λ _ a c _=>plot_fun λ _ b _ hn =>
  plot_fun λ _ r _ hz=>plot_fun λQ u _ hi => ?_
 have hd:=(((hN.reindex a).reindex b).reindex r).reindex u
 unfold form
 refine ((((Sector.legal_join Q).app (legal_auto V Q)).app (Transfer.Prog.plot_readType Wh2 whseg
  (ZSeg.whplot (legal_auto 0 Q) hd))).app
  (plot_proof λk=>((c (b (r (u k)))).mono v.fine).seg)).app ?_
 refine plot_fun λW t _ hj => ?_
 have hv:=ZSeg.whplotval (legal_auto 0 W) (hd.reindex t) hj
 exact ((((v.legal_gate W).app (((hn.reindex r).reindex u).reindex t)).app
  (hi.reindex t)).app hv).app (((hz.reindex u).reindex t).app hj)
lemma formLegal {z:ZSeg 0 N->V.Sector} (lz:Legal z) (n i) :
  Legal (λj=>v.gate n i (ZSeg.val j) (z j)) :=
 legal_fun λQ _ hj=>((((v.legal_gate Q).app (legal_auto n Q)).app
  (legal_auto i Q)).app (ZSeg.legal_val.map hj)).app (lz.map hj)
lemma ready_gate {n} (p:0<=n) (j a):v.Ready n (λi=>v.gate n i j a) where
 leg:=legal_fun λQ _ hi=>((((v.legal_gate Q).app (legal_auto n Q)).app hi).app
   (legal_auto j Q)).app (legal_auto a Q)
 below lo:=ite_eq_left lo
 above hi:=by rw [gate,ite_eq_right (not_le_of_gt (p.trans_lt hi)),ite_eq_right
   (λh=>not_le_of_gt hi (h.1.trans h.2))]
 anti i k e:=by
   simp only [gate]
   by_cases lo:i<=0
   · rw [ite_eq_left lo];split;exact le_rfl;split
     · exact sup_le inf_le_right v.ord
     · exact v.ord
   rw [ite_eq_right lo,ite_eq_right (λh=>lo (e.trans h))]
   split
   · next h=>rw [ite_eq_left ⟨e.trans h.1,h.2⟩]
   · split;exact le_sup_right;exact le_rfl
lemma le_form (n z i j) :
  v.gate n i (ZSeg.val j) (z j)<=v.form cap n z i:=by
 have:=(cap.mono v.fine).seg
 exact Sector.le_join (λk=>v.gate n i (ZSeg.val k) (z k)) j
lemma ready_form {n} (p:0<=n) {z} (lz:Legal z):v.Ready n (v.form cap n z):=by
 have:=(cap.mono v.fine).seg
 let j:=ZSeg.mk 0 le_rfl cap.nn
 unfold form
 exact {
  leg:=λQ=>((((v.legal_form Q).app (legal_auto N Q)).app (plot_proof λ _=>cap)).app
   (legal_auto n Q)).app (lz Q)
  anti _ _ e:=Sector.join_le (λk=>le_trans ((v.ready_gate p _ _).anti e)
   (v.le_form cap n z _ k)) (v.formLegal lz n _)
  below lo:=le_antisymm (Sector.join_le (λ _=>((v.ready_gate p _ _).below lo).le) (v.formLegal lz n _))
   (le_trans ((v.ready_gate p _ _).below lo).ge (v.le_form cap n z _ j))
  above hi:=le_antisymm (Sector.join_le (λ _=>((v.ready_gate p _ _).above hi).le) (v.formLegal lz n _))
   (le_trans ((v.ready_gate p _ _).above hi).ge (v.le_form cap n z _ j))
 }
variable {v} {n:(fixed ℤ)} {x:(fixed ℤ)->V.Sector}
lemma gate_of {a:V.Sector} (l:v.south<=a) (u:a<=v.north) (i j) (p:0 < i) :
  v.gate n i j a=if i<=j/\j<=n then a else v.south:=by
 rw [gate,ite_eq_right (not_le.mpr p),inf_eq_left.mpr u,sup_eq_left.mpr l]
lemma Ready.form_eq (r:v.Ready n x) (p:0<=n) (s:n<=N) :
   v.form cap n (λj=>x (ZSeg.val j))=x:=by
 have lx:Legal x:=r.leg
 have:=(cap.mono v.fine).seg
 have lz:Legal (λj:ZSeg 0 N=>x (ZSeg.val j)) :=
   legal_fun λ _ _ hj=>lx.map (ZSeg.legal_val.map hj)
 have h:=v.ready_form cap p lz
 funext i
 rcases le_or_gt i 0 with lo|lo
 · rw [h.below lo,r.below lo]
 rcases lt_or_ge n i with hi|hi
 · rw [h.above hi,r.above hi]
 apply le_antisymm
 · refine Sector.join_le ?_ (v.formLegal lz n i)
   intro j
   rw [gate_of (r.lower _) (r.upper _) _ _ lo]
   split
   · next e=>exact r.anti e.1
   · exact r.lower i
 · apply le_trans _ (v.le_form cap _ _ _ (ZSeg.mk i lo.le (hi.trans s)))
   rw [ZSeg.val_mk,gate_of (r.lower _) (r.upper _) _ _ lo,ite_eq_left ⟨le_rfl,hi⟩]
lemma tight_gate {a:V.Sector} (t:v.Tight a) (n i j):v.Tight (v.gate n i j a):=by
 unfold gate
 split
 · exact v.tight_north
 split
 · exact v.tight_sup (v.tight_inf t v.tight_north) v.tight_south
 · exact v.tight_south
end OAI.NumberTheory.RankCircuits.XTR.Vertical
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open OAI.NumberTheory.RankCircuits.NSA
namespace OAI.NumberTheory.RankCircuits.XTR.Vertical
open NSA Growth HX HX.Obj
variable {G H D:Scale} {κ:HX.Sig G} {C:HX G κ} {κ₂:HX.Sig H} {E:HX H κ₂}
variable {V:E.Obj} {O:C.Obj} (v:Vertical D V O)
variable {m n:(fixed ℤ)} (mx:FitsZ G m)
def weave (x y:(fixed ℤ)->V.Sector) (j k:(fixed ℤ)):V.Sector :=
 letI:=(mx.mono v.fine).seg
 Sector.join λi:ZSeg 0 m =>
  x (min (ZSeg.val i) j)⊓y (k - min (ZSeg.val i) j)
abbrev merge (x y:(fixed ℤ)->V.Sector):=v.weave mx x y m
lemma legal_weave:Legal (@weave G H D κ C κ₂ E V O v):=by
 refine legal_fun λ _ m hm=>plot_fun λ _ a c _=>plot_fun λ _ b _ hx =>
  plot_fun λ _ u _ hy=>plot_fun λ _ r _ hj=>plot_fun λQ w _ hk => ?_
 have hd:=((((hm.reindex a).reindex b).reindex u).reindex r).reindex w
 unfold weave
 refine ((((Sector.legal_join Q).app (legal_auto V Q)).app (Transfer.Prog.plot_readType Wh2 whseg
  (ZSeg.whplot (legal_auto 0 Q) hd))).app
  (plot_proof λk=>((c (b (u (r (w k))))).mono v.fine).seg)).app ?_
 refine plot_fun λW t _ hi => ?_
 have hz:=ZSeg.whplotval (legal_auto 0 W) (hd.reindex t) hi
 have hl:=Lift.plot_map₂ (λa b:ℤ=>min a b) hz ((hj.reindex w).reindex t)
 exact (((Sector.legal_inf W).app (legal_auto V W)).app
  (((((hx.reindex u).reindex r).reindex w).reindex t).app hl)).app
  ((((hy.reindex r).reindex w).reindex t).app
   (Lift.plot_map₂ (λa b:ℤ=>a-b) (hk.reindex t) hl))
lemma legal_merge:Legal (@merge G H D κ C κ₂ E V O v):=by unfold merge;exact λI=>plot_fun λJ r x a=>plot_fun λJ_1 r x_1 a_1=>plot_fun λJ_2 r_1 x_2 a_2=>plot_fun λJ_3 r_2 x_3 a_3=>Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_weave v J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (plot_proof λi=>x_1 (ieval r_1 (ieval r_2 i)))) (Plot.app (Plot.asLegal a_2 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))) a_3) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))
variable {v} {x y:(fixed ℤ)->V.Sector}
variable (hx:v.Ready m x) (hy:v.Ready n y)
variable {j:(fixed ℤ)} (j0:0<=j) (jm:j <= m)
include hx hy j0 jm
lemma weave_le {k} {w} :
   v.weave mx x y j k<=w ↔ ∀ i,0 <= i->i<=j->x i⊓y (k-i)<=w:=by
 have lx:Legal x:=hx.leg;have ly:=hy.leg
 have:=(mx.mono v.fine).seg
 unfold weave;rw [Sector.join_le_iff (lx:=by
   refine legal_fun λQ _ hi => ?_
   have hl:=Lift.plot_map₂ (λa b:ℤ=>min a b) (ZSeg.legal_val.map hi) (legal_auto j Q)
   exact (((Sector.legal_inf Q).app (legal_auto V Q)).app (lx.map hl)).app
    (ly.map (Lift.plot_map₂ (λa b:ℤ=>a-b) (legal_auto k Q) hl)))]
 constructor
 · intro h i lo hi
   simpa [min_eq_left hi] using h (ZSeg.mk i lo (hi.trans jm))
 · intro h i
   exact h _ (le_min (ZSeg.lo i) j0) (min_le_right ..)
lemma le_weave (k i) (l:0 <= i) (h:i<=j):x i⊓y (k-i)<=v.weave mx x y j k :=
 (weave_le mx hx hy j0 jm).mp le_rfl _ l h
lemma weave_lower (k):y k<=v.weave mx x y j k:=by
 simpa [hx.below le_rfl,inf_eq_right.mpr (hy.upper k)]
  using le_weave mx hx hy j0 jm k 0 le_rfl j0
lemma weave_upper (k):v.weave mx x y j k<=y (k-j) :=
 (weave_le mx hx hy j0 jm).mpr λ _ _ h=>inf_le_right.trans (hy.anti (by linarith))
lemma ready_weave:v.Ready (j+n) (v.weave mx x y j) where
 leg:=by have lx:Legal x:=hx.leg;have ly:Legal y:=hy.leg;exact λI=>Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_weave v I) (legal_auto m I)) (plot_proof λi=>mx)) (lx I)) (ly I)) (legal_auto j I)
 anti k l e:=(weave_le mx hx hy j0 jm).mpr λi a b =>
  (inf_le_inf le_rfl (hy.anti (sub_le_sub_right e i))).trans
   (le_weave mx hx hy j0 jm k i a b)
 below h:=le_antisymm ((weave_upper mx hx hy j0 jm _).trans (hy.upper _))
  ((hy.below h).symm.trans_le (weave_lower mx hx hy j0 jm _))
 above h:=le_antisymm
  ((weave_upper mx hx hy j0 jm _).trans_eq (hy.above (by linarith)))
  ((hy.lower _).trans (weave_lower mx hx hy j0 jm _))
omit j0 jm in
lemma ready_merge:v.Ready (m+n) (v.merge mx x y) :=
 ready_weave mx hx hy mx.nn le_rfl
omit j0 jm in
lemma weave_zero:v.weave mx x y 0=y:=by
 funext k
 exact le_antisymm (by simpa using weave_upper mx hx hy le_rfl mx.nn k)
   (weave_lower mx hx hy le_rfl mx.nn k)
omit jm in
lemma weave_step (s:j+1 <= m) (k) :
   let w:=v.weave mx x y
   let c:=λt=>x (j+1)⊓y (t-(j+1))
   w j k⊔c k=w (j+1) k/\w j k⊓c k=c (k+1):=by
 dsimp
 have b:j<=j+1:=by linarith
 have t:=j0.trans b
 have a:=b.trans s
 constructor
 · apply le_antisymm
   · exact sup_le ((weave_le mx hx hy j0 a).mpr λi l h =>
      le_weave mx hx hy t s k i l (h.trans b))
      (le_weave mx hx hy t s k _ t le_rfl)
   · refine (weave_le mx hx hy t s).mpr λi l h => ?_
     rcases lt_or_eq_of_le h with g|rfl
     · exact (le_weave mx hx hy j0 a k i l (by (revert g;refine (ask (ad (ad start i) j) _).use ?_;rintro ⟨⟨_,i⟩,j⟩ g);omega)).trans le_sup_left
     · exact le_sup_right
 · rw [show k+1-(j+1)=k-j by ring]
   exact le_antisymm (le_inf (inf_le_right.trans inf_le_left)
     (inf_le_left.trans (weave_upper mx hx hy j0 a k)))
     (le_inf ((inf_le_inf (hx.anti b) le_rfl).trans
      (le_weave mx hx hy j0 a k j j0 le_rfl))
      (inf_le_inf le_rfl (hy.anti (by linarith))))
end OAI.NumberTheory.RankCircuits.XTR.Vertical
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA
open Pin21
open OAI.NumberTheory.RankCircuits.Growth
namespace OAI.NumberTheory.RankCircuits.XTR.Vertical
open NSA Growth HX HX.Obj
variable {G H D:Scale} {κ:HX.Sig G} {C:HX G κ} {κ₂:HX.Sig H} {E:HX H κ₂}
variable {V:E.Obj} {O:C.Obj} (v:Vertical D V O)
structure Reads (x:(fixed ℤ)->V.Sector) (n a:(fixed ℤ)) (X:O.Flag):Prop where
 ready:v.Ready n x
 clean:v.clean x
 box:X.ZOn a (a+n)
 cut (i):v.pass (x i)=X.cut (a+i:(fixed ℤ))
variable {v} {m n a b:(fixed ℤ)} {X Y:O.Flag}
variable {x y:(fixed ℤ)->V.Sector}
lemma Reads.unique (r:v.Reads x m a X) (s:v.Reads x n a Y):X=Y :=
 r.box.integral.ext s.box.integral λt=>by
  simpa using (r.cut (t-a)).symm.trans (s.cut (t-a))
namespace Ready
variable (h:v.Ready n x) (cx:v.clean x)
include h cx
lemma pass_steps:Flag.StepCuts (λi=>v.send _ (cx (i-a))) a (a+n) where
 anti _ _ e:=v.pass_mono (cx _) (cx _) (h.anti (by linarith))
 full:=by rw [send,h.below (by linarith),v.pass_north]
 empty _ e:=by rw [send,h.above (by linarith),v.pass_south]
def decode (mn:FitsZ G n) (a:(fixed ℤ)) (ma:G.Mod a):O.Flag :=
 (h.pass_steps (a:=a) cx).flag (by linarith [mn.nn]) ma
   (by rw [hintCast_add];exact ma.add mn.mod)
   (legal_fun λQ _ hi=>((v.legal_send Q).app
    (h.leg.map (Lift.plot_map₂ (λx y:ℤ=>x-y) hi (legal_auto a Q)))).app (plot_proof _))
omit h cx in
set_option synthInstance.maxSize 2048 in
lemma legal_decode:Legal (@decode G H D κ C κ₂ E V O v):=by
 refine legal_fun λ _ _ hn=>plot_fun λ _ u _ hx =>
  plot_fun λ _ r _ _=>plot_fun λ _ s _ _=>plot_fun λ _ t _ _ =>
  plot_fun λ _ b _ ha=>plot_fun λQ e _ _ => ?_
 have n₀:=(((((hn.reindex u).reindex r).reindex s).reindex t).reindex b).reindex e
 have x₀:=((((hx.reindex r).reindex s).reindex t).reindex b).reindex e
 have a₀:=ha.reindex e
 unfold decode
 refine (((((((((Flag.StepCuts.legal_flag Q).app (legal_auto O Q)).app a₀).app
  (Lift.plot_map₂ (λa b:ℤ=>a+b) a₀ n₀)).app ?_).app (plot_proof _)).app
   (plot_proof _)).app (plot_proof _)).app (plot_proof _)).app (plot_proof _)
 refine plot_fun λU w _ hi => ?_
 exact ((v.legal_send U).app ((x₀.reindex w).app
  (Lift.plot_map₂ (λx y:ℤ=>x-y) hi (a₀.reindex w)))).app (plot_proof _)
lemma reads (mn:FitsZ G n) (a:(fixed ℤ)) (ma:G.Mod a) :
  v.Reads x n a (h.decode cx mn a ma) where
 ready:=h
 clean:=cx
 box:=Flag.StepCuts.zOn _
 cut i:=by rw [decode,Flag.StepCuts.cut_int,send,add_sub_cancel_left]
end Ready
lemma reads_nil (v:Vertical D V O):v.Reads v.nil 0 0 0 where
 ready:=v.ready_nil
 clean:=v.clean_nil
 box:=by rw [add_zero];exact Flag.zOn_zero
 cut i:=by
  have ei:(i:(fixed ℝ))<=0↔i<=0:=by rw [←hintCast_zero,hintCast_le]
  simp only [nil,Flag.cut_zero,ei]
  split <;> simp_all
lemma Reads.merge (r:v.Reads x m a X) (s:v.Reads y n b Y) (mx:FitsZ G m) :
   v.Reads (v.merge mx x y) (m+n) (a+b) (X+Y):=by
 have lx:Legal x:=r.ready.leg;have ly:Legal y:=s.ready.leg
 have:=mx.seg
 have:=(mx.mono v.fine).seg
 have:=mx.ne
 have leg (k:fixed ℤ):Legal (λj:ZSeg 0 m =>
     x (min (ZSeg.val j) m)⊓y (k-min (ZSeg.val j) m)):=by
   refine legal_fun λQ _ hj => ?_
   have hl:=Lift.plot_map₂ (λa b:ℤ=>min a b) (ZSeg.legal_val.map hj) (legal_auto m Q)
   exact (((Sector.legal_inf Q).app (legal_auto V Q)).app (lx.map hl)).app
     (ly.map (Lift.plot_map₂ (λa b:ℤ=>a-b) (legal_auto k Q) hl))
 have c:v.clean (v.merge mx x y):=λk =>
   v.tight_join (leg k) (λ _=>v.tight_inf (r.clean _) (s.clean _))
 refine ⟨ready_merge mx r.ready s.ready,c,?_,λk=>le_antisymm ?_ ?_⟩
 · rw [show a+b+(m+n)=(a+m)+(b+n) by ring]
   exact r.box.add s.box
 · refine v.pass_join_le (leg k) (λi=>v.tight_inf (r.clean _) (s.clean _)) ?_
   intro i
   rw [v.pass_inf (r.clean _) (s.clean _),r.cut,s.cut]
   exact Flag.le_cut_add (by rw [←hintCast_add];apply le_of_eq;congr 1;ring)
 · have seg:G.Small (ZSeg a (a+m)):=by
     refine ⟨inferInstance,?_⟩
     rw [ZSeg.card,hintCast_add,show (a:(fixed ℝ))+m+1-a=(m:(fixed ℝ))+1 by ring]
     exact (mx.mod.add G.mod_one).max G.mod_zero
   rw [r.box.add_cut (by linarith [mx.nn])]
   refine Sub.join_le ?_ ?_
   swap
   · refine legal_fun λQ _ hj => ?_
     have hi:=ZSeg.legal_val.map hj
     have hi':=Lift.plot_map₂ (λx y:ℤ=>x-y) (legal_auto (a+b+k) Q) hi
     have t:=Flag.legal_cut.map (legal_auto O Q)
     exact ((Sub.legal_inf.map (legal_auto O Q)).app
       ((t.app (legal_auto X Q)).app (Lift.plot_map (λz:ℤ=>(z:ℝ)) hi))).app
       ((t.app (legal_auto Y Q)).app (Lift.plot_map (λz:ℤ=>(z:ℝ)) hi'))
   intro i
   let j:=ZSeg.val i - a
   rw [show ZSeg.val i=a+j by unfold j;ring,
       show a+b+k-(a+j)=b+(k-j) by ring, <-r.cut,←s.cut,
       <- v.pass_inf (r.clean _) (s.clean _)]
   apply v.pass_mono (v.tight_inf (r.clean _) (s.clean _)) (c k)
   exact le_weave mx r.ready s.ready mx.nn le_rfl k j
     (sub_nonneg.mpr (ZSeg.lo i)) (by unfold j;linarith [ZSeg.hi i])
end OAI.NumberTheory.RankCircuits.XTR.Vertical
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA
open Pin21
namespace OAI.NumberTheory.RankCircuits.XTR.Vertical
open NSA Growth HX HX.Obj
variable {G H D:Scale} {κ:HX.Sig G} {C:HX G κ} {κ₂:HX.Sig H} {E:HX H κ₂}
variable {V:E.Obj} {O:C.Obj} (v:Vertical D V O)
variable {N:(fixed ℤ)} (cap:FitsZ G N)
variable {I P:NSA.Obj.{0}}
def fetch (n:(fixed ℤ)) (w:(ProdObj I (ZSeg 0 N))->V.Sector) (i:I) :=
 v.form cap n (λj=>w (ipair i j))
set_option synthInstance.maxSize 2048 in
lemma legal_fetch:Legal (@fetch G H D κ C κ₂ E V O v):=by unfold fetch;exact λI=>plot_fun λJ r x a=>plot_fun λJ_1 r x_1 a=>plot_fun λJ_2 r_1 x_2 a=>plot_fun λJ_3 r_2 x_3 a=>plot_fun λJ_4 r_3 x_4 a=>plot_fun λJ_5 r_4 x_5 a=>Plot.app (Plot.app (Plot.app (Plot.app (legal_form v J_5) (Plot.app (Plot.asLegal ‹Plot x› J_5) (Plot.app (legal_ieval_const r J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))))) (plot_proof λi=>x_1 (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 i)))))) (Plot.app (Plot.asLegal ‹Plot x_3› J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))) (plot_fun λJ_6 r_5 x_6 a=>Plot.app (Plot.app (Plot.asLegal ‹Plot x_4› J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6)))) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (legal_auto Transfer.Prog.empty J_6) (Plot.app (Plot.asLegal ‹Plot x_2› J_6) (Plot.app (legal_ieval_const r_2 J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6))))))) (Transfer.Prog.plot_readType _ _ (Transfer.Prog.plot_push _ _ (legal_auto (Transfer.Prog.push PUnit.{1} (λρ=>ℤ) (fixed ℤ) Transfer.Prog.empty 0) J_6) (Plot.app (Plot.asLegal ‹Plot x› J_6) (Plot.app (legal_ieval_const r J_6) (Plot.app (legal_ieval_const r_1 J_6) (Plot.app (legal_ieval_const r_2 J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6))))))))))) (Plot.app (Plot.asLegal ‹Plot x_5› J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6)))) ‹Plot x_6›)))
lemma fetch_braid {n:P->(fixed ℤ)} {r:P->I} {k:P->(fixed ℤ)}
   (ln:Legal n) (lr:Legal r) (lk:Legal k) :
   Braid (λp w=>v.fetch cap (n p) w (r p) (k p)):=by
 have:=(cap.mono v.fine).seg
 unfold fetch form gate
 apply Braid.join
 refine .ite (.const (legalK _)) (.ite ?_ (.const (legalK _)) ?_) ?_
 · exact .sup (.inf (.read (legal_fun λQ _ h =>
    (legal_ipair.map (lr.map (legal_ifst.map h))).app (legal_isnd.map h))) (.const (legalK _))) (.const (legalK _))
 · refine legal_fun λ _ _ h => ?_
   have hi:=ZSeg.legal_val.map (legal_isnd.map h)
   exact (legal_and.map (legal_truth.map (Lift.plot_map₂ (λx y:ℤ=>x<=y)
    (lk.map (legal_ifst.map h)) hi))).app
    (legal_truth.map (Lift.plot_map₂ (λx y:ℤ=>x<=y) hi (ln.map (legal_ifst.map h))))
 · exact legal_fun λQ _ h=>legal_truth.map (Lift.plot_map₂ (λx y:ℤ=>x<=y)
    (lk.map (legal_ifst.map h)) (legal_auto 0 Q))
lemma execute [Testable I] {d len:(fixed ℕ)} (h:V.IDC d) (ld:len<=d)
   (n:(fixed ℕ)->(fixed ℤ)) (ln:Legal n) (range:∀ t,0<=n t/\n t<=N)
   {x:I->(fixed ℤ)->V.Sector} (lx:Legal x) (rx:∀ i,v.Ready (n 0) (x i))
   (f:(fixed ℕ)->I->(I->(fixed ℤ)->V.Sector)->(fixed ℤ)->V.Sector)
   (prog:Braid (λp w=>f (ifst p) (ifst (isnd p)) (v.fetch cap (n (ifst p)) w)
    (ZSeg.val (a:=0) (b:=N) (isnd (isnd p)))))
   (rf:∀ t<len, ∀ i z,(∀ j,v.Ready (n t) (z j))->v.Ready (n (t+1)) (f t i z)) :
   ∃ y:(fixed ℕ)->I->(fixed ℤ)->V.Sector,Legal y/\(∀ t i,v.Ready (n t) (y t i)) ∧
    y 0=x /\ ∀ t<len, ∀ i,y (t+1) i=f t i (y t):=by
 have:=cap.seg
 have:=Scale.Small.testable G (ZSeg 0 N)
 obtain ⟨w,lw,w0,s⟩:=h.braid (x:=λp:(ProdObj I (ZSeg 0 N))=>x (ifst p) (ZSeg.val (isnd p)))
   (legal_fun λ _ _ hp=>(lx.map (legal_ifst.map hp)).app (ZSeg.legal_val.map (legal_isnd.map hp)))
   (λt p a=>f t (ifst p) (v.fetch cap (n t) a) (ZSeg.val (isnd p))) prog
 let y t:=v.fetch cap (n t) (w t)
 have r t i:v.Ready (n t) (y t i):=v.ready_form cap (range t).1
   (legal_fun λQ _ hj=>(lw.app (legal_auto t)).map
    (((legal_ipair Q).app (legal_auto i Q)).app hj))
 have ly:Legal y:=legal_fun λQ _ ht =>
   (((((v.legal_fetch Q).app (legal_auto N Q)).app (plot_proof λ _=>cap)).app
    (legal_auto I Q)).app (ln.map ht)).app (lw.map ht)
 refine ⟨y,ly,r, ?_,λt k i => ?_⟩
 · funext i
   simpa [y,fetch,w0] using (rx i).form_eq cap (range 0).1 (range 0).2
 · simpa [y,fetch,s t (k.trans_le ld)] using
    (rf t k i _ (r t)).form_eq cap (range _).1 (range _).2
end OAI.NumberTheory.RankCircuits.XTR.Vertical
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.Growth
namespace OAI.NumberTheory.RankCircuits.XTR.Vertical
open NSA Growth HX HX.Obj
variable {G H D:Scale} {κ:HX.Sig G} {C:HX G κ} {κ₂:HX.Sig H} {E:HX H κ₂}
variable {V:E.Obj} {O:C.Obj} (v:Vertical D V O)
variable {v} {N m n:(fixed ℤ)} (cap:FitsZ G N) (mx:FitsZ G m)
variable {x y:(fixed ℤ)->V.Sector}
variable (hx:v.Ready m x) (hy:v.Ready n y)
variable (pn:0<=n) (size:m+n<=N)
include hx hy pn size
private lemma bill_weave {j} (l:0<=j) (jm:j < m) :
  (AlmostLE (H.res G.v) (v.bill cap (v.weave mx x y (j+1)) (j+1+n)) (v.bill cap (v.weave mx x y j) (j+n)+v.toll (x (j+1)))):=by
 have lx:Legal x:=hx.leg;have ly:Legal y:=hy.leg
 let a:=v.weave mx x y j
 let b:=v.weave mx x y (j+1)
 have la:Legal a:=by exact λI=>Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_weave v I) (legal_auto m I)) (plot_proof λi=>mx)) (lx I)) (ly I)) (legal_auto j I)
 have lb:Legal b:=by exact λI=>Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_weave v I) (legal_auto m I)) (plot_proof λi=>mx)) (lx I)) (ly I)) (legal_auto (j+1) I)
 let c k:=x (j+1)⊓y (k-(j+1))
 have lc:Legal c:=legal_fun λQ _ hi =>
  (((Sector.legal_inf Q).app (legal_auto V Q)).app (legal_auto (x (j+1)) Q)).app
    (ly.map (Lift.plot_map₂ (λa b:ℤ=>a-b) hi (legal_auto (j+1) Q)))
 let k:=j+1+n
 have succ:j+1 <= m:=by (revert jm;refine (ask (ad (ad start j) m) _).use ?_;rintro ⟨⟨_,j⟩,m⟩ jm);change j<(m:ℤ) at jm;change j+1<=(m:ℤ);exact Int.add_one_le_of_lt jm
 have sk:k<=N:=by unfold k;linarith
 have mk:=cap.subsize (show 0<=k by unfold k;linarith) sk
 have e:=descendZ v.fine mk
  (λt=>v.bill cap b t - v.bill cap a t+v.toll (c (t+1))) (by
    intro t p g
    rw [v.bill_step cap lb p (g.trans_le sk),v.bill_step cap la p (g.trans_le sk)]
    obtain ⟨u,r⟩:=weave_step mx hx hy l succ (t+1)
    change a (t+1)⊔c (t+1)=b (t+1) at u
    change a (t+1)⊓c (t+1)=c (t+1+1) at r
    rw [←u,←r]
    (apply AlmostLE.balance (toll_comp v (a (t+1)) (c (t+1)));linarith only []))
  (legal_fun λQ _ hi =>
    have bt:=((v.legal_bill Q).app (legal_auto N Q)).app (plot_proof λ _=>cap)
    (Scale.legal_add.map ((Scale.legal_sub.map ((bt.app (lb Q)).app hi)).app
     ((bt.app (la Q)).app hi))).app (v.legal_toll.map
     (lc.map (Lift.plot_map₂ (λu w:ℤ=>u+w) hi (legal_auto 1 Q)))))
 have c0:c (0+1)=x (j+1):=by
  unfold c;rw [hy.below (by linarith),inf_eq_left.mpr (hx.upper _)]
 rw [c0,v.bill_zero cap lb,v.bill_zero cap la] at e
 have tail:v.bill cap a k=v.bill cap a (j+n)+v.toll v.south:=by
  have s:j+n<N:=by linarith
  have ra:v.Ready (j+n) a:=ready_weave mx hx hy l jm.le
  rw [show k=j+n+1 by unfold k;ring,v.bill_step cap la (add_nonneg l pn) s,
    ra.above (by linarith)]
 rw [tail] at e
 change (AlmostLE _ (v.bill cap b k) (v.bill cap a _+_))
 (apply AlmostLE.absorb (toll_tight v (tight_south v)) e;linarith only [toll_nonneg v (c (k+1))])
lemma bill_merge :
  (AlmostLE (H.res G.v) (v.bill cap (v.merge mx x y) (m+n)) (v.bill cap x m+v.bill cap y n)):=by
 have lx:Legal x:=hx.leg;have ly:Legal y:=hy.leg
 have e:=descendZ v.fine mx
  (λj=>v.bill cap (v.weave mx x y j) (j+n) - v.bill cap x j) (by
   intro j lo hi
   rw [v.bill_step cap lx lo (by linarith)]
   (apply AlmostLE.balance (bill_weave cap mx hx hy pn size lo hi);linarith only []))
  (legal_fun λQ _ hi =>
   have bt:=((v.legal_bill Q).app (legal_auto N Q)).app (plot_proof λ _=>cap)
   have ct:=(((((v.legal_weave Q).app (legal_auto m Q)).app
    (plot_proof λ _=>mx)).app (lx Q)).app (ly Q)).app hi
   (Scale.legal_sub.map ((bt.app ct).app (Lift.plot_map₂
    (λu w:ℤ=>u+w) hi (legal_auto n Q)))).app ((bt.app (lx Q)).app hi))
 rw [weave_zero mx hx hy,zero_add,v.bill_zero cap lx] at e
 unfold merge;(apply AlmostLE.balance e;linarith only [])
end OAI.NumberTheory.RankCircuits.XTR.Vertical
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA
open Pin21
namespace OAI.NumberTheory.RankCircuits.XTR.Vertical
open NSA Growth HX HX.Obj
variable {G H D:Scale} {κ:HX.Sig G} {C:HX G κ} {κ₂:HX.Sig H} {E:HX H κ₂}
variable {V:E.Obj} {O:C.Obj} (v:Vertical D V O)
variable {n a:(fixed ℤ)} (mn:FitsZ G n)
lemma form_reads {z:ZSeg 0 n->V.Sector} {X:O.Flag}
   (lz:Legal z) (tz:∀ j,v.Tight (z j)) (b:X.ZOn a (a+n))
   (e:∀ j,v.pass (z j)=X.cut (a+ZSeg.val j:(fixed ℤ))) :
   v.Reads (v.form mn n z) n a X:=by
 have:=mn.seg
 have:=(mn.mono v.fine).seg
 have:=mn.ne
 have r:=v.ready_form mn mn.nn lz
 have c:v.clean (v.form mn n z):=λi =>
   v.tight_join (v.formLegal lz n i) (λj=>tight_gate (tz j) _ _ _)
 refine ⟨r,c,b,λi => ?_⟩
 rcases le_or_gt i 0 with lo|lo
 · rw [r.below lo,v.pass_north]
   exact (b.steps.below (by linarith)).symm
 rcases lt_or_ge n i with hi|hi
 · rw [r.above hi,v.pass_south]
   exact (b.steps.empty _ (by linarith)).symm
 apply le_antisymm
 · refine v.pass_join_le (v.formLegal lz n i) (λj=>tight_gate (tz j) _ _ _) ?_
   intro j
   rw [gate_of (tz j).1 (tz j).2.1 _ _ lo]
   split
   · next h=>rw [e];exact b.steps.anti (by linarith [h.1])
   · rw [v.pass_south];exact bot_le
 · let j:=ZSeg.mk i lo.le hi
   have ji:ZSeg.val j=i:=by simp [j]
   have u:=v.le_form mn n z i j
   rw [ji,gate_of (tz j).1 (tz j).2.1 _ _ lo,ite_eq_left ⟨le_rfl,hi⟩] at u
   simpa only [e,ji] using v.pass_mono (tz j) (c i) u
include mn
lemma encode {I:NSA.Obj.{0}} [Testable I] {X:I->O.Flag}
  (l:Legal X) (h:∀ u,(X u).ZOn a (a+n)) :
  ∃ x:I->(fixed ℤ)->V.Sector,Legal x /\ ∀ u,v.Reads (x u) n a (X u):=by
 have s:=mn.seg
 have:=Scale.Small.testable G (ZSeg 0 n)
 obtain ⟨z,lz,t,e⟩:=v.onto (y:=λp:(ProdObj I (ZSeg 0 n)) =>
  (X (ifst p)).cut (a+ZSeg.val (isnd p):(fixed ℤ))) (legal_fun λQ _ hp =>
   (((Flag.legal_cut Q).app (legal_auto O Q)).app (l.map (legal_ifst.map hp))).app
    (Lift.plot_map (λj:ℤ=>(j:ℝ)) (Lift.plot_map₂ (λi j:ℤ=>i+j)
     (legal_auto a Q) (ZSeg.legal_val.map (legal_isnd.map hp)))))
 have lz':Legal (λu j=>z (ipair u j)):=legal_fun λ _ _ hu=>plot_fun λ _ r _ hj =>
  lz.map ((legal_ipair.map (hu.reindex r)).app hj)
 exact ⟨(λu=>v.form mn n (λj=>z (ipair u j))),legal_fun λQ _ hu =>
  ((((v.legal_form Q).app (legal_auto n Q)).app (plot_proof λ _=>mn)).app
   (legal_auto n Q)).app (lz'.map hu),
  λu=>v.form_reads mn (lz'.app (legal_auto u)) (λ _=>t _) (h u) (λj=>by simp [e])⟩
end OAI.NumberTheory.RankCircuits.XTR.Vertical
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.Growth
namespace OAI.NumberTheory.RankCircuits.XTR.Vertical
open NSA Growth HX HX.Obj
variable {G H D:Scale} {κ:HX.Sig G} {C:HX G κ} {κ₂:HX.Sig H} {E:HX H κ₂}
variable {V:E.Obj} {O:C.Obj} (v:Vertical D V O)
variable {I:NSA.Obj.{0}} [Testable I]
lemma accum {d len:(fixed ℕ)} (h:V.IDC d) (ld:len<=d) (ml:G.Mod len)
   {m N:(fixed ℤ)} (cap:FitsZ G N) (mx:FitsZ G m)
   (n:(fixed ℕ)->(fixed ℤ)) (ln:Legal n) (size:∀ t,0<=n t/\n t<=N)
   (n0:n 0=0) (ns:∀ t<len,n (t+1)=m+n t)
   {x:(fixed ℕ)->I->(fixed ℤ)->V.Sector} (lx:Legal x)
   (rx:∀ t i,v.Ready m (x t i)) (cx:∀ t i,v.clean (x t i)) :
   ∃ y:(fixed ℕ)->I->(fixed ℤ)->V.Sector,Legal y/\(∀ t i,v.Ready (n t) (y t i)) ∧
    (∀ t≤len, ∀ i,v.clean (y t i))/\(∀ i,y 0 i=v.nil) ∧
    ∀ t<len, ∀ i,y (t+1) i=v.merge mx (x t i) (y t i):=by
 have:=(mx.mono v.fine).seg
 obtain ⟨y,ly,ry,y0,s⟩:=v.execute cap h ld n ln size (x:=λ _:I=>v.nil)
   (legal_fun λQ _ _=>v.legal_nil Q)
   (λ _=>n0.symm ▸ v.ready_nil) (λt i z=>v.merge mx (x t i) (z i))
   (by
    unfold merge weave
    apply Braid.join
    refine .inf (.const ?_) (v.fetch_braid cap ?_ ?_ ?_)
    · refine legal_fun λQ _ hp => ?_
      have g:=legal_ifst.map hp
      have i:=legal_ifst.map (legal_isnd.map g)
      have j:=ZSeg.legal_val.map (legal_isnd.map hp)
      exact ((lx.map (legal_ifst.map g)).app i).app
       (Lift.plot_map₂ (λa b:ℤ=>min a b) j (legal_auto m Q))
    · exact legal_fun λQ _ hp=>ln.map (legal_ifst.map (legal_ifst.map hp))
    · exact legal_fun λQ _ hp=>legal_ifst.map (legal_isnd.map (legal_ifst.map hp))
    · refine legal_fun λQ _ hp => ?_
      have k:=ZSeg.legal_val.map (legal_isnd.map (legal_isnd.map (legal_ifst.map hp)))
      have j:=ZSeg.legal_val.map (legal_isnd.map hp)
      exact Lift.plot_map₂ (λa b:ℤ=>a-b) k
       (Lift.plot_map₂ (λa b:ℤ=>min a b) j (legal_auto m Q)))
   (by
    intro t k i z r
    rw [ns t k]
    exact ready_merge mx (rx t i) (r i))
 refine ⟨y,ly,ry,λt tl i => ?_,congrFun y0,s⟩
 have tc:0<=(t:(fixed ℝ))/\(t:(fixed ℝ))<=len :=
   ⟨trop_hnatCast _,hnatCast_le.mpr tl⟩
 have e:=descendNat v.fine (show G.Mod t by (exact Grow.boundedBy ml (trop_hnatCast t) tc.2))
   (λa=>v.bill cap (y a i) (n a)) (by
    intro a at'
    have k:=at'.trans_le tl
    rw [s a k,ns a k]
    have u:=bill_merge cap mx (rx a i) (ry a i) (size a).1
      (by rw [←ns a k];exact (size _).2)
    (apply AlmostLE.absorb (clean.bill (cx a i) cap (λI_1=>Plot.app (Plot.app (lx I_1) (legal_auto a I_1)) (legal_auto i I_1)) m) u;linarith only []))
   (legal_fun λQ _ ha=>((((v.legal_bill Q).app (legal_auto N Q)).app
      (plot_proof λ _=>cap)).app ((ly.map ha).app (legal_auto i Q))).app (ln.map ha))
 rw [n0,v.bill_zero cap (ry 0 i).leg] at e
 exact (ry t i).clean_of cap (size t).2 e
end Vertical
namespace Vertical
open NSA Growth HX HX.Obj
variable {G H D:Scale} {κ:HX.Sig G} {C:HX G κ} {κ₂:HX.Sig H} {E:HX H κ₂}
variable {V:E.Obj} {O:C.Obj} (v:Vertical D V O)
variable {m:(fixed ℤ)} (mx:FitsZ G m)
def roundMerge (x y:(fixed ℤ)->V.Sector) (b k:(fixed ℤ)):=v.merge mx x y (k+k-b)
lemma legal_roundMerge:Legal (@roundMerge G H D κ C κ₂ E V O v):=by
 refine legal_fun λ _ _ hm=>plot_fun λ _ u _ hm' =>
  plot_fun λ _ r _ hx=>plot_fun λ _ t _ hy =>
  plot_fun λ _ k _ hb=>plot_fun λQ j _ hz => ?_
 exact (((((v.legal_merge Q).app
  (((((hm.reindex u).reindex r).reindex t).reindex k).reindex j)).app
  ((((hm'.reindex r).reindex t).reindex k).reindex j)).app
  (((hx.reindex t).reindex k).reindex j)).app ((hy.reindex k).reindex j)).app
  (Lift.plot_map₂ (λx y:ℤ=>x-y) (Lift.plot_map₂ (λx y:ℤ=>x+y) hz hz)
   (hb.reindex j))
variable {v} {x y:(fixed ℤ)->V.Sector} {b:(fixed ℤ)}
lemma ready_round (rx:v.Ready m x) (ry:v.Ready m y)
  (h:b=0\/b=1):v.Ready m (v.roundMerge mx x y b) where
 leg:=λQ=>(((((v.legal_roundMerge Q).app (legal_auto m Q)).app
  (plot_proof λ _=>mx)).app (rx.leg Q)).app (ry.leg Q)).app (legal_auto b Q)
 anti _ _ e:=(ready_merge mx rx ry).anti (by linarith)
 below {i} e:=(ready_merge mx rx ry).below (by rcases h with rfl|rfl <;> linarith)
 above {i} e:=(ready_merge mx rx ry).above (by
  revert h e;refine (ask (ad (ad (ad start m) b) i) _).use ?_
  rintro ⟨⟨⟨_,m⟩,b⟩,i⟩ h e
  change (b:ℤ)=0\/b=1 at h
  change m<(i:ℤ) at e
  change m+m<(i:ℤ)+i-b
  exact (show ∀ m i b:ℤ,b=0\/b=1->m < i->m+m < i+i-b by omega) m i b h e)
lemma bill_round (rx:v.Ready m x) (ry:v.Ready m y) (h:b=0\/b=1) :
  let cap:=mx.add mx
  (AlmostLE (H.res G.v) (v.bill cap (v.roundMerge mx x y b) m+v.bill cap (v.roundMerge mx x y (1-b)) m) (v.bill cap x m+v.bill cap y m)):=by
 have lx:Legal x:=rx.leg;have ly:Legal y:=ry.leg
 let cap:=mx.add mx
 let z:=v.merge mx x y
 let r i:=v.roundMerge mx x y i
 have lz:Legal z:=by exact λI=>Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_weave v I) (legal_auto m I)) (plot_proof λi=>mx)) (lx I)) (ly I)) (legal_auto m I)
 have lr:Legal r:=by exact λI=>plot_fun λJ r x_1 a=>Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_roundMerge v J) (legal_auto m J)) (plot_proof λi=>mx)) (lx J)) (ly J)) ‹Plot x_1›
 have e:=descendZ v.fine mx
  (λj=>v.bill cap (r b) j+v.bill cap (r (1-b)) j - v.bill cap z (j+j)) (by
   intro j l u
   have lo:0<=j+j:=add_nonneg l l
   have ju:j < m+m:=by linarith
   have hi:j+j+1 < m+m:=by (revert u;refine (ask (ad (ad start j) m) _).use ?_;rintro ⟨⟨_,j⟩,m⟩ u);omega
   rw [v.bill_step cap (lr.app (legal_auto b)) l ju,v.bill_step cap (lr.app (legal_auto (1-b))) l ju,
     show j+1+(j+1)=j+j+1+1 by ring,
     v.bill_step cap lz (by linarith) hi,v.bill_step cap lz lo (by linarith)]
   have rr i:r i (j+1)=z (j+j+1+1-i):=by
    rw [show j+j+1+1=j+1+(j+1) by ring];rfl
   rw [rr,rr]
   rcases h with rfl|rfl <;> simp only [sub_zero,sub_self,add_sub_cancel_right] <;> (apply AlmostLE.of_le;linarith only []))
  (legal_fun λQ _ hj=>((Scale.legal_sub Q).app
   (((Scale.legal_add Q).app
    (((((v.legal_bill Q).app (legal_auto _ Q)).app (plot_proof λ _=>cap)).app
     (lr.app (legal_auto b) Q)).app hj)).app
    (((((v.legal_bill Q).app (legal_auto _ Q)).app (plot_proof λ _=>cap)).app
     (lr.app (legal_auto (1-b)) Q)).app hj))).app
   (((((v.legal_bill Q).app (legal_auto _ Q)).app (plot_proof λ _=>cap)).app
    (lz Q)).app (Lift.plot_map₂ (λa b:ℤ=>a+b) hj hj)))
 rw [v.bill_zero cap (lr.app (legal_auto b)),
  v.bill_zero cap (lr.app (legal_auto (1-b))),add_zero,add_zero,v.bill_zero cap lz] at e
 change (AlmostLE _ (v.bill cap (r b) m+v.bill cap (r (1-b)) m) _)
 have u:(AlmostLE (H.res G.v) (v.bill cap z (m+m)) _):=bill_merge cap mx rx ry mx.nn le_rfl
 (apply AlmostLE.absorb e u;linarith only [])
lemma near_round {a} {X Y Z:O.Flag}
  (rx:v.Reads x m a X) (ry:v.Reads y m a Y) (h:b=0\/b=1)
  (rz:v.Reads (v.roundMerge mx x y b) m a Z) :
  Z.d (X.mid Y)<=O.dim.sqrt:=by
 let c:(fixed ℝ):=b/2
 have p:0<=c/\c<=1:=by unfold c;rcases h with rfl|rfl <;> norm_num
 have mc:G.Mod c:=by (exact Grow.of_nonneg_le p.1 p.2)
 let M:=X.mid Y
 have eq:Z=(M.shift c mc).zfloor:=by
  refine rz.box.integral.ext (Flag.integral_zfloor _) (λt => ?_)
  obtain ⟨i,rfl⟩:∃ i,t=a+i:=⟨t-a,by ring⟩
  rw [←rz.cut,roundMerge,(rx.merge ry mx).cut,Flag.cut_zfloor,hceil_coe,Flag.cut_shift]
  unfold M Flag.mid c;rw [Flag.cut_scale (by norm_num)]
  simp only [hintCast_add,hintCast_sub,hintCast_mul,hintCast_one]
  congr 1;ring
 rw [eq]
 obtain ⟨F,x,_⟩:=M.ordered_frame
 have bd i : |(x.shift c mc).zfloor.val i - x.val i| <= 1:=by
  simp
  generalize x.val i=t;generalize c=u at *
  (revert p;refine (ask (ad (ad start u) t) _).use ?_;rintro ⟨⟨_,u⟩,t⟩ p)
  apply (show ∀ u t:ℝ,0<=u/\u<=1 -> |(⌊t+u⌋:ℝ) - t| <= 1 by
   intro u t p
   rw [abs_le]
   constructor <;> linarith only [p,Int.floor_le (t+u),Int.lt_floor_add_one (t+u)]) u t p
 have e:=(x.shift c mc).zfloor.d_sq_bound x 1 G.mod_one bd
 change _<=O.dim.sqrt
 apply le_of_sq_le_sq _ (O.dim.sqrt_props.1)
 rw [O.dim.sqrt_props.2]
 exact le_trans (by simpa using e) (le_max_left ..)
end OAI.NumberTheory.RankCircuits.XTR.Vertical
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA
open Pin21
namespace OAI.NumberTheory.RankCircuits.XTR.Vertical
open NSA Growth HX HX.Obj
variable {G H D:Scale} {κ:HX.Sig G} {C:HX G κ} {κ₂:HX.Sig H} {E:HX H κ₂}
variable {V:E.Obj} {O:C.Obj} (v:Vertical D V O)
open Coins
variable {m:(fixed ℤ)} {n:(fixed ℕ)} {I:NSA.Obj.{0}}
structure Trail (mx:FitsZ G m) (a b:(fixed ℕ)->I->I) (x:I->(fixed ℤ)->V.Sector)
  (y:(fixed ℕ)->I -> Coins n->(fixed ℤ)->V.Sector):Prop where
 leg:Legal y
 ready (t i s):v.Ready m (y t i s)
 zero (i s):y 0 i s=x i
 flip (t) (k:t<=n) (i s):y t i (flip t s)=y t i s
 step (t) (k:t<n) (i s) :
  y (t+1) i s=v.roundMerge mx (y t (a t i) s) (y t (b t i) s) (bit s t)
lemma coinBitDag:Legal (λ(s:Coins n) t=>bit s t) :=
 legal_fun λ _ _ hs=>plot_fun λQ r _ ht =>
  Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _
   (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ Q) ht) (legal_auto n Q)) (hs.reindex r))
lemma coinKeepDag:Legal (λt (s:Coins n)=>keep t s) :=
 legal_fun λ _ _ ht=>plot_fun λQ r _ hs =>
  Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ Q) (ht.reindex r)) hs)
set_option maxHeartbeats 350000 in
lemma trail (mx:FitsZ G m) (h:V.IDC iterCap) (nc:n <= iterCap) [Testable I]
  {a b:(fixed ℕ)->I->I} (la:Legal a) (lb:Legal b)
  {x:I->(fixed ℤ)->V.Sector} (lx:Legal x) (rx:∀ i,v.Ready m (x i)) :
  ∃ y,v.Trail (n:=n) mx a b x y:=by
 have:=(mx.mono v.fine).seg
 have:=Coins.testable nc
 obtain ⟨w,lw,rw,w0,e⟩:=v.execute mx h nc (λ _=>m) (legalK _)
  (λ _=>⟨mx.nn,le_rfl⟩) (x:=λp:(ProdObj I (Coins n))=>x (ifst p))
  (legal_fun λ _ _ hp=>lx.map (legal_ifst.map hp)) (λ _=>rx _) (λt p z=>v.roundMerge mx
   (z (ipair (a t (ifst p)) (keep t (isnd p))))
   (z (ipair (b t (ifst p)) (keep t (isnd p)))) (bit (isnd p) t))
  (by
   unfold roundMerge merge weave
   apply Braid.join
   apply Braid.inf
   · refine v.fetch_braid mx (legalK _) ?_ ?_
     · refine legal_fun λQ _ hp => ?_
       have t:=legal_ifst.map (legal_ifst.map hp)
       have i:=legal_ifst.map (legal_isnd.map (legal_ifst.map hp))
       exact (legal_ipair.map ((la.map t).app (legal_ifst.map i))).app
        ((coinKeepDag.map t).app (legal_isnd.map i))
     · exact legal_fun λQ _ hp=>Lift.plot_map₂ (λx y:ℤ=>min x y)
        (ZSeg.legal_val.map (legal_isnd.map hp)) (legal_auto m Q)
   · refine v.fetch_braid mx (legalK _) ?_ ?_
     · refine legal_fun λQ _ hp => ?_
       have t:=legal_ifst.map (legal_ifst.map hp)
       have i:=legal_ifst.map (legal_isnd.map (legal_ifst.map hp))
       exact (legal_ipair.map ((lb.map t).app (legal_ifst.map i))).app
        ((coinKeepDag.map t).app (legal_isnd.map i))
     · refine legal_fun λQ _ hp => ?_
       have t:=legal_ifst.map (legal_ifst.map hp)
       have z:=legal_isnd.map (legal_ifst.map hp)
       have s:=legal_isnd.map (legal_ifst.map z)
       have w:=ZSeg.legal_val.map (legal_isnd.map z)
       have y:=(coinBitDag.map s).app t
       exact Lift.plot_map₂ (λx y:ℤ=>x-y)
        (Lift.plot_map₂ (λx y:ℤ=>x-y) (Lift.plot_map₂ (λx y:ℤ=>x+y) w w) y)
        (Lift.plot_map₂ (λx y:ℤ=>min x y)
         (ZSeg.legal_val.map (legal_isnd.map hp)) (legal_auto m Q)))
  (λ _ _ _ _ r=>ready_round mx (r _) (r _) (choices ..))
 refine ⟨(λt i s=>w t (ipair i (keep t s))),
  legal_fun λ _ _ ht=>plot_fun λ _ r _ hi=>plot_fun λQ u _ hs =>
   (lw.map ((ht.reindex r).reindex u)).app
     ((legal_ipair.map (hi.reindex u)).app ((coinKeepDag.map ((ht.reindex r).reindex u)).app hs)),
  λ _ _ _=>rw ..,λi s=>by simp [w0],
  λt _ i s=>by rw [keep_flip],λt k i s => ?_⟩
 simp [e t k,keep_keep,bit_keep]
end OAI.NumberTheory.RankCircuits.XTR.Vertical
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.Growth
namespace OAI.NumberTheory.RankCircuits.XTR
open NSA Growth HX HX.Obj
variable {G H D:Scale} {κ:HX.Sig G} {C:HX G κ} {κ₂:HX.Sig H} {E:HX H κ₂}
variable {V:E.Obj} {O:C.Obj} (v:Vertical D V O)
open ScaleSeq
lemma iter_mod:ledgerD.Mod iterCap:=by
 obtain ⟨hp,_,hl,eq⟩:=Slack_growth 680000000
 rw [eq] at hl
 exact (Grow.of_nonneg_le hp.le hl).trans (QS_cmp _).2
def stamp (n t:fixed ℕ):HFin (n+1):=by
 refine (im (ad (ad start n) t) _).pick ?_
 exact λu=>⟨min u.2 u.1.2,Nat.lt_succ_of_le (Nat.min_le_right ..)⟩
@[simp] theorem stamp_val (n t:(fixed ℕ)):hval (stamp n t)=min t n:=by (refine (ask (ad (ad start n) t) _).use ?_;rintro ⟨⟨_,n⟩,t⟩);rfl
lemma legal_stampDag (n:fixed ℕ):Legal (stamp n):=by
 refine legal_fun λQ _ ht => ?_
 dsimp only [stamp,im,ad,Image.pick,extend]
 exact Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ Q) ht)
set_option maxHeartbeats 420000 in
lemma Equipped.writes {P:Recipient E} (h:Equipped O P):Writes O:=by
 intro W hw I inst l r ld p mr F lF b
 obtain ⟨V,v,idc,_⟩:=h.focus hw
 have ml:G.Mod l:=by
   have:0<=(l:(fixed ℝ))/\(l:(fixed ℝ)) <= iterCap :=
     ⟨trop_hnatCast _,hnatCast_le.mpr ld⟩
   exact Scale.Mod.of_between (iter_mod.mono h.coarse) this.1 this.2
 let a (t:(fixed ℕ)):(fixed ℤ):=(min t l:(fixed ℕ))*r
 let n t:=a t+a t
 have sz (t):0<=a t/\a t<=l*r:=by
   unfold a
   exact ⟨mul_nonneg (by
     simpa only [hnatCast_zero] using (hnatCast_le (α:=ℤ)).mpr
      (show 0 <= min t l by refine (ask (ad (ad start t) l) _).use ?_;rintro ⟨⟨_,t⟩,l⟩;exact Nat.zero_le _)) p,
     mul_le_mul_of_nonneg_right (hnatCast_le.mpr (min_le_right t l)) p⟩
 have cr:FitsZ G (l*r) :=
   ⟨(sz l).1.trans (sz l).2,by rw [hintCast_mul,hintCast_hnatCast];exact ml.mul mr⟩
 have ct t:FitsZ G (a t):=cr.subsize (sz t).1 (sz t).2
 have ma t:G.Mod ((-a t:(fixed ℤ)):(fixed ℝ)):=by rw [hintCast_neg];exact (ct t).mod.neg
 have mn t:FitsZ G (n t):=(ct t).add (ct t)
 have m:FitsZ G (r+r):=FitsZ.add ⟨p,mr⟩ ⟨p,mr⟩
 have az:a 0=0:=by unfold a;(refine (ask (ad (ad start l) r) _).use ?_;rintro ⟨⟨_,l⟩,r⟩);simp
 have nz:n 0=0:=by simp [n,az]
 have step (t) (k:t<l):a (t+1)=r+a t:=by
   unfold a;rw [min_eq_left (show t+1<=l by (revert k;refine (ask (ad (ad start t) l) _).use ?_;rintro ⟨⟨_,t⟩,l⟩ k);omega),
     min_eq_left k.le,hnatCast_add,hnatCast_one];ring
 have ns (t) (k:t<l):n (t+1)=r+r+n t:=by unfold n;rw [step t k];ring
 have:=Scale.small_hFin (show G.Mod ((l+1:(fixed ℕ)):(fixed ℝ)) by
   rw [hnatCast_add,hnatCast_one];exact ml.add G.mod_one)
 have:=Scale.Small.testable G (HFin (l+1))
 obtain ⟨z,lz,rz⟩:=v.encode (a := -r) m
   (X:=λj:(ProdObj I (HFin (l+1)))=>F (ifst j) (hval (isnd j))) (legal_fun λ _ _ h=>(lF.map (legal_ifst.map h)).app (legal_hval.map (legal_isnd.map h)))
   (λj=>by rw [show -r+(r+r)=r by ring];exact b ..)
 let x t i:=z (ipair i (stamp l t))
 have la:Legal a:=legal_fun λQ _ ht=>Lift.plot_map₂ (λx y:ℤ=>x*y)
   (Lift.plot_map (λn:ℕ=>(n:ℤ)) (Lift.plot_map₂ (λx y:ℕ=>min x y) ht (legal_auto l Q)))
   (legal_auto r Q)
 have ln:Legal n:=legal_fun λQ _ ht=>Lift.plot_map₂ (λx y:ℤ=>x+y) (la.map ht) (la.map ht)
 obtain ⟨y,ly,ry,cy,y0,s⟩:=v.accum idc ld ml (cr.add cr) m n ln
   (λt=>⟨(mn t).nn,add_le_add (sz t).2 (sz t).2⟩) nz ns (x:=x)
   (legal_fun λ _ _ ht=>plot_fun λQ u _ hi=>lz.map
     ((legal_ipair.map hi).app ((legal_stampDag l).map (ht.reindex u))))
   (λ _ _=>(rz _).ready) (λ _ _=>(rz _).clean)
 let X i t:=(ry (min t l) i).decode (cy _ (min_le_right ..) i) (mn _) _ (ma (min t l))
 have read i t:v.Reads (y (min t l) i) (n (min t l)) (-a (min t l)) (X i t) :=
   (ry _ i).reads _ _ _ _
 have rd i t (k:t<=l):v.Reads (y t i) (n t) (-a t) (X i t):=by
   simpa only [min_eq_left k] using read i t
 have lX:Legal X:=by
   refine legal_fun λ _ _ hi=>plot_fun λQ u _ ht => ?_
   have hz:=Lift.plot_map₂ (λx y:ℕ=>min x y) ht (legal_auto l Q)
   exact (((((((Vertical.Ready.legal_decode (v:=v) Q).app (ln.map hz)).app
     ((ly.map hz).app (hi.reindex u))).app (plot_proof _)).app (plot_proof _)).app
     (plot_proof _)).app (Lift.plot_map (λz:ℤ => -z) (la.map hz))).app (plot_proof _)
 refine ⟨X,lX,λi t => ?_,λi => ?_,λi t k => ?_⟩
 · exact (read i t).box.mono (neg_le_neg (sz _).2)
     (by unfold n;linarith only [(sz (min t l)).2])
 · have e:=rd i 0 (by (refine (ask (ad start l) _).use ?_;rintro ⟨_,l⟩);omega)
   rw [y0,nz,az,neg_zero] at e
   exact e.unique v.reads_nil
 · have e:=rd i (t+1) (by (revert k;refine (ask (ad (ad start t) l) _).use ?_;rintro ⟨⟨_,t⟩,l⟩ k);omega)
   rw [s t k,ns t k,step t k,neg_add] at e
   have u:v.Reads (x t i) (r+r) (-r) (F i t):=by
     simpa [x,min_eq_left k.le] using rz (ipair i (stamp l t))
   exact (e.unique (u.merge (rd i t k.le) m)).trans (Flag.plus_comm ..)
end XTR
namespace XTR
open NSA Growth
variable {G H:Scale} {n:(fixed ℕ)} {I:NSA.Obj} [Testable I]
lemma stamp_test (m:G.Mod n):Testable (HFin (n+1)):=by
 have:=Scale.small_hFin (show G.Mod ((n+1:(fixed ℕ)):(fixed ℝ)) by
  rw [hnatCast_add,hnatCast_one];exact m.add G.mod_one)
 exact Scale.Small.testable G _
lemma time_max [Nonempty I] (m:G.Mod n)
  {f:(fixed ℕ)->I->H.R} (lf:Legal f) :
  ∃ i:(fixed ℕ)->I,Legal i /\ ∀ t≤n, ∀ j,f t j<=f t (i t):=by
 have:=stamp_test m
 obtain ⟨j,lj,k⟩:=Legal.choose_max (f:=λt:HFin (n+1)=>f (hval t))
  (legal_fun λ _ _ ht=>lf.map (legal_hval.map ht)) (legalK _)
 exact ⟨λt=>j (stamp n t),legal_fun λ _ _ ht=>lj.map ((legal_stampDag n).map ht),λt l i=>by
  simpa [min_eq_left l] using k (stamp n t) i⟩
lemma descend_max (gh:G<=H) (m:G.Mod n) {f:(fixed ℕ)->I->H.R}
   (h0:∀ i,(AlmostLE (H.res G.v) (f 0 i) 0))
   (step:∀ t<n, ∀ i p,(∀ j,f t j<=p)->(AlmostLE (H.res G.v) (f (t+1) i) p))
   (t) (k:t<=n) (i)
   (lf:Legal f:=by exact byPlot _) :
   (AlmostLE (H.res G.v) (f t i) 0):=by
 have:Nonempty I:=⟨i⟩
 have p:0<=(t:(fixed ℝ))/\(t:(fixed ℝ))<=n:=⟨trop_hnatCast _,hnatCast_le.mpr k⟩
 obtain ⟨x,lx,max⟩:=time_max m lf
 have e:=descendNat gh (show G.Mod t by (exact Grow.boundedBy m (trop_hnatCast t) p.2)) (λa=>f a (x a))
   (λa l=>step a (l.trans_le k) _ _ (max _ (l.le.trans k)))
   (legal_fun λQ _ ha=>(lf.map ha).app (lx.map ha))
 (apply AlmostLE.absorb (h0 (x 0)) e;linarith only [max t k i])
lemma propagate (m:G.Mod n) {f:(fixed ℕ)->I->G.R} {a r:G.R}
   (h0:∀ i,f 0 i<=a)
   (step:∀ t<n, ∀ i p,(∀ j,f t j<=p)->f (t+1) i<=p+r)
   (t) (k:t<=n) (i)
   (lf:Legal f:=by exact byPlot _) :
   f t i<=a+G.res t*r:=by
 let c (z:(fixed ℕ)):=(min z n:(fixed ℕ))
 have b z:0<=(c z:(fixed ℝ))/\(c z:(fixed ℝ))<=n :=
   ⟨trop_hnatCast _,hnatCast_le.mpr (min_le_right ..)⟩
 have cm z:G.Mod (c z):=by (exact Grow.boundedBy m (trop_hnatCast (c z)) ((b z).2))
 have lc:Legal (λz=>G.res (c z)):=Scale.legal_res_of_mod
   (legal_fun λQ _ hz=>Lift.plot_map (λz:ℕ=>(z:ℝ))
    (Lift.plot_map₂ (λx y:ℕ=>min x y) hz (legal_auto n Q))) cm
 have e:=descend_max (le_refl G) m (f:=λz j=>f z j - (a+G.res (c z)*r)) ?_ ?_ t k i
   (legal_fun λ _ _ hz=>plot_fun λQ w _ hj=>((Scale.legal_sub Q).app
    ((lf.map (hz.reindex w)).app hj)).app (((Scale.legal_add Q).app (legal_auto a Q)).app
     (((Scale.legal_mul Q).app (lc.map (hz.reindex w))).app (legal_auto r Q))))
 · rw [show c t=t from min_eq_left k] at e
   exact sub_nonpos.mp (Scale.R.le_iff.mpr ((Vertical.valResAle (le_refl G)).mp e))
 · intro j
   rw [show c 0=0 by unfold c;(refine (ask (ad start n) _).use ?_;rintro ⟨_,n⟩);simp]
   simp;(apply AlmostLE.of_le;linarith only [h0 j])
 · intro z l j p hp
   have h:=step z l j _ (λk=>sub_le_iff_le_add.mp (hp k))
   have cc:c (z+1)=c z+1:=by unfold c;(revert l;refine (ask (ad (ad start z) n) _).use ?_;rintro ⟨⟨_,z⟩,n⟩ l);exact (show ∀ z n:ℕ,z<n->min (z+1) n=min z n+1 by omega) z n l
   rw [cc,hnatCast_add,hnatCast_one,Scale.res_add (cm z) G.mod_one,Scale.res_one,add_mul,one_mul]
   (apply AlmostLE.of_le;linarith only [h])
end OAI.NumberTheory.RankCircuits.XTR
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open OAI.NumberTheory.RankCircuits.NSA
namespace OAI.NumberTheory.RankCircuits.XTR
open HX HX.Obj
open NSA Growth Tally
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} {V:C.Obj}
lemma mid_dist (X Y A B:V.Flag) :
  (X.mid Y).d (A.mid B)<=(X.d A+Y.d B)/2:=by
 rw [Flag.mid,Flag.mid,Flag.d_scale,
  show max (G.res (1/2)) 0=1/2 by
   rw [Scale.res_div G.mod_one (Grow.twoBound _) (not_not.mpr
    (Grow.of_nonneg_le zero_le_one (by norm_num))),Scale.res_one,Scale.res_ofNat]
   exact max_eq_left (by norm_num)]
 linarith only [X.d_add A Y B]
lemma d_via (X Y A B:V.Flag) :
  X.d Y<=X.d A+A.d B+Y.d B:=by
 rw [Flag.d_comm Y]
 exact (X.d_triangle B Y).trans (add_le_add (X.d_triangle A B) le_rfl)
variable {n:(fixed ℕ)} {I:NSA.Obj} [Testable I] {a b:(fixed ℕ)->I->I}
variable {S:NSA.Obj} [Testable S] [HFinite S] [Nonempty S]
private lemma avgD {f g h x y:S->G.R} (lf:Legal f) (lg:Legal g) (lh:Legal h)
  (lx:Legal x) (ly:Legal y)
  (w:∀ s,f s<=g s+h s+(x s+y s)/2) :
  ravg f<=ravg g+ravg h+(ravg x+ravg y)/2:=by
 have l:=legal_bin Scale.legal_add lg lh
 have k:=legal_bin Scale.legal_sub lf l
 have e:=ravg_mono (legal_bin Scale.legal_add k k) (legal_bin Scale.legal_add lx ly)
  (λs=>by linarith only [w s])
 rw [ravg_add k k,ravg_sub lf l,ravg_add lg lh,ravg_add lx ly] at e
 linarith only [e]
private lemma distDag {A B:S->V.Flag} (l:Legal A) (m:Legal B) :
  Legal (λs=>(A s).d (B s)) :=
 legal_fun λJ _ hs=>(((Flag.legal_d J).app (legal_auto V J)).app
  (l.map hs)).app (m.map hs)
lemma avgDag {f:(fixed ℕ)->I->S->G.R} (h:Legal f) :
  Legal (λt i=>ravg (f t i)) :=
 legal_fun λ _ _ ht=>plot_fun λQ u _ hi =>
  (((((legal_ravg Q).app (legal_auto S Q)).app (plot_proof λ _ => ‹Testable S›)).app
   (plot_proof λ _ => ‹HFinite S›)).app (plot_proof λ _ => ‹Nonempty S›)).app
   ((h.map (ht.reindex u)).app hi)
lemma consensus (mn:G.Mod n) {r:G.R} (nn:0<=r)
    (Y:(fixed ℕ)->I->S->V.Flag) (ly:Legal Y) {X:I->V.Flag}
    (y0:∀ i s,Y 0 i s=X i)
    (step:∀ t<n, ∀ i,ravg (λs =>
      (Y (t+1) i s).d ((Y t (a t i) s).mid (Y t (b t i) s)))<=r) :
    ∃ σ:(fixed ℕ)->I->S,Legal σ ∧
      (let Z:=λt i=>Y t i (σ t i)
       ∀ t<n, ∀ i,(Z (t+1) i).d ((Z t (a t i)).mid (Z t (b t i))) ≤
         (1+4*G.res n)*r):=by
  let g t i s:=ravg (λu=>(Y t i s).d (Y t i u))
  have lg:Legal g:=by exact λI_1=>plot_fun λJ r x a=>plot_fun λJ_1 r x_1 a=>plot_fun λJ_2 r_1 x_2 a=>Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_ravg J_2) (legal_auto S J_2)) (plot_proof λi => ‹Testable S›)) (plot_proof λi => ‹HFinite S›)) (plot_proof λi => ‹Nonempty (NSA.Obj.El S)›)) (plot_fun λJ_3 r_2 x_3 a=>Plot.app (Plot.app (Plot.app (Flag.legal_d J_3) (legal_auto V J_3)) (Plot.app (Plot.app (Plot.app (ly J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.app (Plot.app (ly J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) ‹Plot x_3›))
  have bound t (k:t<=n) i:ravg (g t i)<=2*G.res n*r:=by
    have e:=propagate mn (f:=λt i=>ravg (g t i)) (a:=0) (r:=2*r)
      (λi=>by simp [g,y0]) ?_ t k i (avgDag lg)
    · have:G.res t<=G.res n:=by
        have:0<=(t:(fixed ℝ))/\(t:(fixed ℝ))<=n:=⟨trop_hnatCast _,hnatCast_le.mpr k⟩
        exact (Scale.res_le_iff (Scale.Mod.of_between mn this.1 this.2) mn).mpr
          (AlmostLE.of_le this.2)
      nlinarith only [e,this,nn]
    · intro t l i p hp
      let m s:=(Y t (a t i) s).mid (Y t (b t i) s)
      let q:=ravg (λs=>(Y (t+1) i s).d (m s))
      have ly₀ (t i):=(ly.app (legal_auto t)).app (legal_auto i)
      have lM:Legal m :=
        legal_fun λJ _ hs=>(((Flag.legal_mid J).app (legal_auto V J)).app
          ((ly₀ t (a t i)).map hs)).app ((ly₀ t (b t i)).map hs)
      have ld:=distDag (ly₀ (t+1) i) lM
      have lg₀ (t i):=(lg.app (legal_auto t)).app (legal_auto i)
      calc
        _<=q+(ravg (g t (a t i))+ravg (g t (b t i)))/2+q:=by
          rw [add_right_comm q]
          have h:=avgD (lg₀ (t+1) i) ld (legalK q) (lg₀ t (a t i)) (lg₀ t (b t i))
          rw [ravg_const] at h
          apply h
          intro s
          have lv (t i):=distDag (legalK (Y t i s)) (ly₀ t i)
          have h:=avgD (lv (t+1) i) (legalK ((Y (t+1) i s).d (m s))) ld
            (lv t (a t i)) (lv t (b t i))
          rw [ravg_const] at h
          apply h
          intro u
          have t₀:=(d_via (Y (t+1) i s) (Y (t+1) i u) (m s) (m u)).trans
            (add_le_add (add_le_add le_rfl (mid_dist (Y t (a t i) s) (Y t (b t i) s)
              (Y t (a t i) u) (Y t (b t i) u))) le_rfl)
          rwa [add_right_comm _ _ ((Y (t+1) i u).d (m u))] at t₀
        _<=_:=by linarith only [hp (a t i),hp (b t i),show q<=r from step t l i]
  have:=stamp_test mn
  obtain ⟨z,lz,e⟩:=Legal.choose_min
    (f:=λp:(ProdObj (HFin (n+1)) I)=>g (hval (ifst p)) (isnd p))
    (legal_fun λ _ _ hp=>(lg.map (legal_hval.map (legal_ifst.map hp))).app
      (legal_isnd.map hp)) (legalK _)
  let σ t i:=z (ipair (stamp n t) i)
  have w t (k:t<=n) i:g t i (σ t i)<=2*G.res n*r:=by
    apply le_trans _ (bound t k i)
    rw [←ravg_const (I:=S) (g t i (σ t i))]
    refine ravg_mono (legalK _) ((lg.app (legal_auto t)).app (legal_auto i)) ?_
    intro s;simpa [σ,min_eq_left k] using e (ipair (stamp n t) i) s
  refine ⟨σ,legal_fun λ _ _ ht=>plot_fun λQ u _ hi=>lz.map
      (((legal_ipair Q).app ((legal_stampDag n).map (ht.reindex u))).app hi),?_⟩
  dsimp only
  intro t l i
  calc
    _<=g (t+1) i (σ (t+1) i)
        + ravg (λs=>(Y (t+1) i s).d ((Y t (a t i) s).mid (Y t (b t i) s)))
        + (g t (a t i) (σ t (a t i))+g t (b t i) (σ t (b t i)))/2:=by
      unfold g
      have ly₀ (t i):=(ly.app (legal_auto t)).app (legal_auto i)
      have lv (t i):=distDag (legalK (Y t i (σ t i))) (ly₀ t i)
      have lm:Legal (λs=>(Y t (a t i) s).mid (Y t (b t i) s)) :=
        legal_fun λJ _ hs=>(((Flag.legal_mid J).app (legal_auto V J)).app
          ((ly₀ t (a t i)).map hs)).app ((ly₀ t (b t i)).map hs)
      rw [←ravg_const (I:=S) ((Y (t+1) i (σ (t+1) i)).d
        ((Y t (a t i) (σ t (a t i))).mid (Y t (b t i) (σ t (b t i)))))]
      refine avgD (legalK _) (lv (t+1) i) (distDag (ly₀ (t+1) i) lm)
        (lv t (a t i)) (lv t (b t i)) ?_
      intro s
      exact (d_via _ _ _ _).trans (add_le_add le_rfl (mid_dist ..))
    _<=_:=by
      linarith only [step t l i,w (t+1) (by (revert l;refine (ask (ad (ad start t) n) _).use ?_;rintro ⟨⟨_,t⟩,n⟩ l);omega) i,
        w t l.le (a t i),w t l.le (b t i)]
end XTR
namespace XTR.Vertical
open NSA Growth HX HX.Obj
variable {G H D:Scale} {κ:HX.Sig G} {C:HX G κ} {κ₂:HX.Sig H} {E:HX H κ₂}
variable {V:E.Obj} {O:C.Obj} (v:Vertical D V O)
open Coins Tally
open OAI.NumberTheory.EllipticRank.SAM (avgAleConst avgAle scaledAle)
variable {v} {m:(fixed ℤ)} {mx:FitsZ G m} {n:(fixed ℕ)} {I:NSA.Obj.{0}} [Testable I]
variable [Testable (Coins n)]
variable {a b:(fixed ℕ)->I->I} {x:I->(fixed ℤ)->V.Sector}
variable {y:(fixed ℕ)->I -> Coins n->(fixed ℤ)->V.Sector}
lemma trail_bill (mn:G.Mod n) (h:v.Trail mx a b x y)
   (cx:∀ i,v.clean (x i)) (t) (k:t<=n) (i) :
   (AlmostLE (H.res G.v) (ravg (λs=>v.bill (mx.add mx) (y t i s) m)) 0):=by
 let cap:=mx.add mx
 let f t i s:=v.bill cap (y t i s) m
 have ly:Legal y:=h.leg
 have lf:Legal f:=by exact λI_1=>plot_fun λJ r x a=>plot_fun λJ_1 r x_1 a=>plot_fun λJ_2 r_1 x_2 a=>Plot.app (Plot.app (Plot.app (Plot.app (legal_bill v J_2) (legal_auto (m+m) J_2)) (plot_proof λi=>cap)) (Plot.app (Plot.app (Plot.app (ly J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) ‹Plot x_2›)) (legal_auto m J_2)
 have lv (t i):=(lf.app (legal_auto t)).app (legal_auto i)
 refine descend_max v.fine mn (f:=λt i=>ravg (f t i)) ?_ ?_ t k i (avgDag lf)
 · intro j;refine avgAleConst (lv 0 j) ?_;intro s
   exact clean.bill (x:=y 0 j s) (by rw [h.zero];exact cx _) _ (h.ready ..).leg _
 · intro j l u p hp
   have lc:Legal (λs:Coins n=>flip j s):=legal_fun λQ _ hs =>
     Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _
      (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ Q) (legal_auto n Q))
       (legal_auto j Q)) hs)
   have lw:Legal (λs=>f (j+1) u (flip j s)) :=
     legal_fun λ _ _ hs=>(lv (j+1) u).map (lc.map hs)
   have e:(AlmostLE (H.res G.v) (ravg (f (j+1) u)+ravg (λs=>f (j+1) u (flip j s))) (ravg (f j (a j u))+ravg (f j (b j u)))):=by
     rw [←ravg_add (lv (j+1) u) lw,←ravg_add (lv j (a j u)) (lv j (b j u))]
     refine avgAle (legal_bin Scale.legal_add (lv (j+1) u) lw)
      (legal_bin Scale.legal_add (lv j (a j u)) (lv j (b j u))) ?_
     intro s
     unfold f
     rw [h.step j l,h.step j l,h.flip j l.le,h.flip j l.le,bit_flip s l]
     exact bill_round mx (h.ready ..) (h.ready ..) (choices ..)
   rw [ravg_reindex _ lc (flip_bij j) (lv (j+1) u)] at e
   exact scaledAle (a:=1/2) e (by norm_num)
     (Grow.of_nonneg_le (by norm_num) (by norm_num))
     (by linarith only [hp (a j u),hp (b j u)])
open Classical
lemma safe (mn:G.Mod n) (h:v.Trail mx a b x y)
  (cx:∀ i,v.clean (x i)) :
  ∃ ok:(fixed ℕ)->I -> Coins n->Prop,Legal ok ∧
   (∀ t i,ravg (λs=>if ok t i s then 0 else (1:G.R))=0) ∧
   ∀ t i s,ok t i s->v.clean (y (min t n) i s):=by
 have:=stamp_test mn
 let cap:=mx.add mx
 have ly:Legal y:=h.leg
 obtain ⟨o,lo,e,r⟩:=typical (f:=λ(p:(ProdObj (HFin (n+1)) I)) s =>
  v.bill cap (y (hval (ifst p)) (isnd p) s) m)
  (legal_fun λ _ _ hp=>plot_fun λQ u _ hs =>
   have x:=((ly.map (legal_hval.map (legal_ifst.map (hp.reindex u)))).app
    (legal_isnd.map (hp.reindex u))).app hs
   ((((v.legal_bill Q).app (legal_auto (m+m) Q)).app (plot_proof λ _=>cap)).app x).app
    (legal_auto m Q))
  (λ _ _=>v.bill_nonneg cap (h.ready ..).leg m) v.fine
  (λp=>trail_bill mn h cx _ (by (refine (ask (ad (ad (ad start n) I) p) _).use ?_;rintro ⟨⟨⟨_,n⟩,I⟩,p⟩);exact Nat.le_of_lt_succ p.1.isLt) _)
 refine ⟨λt i=>o (ipair (stamp n t) i),legal_fun λ _ _ ht=>plot_fun λQ u _ hi =>
  lo.map (((legal_ipair Q).app ((legal_stampDag n).map (ht.reindex u))).app hi),
   λ _ _=>r _,λt i s k =>
  (h.ready _ i s).clean_of cap (le_add_of_nonneg_right mx.nn) ?_⟩
 simpa using e _ s k
end Vertical
namespace Vertical
open NSA Growth HX HX.Obj
variable {G H D:Scale} {κ:HX.Sig G} {C:HX G κ} {κ₂:HX.Sig H} {E:HX H κ₂}
variable {V:E.Obj} {O:C.Obj} (v:Vertical D V O)
open Coins Tally Classical
private lemma ae {S:NSA.Obj} [Testable S] [Nonempty S] [HFinite S]
  {f r:S->G.R} (lf:Legal f) (lr:Legal r) (e:ravg r=0)
  (p:∀ s,0<=r s) {c:G.R} (h:∀ s,r s<1->f s<=c) :
  ravg f<=c:=by
 obtain ⟨s,k⟩:=lf.exists_max
 let m:=max (f s - c) 0
 have m0:0 <= m:=le_max_right ..
 have t:ravg f<=c+m*ravg r:=by
  have l:=legal_bin Scale.legal_mul (legalK m) lr
  rw [←ravg_mul m lr,←ravg_const (I:=S) c,←ravg_add (legalK c) l]
  refine ravg_mono lf (legal_bin Scale.legal_add (legalK c) l) ?_
  intro j
  rcases lt_or_ge (r j) 1 with g|g
  · exact (h j g).trans (le_add_of_nonneg_right (mul_nonneg m0 (p _)))
  · exact (k j).trans (sub_le_iff_le_add'.mp ((le_max_left ..).trans
     (le_mul_of_one_le_right m0 g)))
 simpa [e] using t
variable {m o:(fixed ℤ)} {n:(fixed ℕ)} {I:NSA.Obj.{0}} [Testable I] [Testable (Coins n)]
variable {a b:(fixed ℕ)->I->I}
include v
set_option synthInstance.maxSize 2048 in
lemma ensemble (idc:V.IDC iterCap) (nc:n <= iterCap) (mn:G.Mod n)
   (mx:FitsZ G m) (mo:G.Mod o)
   (la:Legal a) (lb:Legal b) {X:I->O.Flag} (lx:Legal X)
   (bx:∀ i,(X i).ZOn o (o+m)) :
   ∃ Y:(fixed ℕ)->I -> Coins n->O.Flag,Legal Y ∧
     (∀ t i s,(Y t i s).ZOn o (o+m)) ∧
     (∀ i s,Y 0 i s=X i) ∧
     ∀ t<n, ∀ i,ravg (λs =>
      (Y (t+1) i s).d ((Y t (a t i) s).mid (Y t (b t i) s)))<=O.dim.sqrt:=by
 obtain ⟨x,l,rx⟩:=v.encode mx lx bx
 obtain ⟨y,h⟩:=v.trail mx idc nc la lb l (λi=>(rx i).ready)
 obtain ⟨ok,lo,p,c⟩:=safe mn h (λi=>(rx i).clean)
 have ly:Legal y:=h.leg
 let z t i s:=if ok t i s then y (min t n) i s else x i
 have lz:Legal z:=legal_fun λ _ _ ht=>plot_fun λ _ u _ hi=>plot_fun λQ w _ hs =>
   have t:=(ht.reindex u).reindex w
   have i:=hi.reindex w
   plot_ite (((lo.map t).app i).app hs)
     (((ly.map (Lift.plot_map₂ (λz n:ℕ=>min z n) t (legal_auto n Q))).app i).app hs)
     (l.map i)
 have rz t i s:v.Ready m (z t i s):=by
   unfold z;split;exact h.ready ..; exact (rx i).ready
 have cz t i s:v.clean (z t i s):=by
   unfold z;split
   · exact c _ _ _ ‹_›
   · exact (rx i).clean
 let Y t i s:=(rz t i s).decode (cz t i s) mx o mo
 have lY:Legal Y:=by exact λI_1=>plot_fun λJ r x a=>plot_fun λJ_1 r x_1 a=>plot_fun λJ_2 r_1 x_2 a=>Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Ready.legal_decode J_2) (legal_auto m J_2)) (Plot.app (Plot.app (Plot.app (lz J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) ‹Plot x_2›)) (plot_proof λi=>rz (x (ieval r (ieval r_1 i))) (x_1 (ieval r_1 i)) (x_2 i))) (plot_proof λi=>cz (x (ieval r (ieval r_1 i))) (x_1 (ieval r_1 i)) (x_2 i))) (plot_proof λi=>mx)) (legal_auto o J_2)) (plot_proof λi=>mo)
 have read t i s:v.Reads (z t i s) m o (Y t i s):=(rz ..).reads _ _ _ _
 have rd t (k:t<=n) i s (g:ok t i s):v.Reads (y t i s) m o (Y t i s):=by
   simpa only [z,min_eq_left k,ite_eq_left g] using read t i s
 refine ⟨Y,lY,λ _ _ _=>(read ..).box,λi s => ?_,λt k i => ?_⟩
 · have ze:z 0 i s=x i:=by simp [z,h.zero]
   exact (read ..).unique (ze.symm ▸ rx i)
 · let bad t i s:G.R:=if ok t i s then 0 else 1
   have lb':Legal bad:=by exact λI_1=>plot_fun λJ r x a=>plot_fun λJ_1 r x_1 a=>plot_fun λJ_2 r_1 x_2 a=>plot_ite (Plot.app (Plot.app (Plot.app (lo J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) ‹Plot x_2›) (legal_auto 0 J_2) (legal_auto 1 J_2)
   have bp t i s:0<=bad t i s:=by unfold bad;split;rfl;norm_num
   have lg (t i):=(lY.app (legal_auto t)).app (legal_auto i)
   have lw (t i):=(lb'.app (legal_auto t)).app (legal_auto i)
   have L:=legal_bin Scale.legal_add (lw t (a t i)) (lw t (b t i))
   have lm:Legal (λs=>(Y t (a t i) s).mid (Y t (b t i) s)) :=
     legal_fun λQ _ hs=>(((Flag.legal_mid Q).app (legal_auto O Q)).app
      ((lg t (a t i)).map hs)).app ((lg t (b t i)).map hs)
   refine ae (r:=λs=>bad t (a t i) s+bad t (b t i) s+bad (t+1) i s)
     (distDag (lg (t+1) i) lm) (legal_bin Scale.legal_add L (lw (t+1) i)) ?_
     (λs=>add_nonneg (add_nonneg (bp ..) (bp ..)) (bp ..))
     (λs g => ?_)
   · rw [ravg_add L (lw (t+1) i),ravg_add (lw t (a t i)) (lw t (b t i))]
     simp [bad,p]
   · obtain ⟨A,B,C⟩:ok t (a t i) s/\ok t (b t i) s/\ok (t+1) i s:=by
      unfold bad at g;split_ifs at g <;> norm_num at g;exact ⟨‹_›,‹_›,‹_›⟩
     exact near_round mx (rd t k.le _ s A) (rd t k.le _ s B) (choices s t)
      (h.step t k i s ▸ rd (t+1) (by (revert k;refine (ask (ad (ad start t) n) _).use ?_;rintro ⟨⟨_,t⟩,n⟩ k);exact Nat.succ_le_of_lt k) _ s C)
end OAI.NumberTheory.RankCircuits.XTR.Vertical
end
noncomputable section
open OAI.NumberTheory.RankCircuits.Growth
namespace OAI.NumberTheory.EllipticRank.Low
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
variable {G L:Scale}
namespace Tune
variable {t:Tune G L} {A B:G.R} {x y:L.R}
lemma Fix.eq (h:t.Fix A x) (k:t.Fix B y) (e:A=B):x=y:=by
 subst B;unfold Fix at *; exact Scale.R.eq_iff.mpr ((AlmostEq.symm h).trans k)
lemma Span.eq (h:t.Span A x) (k:t.Span B y) (e:A=B):x=y:=by
 subst B;unfold Span at *; exact Scale.R.eq_iff.mpr ((AlmostEq.symm h).trans k)
lemma Fix.le (h:t.Fix A x) (k:t.Fix B y) (e:A<=B):x<=y:=by
 unfold Fix at *
 exact Scale.R.le_iff.mpr ((AlmostEq.symm h).le.trans ((AlmostLE.of_le (Scale.R.val_le.mpr e)).trans (AlmostEq.le k)))
lemma Span.le (h:t.Span A x) (k:t.Span B y) (e:A<=B):x<=y :=
 Fix.le (t:=t) h k (by gcongr;exact t.pos.le)
lemma fix0 (t:Tune G L):t.Fix 0 0:=by unfold Fix;(exact AlmostEq.fromEq (Eq.refl ↑0))
lemma fix1 (t:Tune G L):t.Fix 1 1:=by unfold Fix;(exact AlmostEq.fromEq (Eq.refl ↑1))
lemma fix2 (t:Tune G L):t.Fix 2 2:=by unfold Fix;(exact AlmostEq.fromEq (Eq.refl ↑2))
lemma fix3 (t:Tune G L):t.Fix 3 3:=by unfold Fix;(exact AlmostEq.fromEq (Eq.refl ↑3))
lemma Fix.add (h:t.Fix A x) (k:t.Fix B y) :
  t.Fix (A+B) (x+y):=by
 unfold Fix at *
 exact AlmostEq.add h k
lemma Fix.sub (h:t.Fix A x) (k:t.Fix B y) :
  t.Fix (A-B) (x-y):=by
 unfold Fix at *
 exact AlmostEq.sub h k
lemma Fix.mul (h:t.Fix A x) (k:t.Fix B y) :
  t.Fix (A*B) (x*y):=by
 unfold Fix at *
 have m:L.Mod A.val:=by (exact AlmostEq.grow (AlmostEq.symm h) (Scale.R.mod x))
 have n:L.Mod B.val:=by (exact AlmostEq.grow (AlmostEq.symm k) (Scale.R.mod y))
 rw [Scale.R.val_mul]
 rw [← Scale.res_eq h, <- Scale.res_eq k, <- Scale.res_mul m n]
 exact Scale.res_approx (m.mul n)
lemma Fix.max (h:t.Fix A x) (k:t.Fix B y) :
  t.Fix (max A B) (max x y):=by
 unfold Fix at *
 exact AlmostEq.max h k
lemma Fix.min (h:t.Fix A x) (k:t.Fix B y) :
  t.Fix (min A B) (min x y):=by
 unfold Fix at *
 exact AlmostEq.min h k
lemma Fix.half (h:t.Fix A x):t.Fix (A/2) (x/2):=by
 unfold Fix at *
 rw [Scale.R.val_div,Scale.R.val_div,Scale.R.val_ofNat,Scale.R.val_ofNat];have a:=(Scale.R.mod ((2:L.R)⁻¹));rw [Scale.R.val_inv,Scale.R.val_ofNat] at a;rw [div_eq_mul_inv,div_eq_mul_inv];exact h.mul_right a
lemma Fix.times (h:t.Fix A x) (k:t.Span B y):t.Span (A*B) (x*y):=by
 rw [Span,mul_div_assoc]
 exact h.mul k
lemma fix_res (t:Tune G L) {a:(fixed ℝ)} (m:L.Mod a):t.Fix (G.res a) (L.res a):=by
 unfold Fix
 have e:AlmostEq L.v a (G.res a).val:=Scale.Tiny.mono (Scale.res_approx (m.mono t.le)) t.le
 exact e.symm.trans (Scale.res_approx m)
lemma lift_fix (t:Tune G L) (x:L.R):∃ A,t.Fix A x :=
 ⟨_,by simpa using t.fix_res (a:=x.val) (by (exact Scale.R.mod _))⟩
end Tune
end Low
end EllipticRank
end NumberTheory
end OAI
end
noncomputable section
open OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.RankCircuits.NSA.Dense
open Growth
variable {G:Scale} {n:(fixed ℕ)}
def low (i:HFin n):HFin (n+1):=(Prog.read ((ρ:(_:PUnit.{1})×ℕ)×Fin ρ.2) (λρ=>Fin (ρ.1.2+1)) (λρ=>ρ.2.castSucc) (push _ (λρ=>Fin ρ.2) _ (push _ (λρ=>ℕ) _ Prog.empty (n)) (i)) _ (zc (λw0=>(zx (n) (zs (ℕ)) (λw1 w2=>(zd (i) (rep_hfin w2) (λw3 w4 w5=>(zb (zg (zm (zm zk (w2.reidx w3)) w5) (rep_hfin (pa (w2.reidx w3) (zs (1)))))))))))))
def high (i:HFin n):HFin (n+1):=(Prog.read ((ρ:(_:PUnit.{1})×ℕ)×Fin ρ.2) (λρ=>Fin (ρ.1.2+1)) (λρ=>ρ.2.succ) (push _ (λρ=>Fin ρ.2) _ (push _ (λρ=>ℕ) _ Prog.empty (n)) (i)) _ (zc (λw0=>(zx (n) (zs (ℕ)) (λw1 w2=>(zd (i) (rep_hfin w2) (λw3 w4 w5=>(zb (zg (zm (zm zk (w2.reidx w3)) w5) (rep_hfin (pa (w2.reidx w3) (zs (1)))))))))))))
def first (n:(fixed ℕ)):HFin (n+1):=(Prog.read ((_:PUnit.{1})×ℕ) (λρ=>Fin (ρ.2+1)) (λρ=>0) (push _ (λρ=>ℕ) _ Prog.empty (n)) _ (zc (λw0=>(zx (n) (zs (ℕ)) (λw1 w2=>(zb (zg (zm zk w2) (rep_hfin (pa w2 (zs (1)))))))))))
def last (n:(fixed ℕ)):HFin (n+1):=(Prog.read ((_:PUnit.{1})×ℕ) (λρ=>Fin (ρ.2+1)) (λρ=>Fin.last ρ.2) (push _ (λρ=>ℕ) _ Prog.empty (n)) _ (zc (λw0=>(zx (n) (zs (ℕ)) (λw1 w2=>(zb (zg (zm zk w2) (rep_hfin (pa w2 (zs (1)))))))))))
@[simp] lemma low_val (i:HFin n):hval (low i)=hval i:=by (suffices q7:∀ {n:ℕ} (i:Fin n),i.castSucc.val=i.val by exact (zc (λw0=>(zx (n) (zs (ℕ)) (λw1 w2=>(zd (i) (rep_hfin w2) (λw3 w4 w5=>(zb (zf (ze (rep_hval (pa (w2.reidx w3) (zs (1))) (by exact zr (zm (zm zk (w2.reidx w3)) w5))) (rep_hval (w2.reidx w3) w5)) (λw6=>(@q7 (w1 (w3.run w6)) (w4 w6))))))))))));intro n i;rfl
@[simp] lemma high_val (i:HFin n):hval (high i)=hval i+1:=by (suffices q7:∀ {n:ℕ} (i:Fin n),i.succ.val=i.val+1 by exact (zc (λw0=>(zx (n) (zs (ℕ)) (λw1 w2=>(zd (i) (rep_hfin w2) (λw3 w4 w5=>(zb (zf (ze (rep_hval (pa (w2.reidx w3) (zs (1))) (by exact zr (zm (zm zk (w2.reidx w3)) w5))) (pa (rep_hval (w2.reidx w3) w5) (zs (1)))) (λw6=>(@q7 (w1 (w3.run w6)) (w4 w6))))))))))));intro n i;rfl
private lemma sumRep {j:Stage} {a:Sample->ℕ} (hn:Rep j n a)
  (f:HFin n->fixed ℝ) (F:∀ i,Fin (a i)->ℝ)
  (h:∀ (x:HFin n) (r:Reidx j) (y:∀ i,Fin (a (r i))),Rep r.stage x y →
   Rep r.stage (f x) (λi=>F (r i) (y i))) :
  Rep j (hsum f) (λi => ∑ k,F i k):=by
 have hi:=rep_hfin hn
 have u:Rep j (HFinset.univ (HFin n)) (λi=>(Finset.univ:Finset (Fin (a i)))):=by
  convert HFinset.rep_allS hi (instHFiniteHFin n).out (λ _=>inferInstance) using 1
  · rfl
  funext i
  exact congrArg (@Finset.univ _) (Subsingleton.elim _ _)
 have v:=rep_heval hi (HMeasure.rep_count hi u) f F h
 simp only [FMeasure.eval_count] at v
 exact v
lemma sum_first [G.Small (HFin n)] [G.Small (HFin (n+1))]
  (f:HFin (n+1)->G.R) (lf:Legal f:=by assumption) :
  Scale.sum f=f (first n)+Scale.sum (λi=>f (high i)):=by
 letI:Testable (HFin (n+1)):=Scale.Small.testable G _
 obtain ⟨g,h,rfl⟩:=lf.liftRes
 set a:=λi=>g (high i)
 have eqn:hsum g=g (first n)+hsum a:=by
  obtain ⟨j,N,hn⟩:=exists_rep_hy n
  have hc:=pa hn (zs (1))
  obtain ⟨r,U,hu⟩:=(rep_arr (rep_hfin hc) (rep_std j ℝ)).exists_rep g
  have hm:=hn.reidx r
  have hi:=(rep_hfin hc).reidx r
  have lhs:=sumRep (hc.reidx r) (λi=>g i) U
   (λ _ v _ hx=>rep_ieval (hi.reidx v) (rep_std _ ℝ) (hu.reidx v) hx)
  have x:=rep_ieval hi (rep_std _ ℝ) hu (show Rep r.stage (first n) (λj=>0) from by exact zr (zm zk hm))
  have y:=sumRep hm (λi=>g (high i)) (λj i=>U j (i.succ))
   (λ _ v _ hx=>rep_ieval (hi.reidx v) (rep_std _ ℝ) (hu.reidx v)
    (by exact zr (zm (zm zk (hm.reidx v)) hx)))
  apply (lhs.eq_iff (pa x y)).mpr
  apply Filter.Eventually.of_forall
  intro i
  exact Fin.sum_univ_succ (U i)
 have:HMeasure.SlimSupport (HMeasure.count (HFinset.univ (HFin n))):=Scale.count_slim G _
 have ha:∀ i,G.Mod (a i):=λi=>h _
 have ha':G.Mod (hsum a):=heval_mod _ (by exact (λ _=>(plot_fun (λw1 _ _ w4=>(Plot.app (legal_ieval_const g w1) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ w1) w4))))))) (λi _=>ha i)
 rw [Scale.sum_res (by exact (λw0=>(legal_ieval_const g w0))) h,Scale.sum_res (by exact (λ _=>(plot_fun (λw1 _ _ w4=>(Plot.app (legal_ieval_const g w1) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ w1) w4))))))) ha,eqn]
 exact Scale.res_add (h (first n)) ha'
lemma sum_last [G.Small (HFin n)] [G.Small (HFin (n+1))]
  (f:HFin (n+1)->G.R) (lf:Legal f:=by assumption) :
  Scale.sum f=f (last n)+Scale.sum (λi=>f (low i)):=by
 letI:Testable (HFin (n+1)):=Scale.Small.testable G _
 obtain ⟨g,h,rfl⟩:=lf.liftRes
 set a:=λi=>g (low i)
 have eqn:hsum g=g (last n)+hsum a:=by
  obtain ⟨j,N,hn⟩:=exists_rep_hy n
  have hc:=pa hn (zs (1))
  obtain ⟨r,U,hu⟩:=(rep_arr (rep_hfin hc) (rep_std j ℝ)).exists_rep g
  have hm:=hn.reidx r
  have hi:=(rep_hfin hc).reidx r
  have lhs:=sumRep (hc.reidx r) (λi=>g i) U
   (λ _ v _ hx=>rep_ieval (hi.reidx v) (rep_std _ ℝ) (hu.reidx v) hx)
  have x:=rep_ieval hi (rep_std _ ℝ) hu (show Rep r.stage (last n) (λj=>Fin.last (N (r j))) from by exact zr (zm zk hm))
  have y:=sumRep hm (λi=>g (low i)) (λj i=>U j (i.castSucc))
   (λ _ v _ hx=>rep_ieval (hi.reidx v) (rep_std _ ℝ) (hu.reidx v)
    (by exact zr (zm (zm zk (hm.reidx v)) hx)))
  apply (lhs.eq_iff (pa x y)).mpr
  apply Filter.Eventually.of_forall
  intro i
  rw [add_comm (U i _)];exact Fin.sum_univ_castSucc (U i)
 have:HMeasure.SlimSupport (HMeasure.count (HFinset.univ (HFin n))):=Scale.count_slim G _
 have ha:∀ i,G.Mod (a i):=λi=>h _
 have ha':G.Mod (hsum a):=heval_mod _ (by exact (λ _=>(plot_fun (λw1 _ _ w4=>(Plot.app (legal_ieval_const g w1) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ w1) w4))))))) (λi _=>ha i)
 rw [Scale.sum_res (by exact (λw0=>(legal_ieval_const g w0))) h,Scale.sum_res (by exact (λ _=>(plot_fun (λw1 _ _ w4=>(Plot.app (legal_ieval_const g w1) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ w1) w4))))))) ha,eqn]
 exact Scale.res_add (h (last n)) ha'
def even (i:HFin n):HFin (n*2):=(Prog.read ((ρ:(_:PUnit.{1})×ℕ)×Fin ρ.2) (λρ=>Fin (ρ.1.2*2)) (λρ=>finProdFinEquiv (ρ.2,0)) (push _ (λρ=>Fin ρ.2) _ (push _ (λρ=>ℕ) _ Prog.empty (n)) (i)) _ (zc (λw0=>(zx (n) (zs (ℕ)) (λw1 w2=>(zd (i) (rep_hfin w2) (λw3 w4 w5=>(zb (zg (zm (zm zk (w2.reidx w3)) w5) (rep_hfin (pm (w2.reidx w3) (zs (2:ℕ)))))))))))))
def odd (i:HFin n):HFin (n*2):=(Prog.read ((ρ:(_:PUnit.{1})×ℕ)×Fin ρ.2) (λρ=>Fin (ρ.1.2*2)) (λρ=>finProdFinEquiv (ρ.2,1)) (push _ (λρ=>Fin ρ.2) _ (push _ (λρ=>ℕ) _ Prog.empty (n)) (i)) _ (zc (λw0=>(zx (n) (zs (ℕ)) (λw1 w2=>(zd (i) (rep_hfin w2) (λw3 w4 w5=>(zb (zg (zm (zm zk (w2.reidx w3)) w5) (rep_hfin (pm (w2.reidx w3) (zs (2:ℕ)))))))))))))
lemma even_val (i:HFin n):hval (even i)=hval i*2:=by (suffices q7:∀ {n:ℕ} (i:Fin n),(finProdFinEquiv (i,(0:Fin 2))).val=i.val*2 by exact (zc (λw0=>(zx (n) (zs (ℕ)) (λw1 w2=>(zd (i) (rep_hfin w2) (λw3 w4 w5=>(zb (zf (ze (rep_hval (pm (w2.reidx w3) (zs (2:ℕ))) (by exact zr (zm (zm zk (w2.reidx w3)) w5))) (pm (rep_hval (w2.reidx w3) w5) (zs (2:ℕ)))) (λw6=>(@q7 (w1 (w3.run w6)) (w4 w6))))))))))));intro n i;simp [mul_comm]
lemma odd_val (i:HFin n):hval (odd i)=hval i*2+1:=by (suffices q7:∀ {n:ℕ} (i:Fin n),(finProdFinEquiv (i,(1:Fin 2))).val=i.val*2+1 by exact (zc (λw0=>(zx (n) (zs (ℕ)) (λw1 w2=>(zd (i) (rep_hfin w2) (λw3 w4 w5=>(zb (zf (ze (rep_hval (pm (w2.reidx w3) (zs (2:ℕ))) (by exact zr (zm (zm zk (w2.reidx w3)) w5))) (pa (pm (rep_hval (w2.reidx w3) w5) (zs (2:ℕ))) (zs (1)))) (λw6=>(@q7 (w1 (w3.run w6)) (w4 w6))))))))))));intro n i;simp [add_comm,mul_comm]
lemma sum_two [G.Small (HFin n)] [G.Small (HFin (n*2))]
  (f:HFin (n*2)->G.R) (lf:Legal f:=by assumption) :
  Scale.sum f=Scale.sum (λi=>f (even i))+Scale.sum (λi=>f (odd i)):=by
 letI:Testable (HFin (n*2)):=Scale.Small.testable G _
 obtain ⟨g,h,rfl⟩:=lf.liftRes
 set a:=λi=>g (even i)
 set b:=λi=>g (odd i)
 have eqn:hsum g=hsum a+hsum b:=by
  unfold a b
  obtain ⟨j,N,hn⟩:=exists_rep_hy n
  have hc:=pm hn (zs (2:ℕ))
  obtain ⟨r,U,hu⟩:=(rep_arr (rep_hfin hc) (rep_std j ℝ)).exists_rep g
  have hm:=hn.reidx r
  have hi:=(rep_hfin hc).reidx r
  have lhs:=sumRep (hc.reidx r) (λi=>g i) U
   (λ _ v _ hx=>rep_ieval (hi.reidx v) (rep_std _ ℝ) (hu.reidx v) hx)
  have x:=sumRep hm (λi=>g (even i)) (λj i=>U j (finProdFinEquiv (i,(0:Fin 2))))
   (λ _ v _ hx=>rep_ieval (hi.reidx v) (rep_std _ ℝ) (hu.reidx v)
    (by exact zr (zm (zm zk (hm.reidx v)) hx)))
  have y:=sumRep hm (λi=>g (odd i)) (λj i=>U j (finProdFinEquiv (i,(1:Fin 2))))
   (λ _ v _ hx=>rep_ieval (hi.reidx v) (rep_std _ ℝ) (hu.reidx v)
    (by exact zr (zm (zm zk (hm.reidx v)) hx)))
  apply (lhs.eq_iff (pa x y)).mpr
  apply Filter.Eventually.of_forall
  intro i
  have h:=(finProdFinEquiv (n:=2)).sum_comp (U i)
  simp_rw [Fintype.sum_prod_type,Fin.sum_univ_two,Finset.sum_add_distrib] at h
  exact h.symm
 have:HMeasure.SlimSupport (HMeasure.count (HFinset.univ (HFin n))):=Scale.count_slim G _
 have ha:∀ i,G.Mod (a i):=λi=>h _
 have ha':G.Mod (hsum a):=heval_mod _ (by exact (λ _=>(plot_fun (λw1 _ _ w4=>(Plot.app (legal_ieval_const g w1) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ w1) w4))))))) (λi _=>ha i)
 have hb:∀ i,G.Mod (b i):=λi=>h _
 have hb':G.Mod (hsum b):=heval_mod _ (by exact (λ _=>(plot_fun (λw1 _ _ w4=>(Plot.app (legal_ieval_const g w1) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ w1) w4))))))) (λi _=>hb i)
 rw [Scale.sum_res (by exact (λw0=>(legal_ieval_const g w0))) h,Scale.sum_res (by exact (λ _=>(plot_fun (λw1 _ _ w4=>(Plot.app (legal_ieval_const g w1) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ w1) w4))))))) ha,Scale.sum_res (by exact (λ _=>(plot_fun (λw1 _ _ w4=>(Plot.app (legal_ieval_const g w1) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ w1) w4))))))) hb,eqn]
 exact Scale.res_add ha' hb'
set_option maxHeartbeats 420000 in
lemma urn [G.Small (HFin n)] [G.Small (HFin (n+1))]
    (f:HFin (n+1)->G.R) (fn:∀ i,0<=f i)
    (g:HFin n->G.R) (u v:G.R) (un:0<=u)
    (step:∀ i,u*(G.res (hval i)*f (high i) +
      (G.res n - 1 - G.res (hval i))*f (low i))<=v*g i)
    (lf:Legal f:=by assumption) (lg:Legal g:=by assumption) :
    u*((G.res n - 2)*Scale.sum f)<=v*Scale.sum g:=by
  have mn:G.Mod n:=by simpa using G.small_mod (HFin n)
  have mh {m:(fixed ℕ)} (hm:G.Mod m) (i:HFin m):G.Mod (hval i):=by
    have h:(hval i:(fixed ℝ)) < m:=hnatCast_lt.mpr (by (suffices q7:∀ {m:ℕ} (i:Fin m),i.val < m by exact (zc (λw0=>(zx (m) (zs (ℕ)) (λw1 w2=>(zd (i) (rep_hfin w2) (λw3 w4 w5=>(zb (zf (plt (rep_hval (w2.reidx w3) w5) (w2.reidx w3)) (λw6=>(@q7 (w1 (w3.run w6)) (w4 w6))))))))))));intro m i;exact i.isLt)
    (apply Grow.boundedBy hm <;> first | positivity | linarith only [h,trop_hnatCast (hval i)])
  let x (i:HFin (n+1)):=G.res (hval i)
  have lx:Legal x:=Scale.legal_res_of_mod
    (f:=λi:HFin (n+1)=>(hval i:fixed ℝ))
    (legal_fun λ _ _ hx=>Lift.plot_map (λi:ℕ=>(i:ℝ)) (legal_hval.map hx))
    (mh (by rw [hnatCast_add,hnatCast_one];exact mn.add G.mod_one))
  let p i:=(x i - 1)*f i
  let q i:=(G.res n - 1 - x i)*f i
  have lp:Legal p:=by unfold p;exact (λ _=>(plot_fun (λw1 _ _ w4=>(Plot.app (Plot.app (Scale.legal_mul w1) (Plot.app (Plot.app (Scale.legal_sub w1) (Plot.app (lx w1) w4)) (legal_auto _ w1))) (Plot.app (lf w1) w4)))))
  have lq:Legal q:=by unfold q;exact (λ _=>(plot_fun (λw1 _ _ w4=>(Plot.app (Plot.app (Scale.legal_mul w1) (Plot.app (Plot.app (Scale.legal_sub w1) (legal_auto _ w1)) (Plot.app (lx w1) w4))) (Plot.app (lf w1) w4)))))
  have p₀:p (first n)<=0:=by
    unfold p x
    rw [show hval (first n)=0 by (suffices q7:∀ {n:ℕ},(0:Fin (n+1)).val=0 by exact (zc (λw0=>(zx (n) (zs (ℕ)) (λw1 w2=>(zb (zf (ze (rep_hval (pa w2 (zs (1))) (by exact zr (zm zk w2))) (zs (0))) (λw3=>(@q7 (w1 w3))))))))));intro n;rfl]
    simpa using fn (first n)
  have q₀:q (last n)<=0:=by
    unfold q x
    rw [show hval (last n)=n by (suffices q7:∀ {n:ℕ},(Fin.last n).val=n by exact (zc (λw0=>(zx (n) (zs (ℕ)) (λw1 w2=>(zb (zf (ze (rep_hval (pa w2 (zs (1))) (by exact zr (zm zk w2))) w2) (λw3=>(@q7 (w1 w3))))))))));intro n;rfl]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith only) (fn _)
  have eqn:(G.res n - 2)*Scale.sum f=Scale.sum p+Scale.sum q:=by
    rw [← Scale.sum_mul _ lf,←Scale.sum_add lp lq]
    congr 1
    funext i
    unfold p q
    ring
  rw [eqn,sum_first p lp,sum_last q lq]
  refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_of_nonpos_left p₀)
    (add_le_of_nonpos_left q₀)) un).trans ?_
  have ph:Legal (λi=>p (high i)) :=
    legal_fun λP _ hi=>lp.map (plot_read _ _ _ (plot_push _ _ (legal_auto _ P) hi))
  have ql:Legal (λi=>q (low i)) :=
    legal_fun λP _ hi=>lq.map (plot_read _ _ _ (plot_push _ _ (legal_auto _ P) hi))
  have l:Legal (λi=>p (high i)+q (low i)) :=
    legal_fun λ _ _ hi=>(Scale.legal_add.map (ph.map hi)).app (ql.map hi)
  rw [←Scale.sum_add ph ql,←Scale.sum_mul _ l,←Scale.sum_mul _ lg]
  refine Scale.sum_mono
    (legal_fun λP _ hi=>(Scale.legal_mul.map (legal_auto u P)).app (l.map hi))
    (legal_fun λP _ hi=>(Scale.legal_mul.map (legal_auto v P)).app (lg.map hi)) ?_
  · intro i
    have h:x (high i) - 1=G.res (hval i):=by
      unfold x
      rw [high_val,hnatCast_add,hnatCast_one]
      rw [Scale.res_add (mh mn i) G.mod_one,Scale.res_one,add_sub_cancel_right]
    unfold p q
    rw [h]
    unfold x
    rw [low_val]
    exact step i
end OAI.NumberTheory.RankCircuits.NSA.Dense
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.EllipticRank.FQ
open Gems OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
namespace Input
open Classical
def want (A:Type) [Zero A] {B:Type} (x:B):A :=
 if h:B=A then cast h x else 0
@[simp] theorem want_self (A:Type) [Zero A] (x:A):want A x=x:=by simp [want]
variable (z:Input) {I:NSA.Obj.{0}}
private lemma imageFitsR {Γ:Type*} {C:Context Γ} {I:NSA.Obj.{0}}
  (d:OAI.NumberTheory.RankCircuits.NSA.Pin21.Image C I)
  (f:∀ t,d.ty t):Fits Γ d.ty f C.e I:=by
 obtain ⟨j,s,g⟩:=C.ok
 exact fits _ _ _ _ _ _ (C.sound g) (d.val.get g)
def eval (w:I->z.Reg) (i:I):z.Map (z.many w) (w i) :=
 (Prog.read ((ρ:(ρ:(_:(ρ:(ρ:(_:PUnit.{1})×Frame)×Shape ρ.2.g)×Shape ρ.1.2.g)×Type)×(ρ.2->Shape ρ.1.1.1.2.g))×ρ.1.2) (λρ=>ρ.1.1.1.1.2.Hom ρ.1.1.1.2) (λρ=>want _ (LinearMap.proj (R:=ρ.1.1.1.1.1.2.g.𝕜) (φ:=λj=>(ρ.1.2 j).Sig) ρ.2)) (push _ (λρ=>ρ.1.2) _ (push _ (λρ=>ρ.2->Shape ρ.1.1.1.2.g) _ (push _ (λρ=>Type) _ (push _ (λρ=>Shape ρ.1.2.g) _ (push _ (λρ=>Shape ρ.2.g) _ (push _ (λρ=>Frame) _ Prog.empty (z.2)) ((z.many w).1)) ((w i).1)) (I)) (z.skeleton w)) (i)) (z.Map (z.many w) (w i)) (by exact imageFitsR (im (ad (ad (ad (ad (ad (ad start z.f) (z.many w).val) (w i).val) I) (z.skeleton w)) i) (z.Map (z.many w) (w i))) _))
def single (w:I->z.Reg) (i:I):z.Map (w i) (z.many w) :=
 (Prog.read ((ρ:(ρ:(_:(ρ:(ρ:(_:PUnit.{1})×Frame)×Shape ρ.2.g)×Shape ρ.1.2.g)×Type)×(ρ.2->Shape ρ.1.1.1.2.g))×ρ.1.2) (λρ=>ρ.1.1.1.1.2.Hom ρ.1.1.1.2) (λρ=>want _ (LinearMap.single ρ.1.1.1.1.1.2.g.𝕜 (λj=>(ρ.1.2 j).Sig) ρ.2)) (push _ (λρ=>ρ.1.2) _ (push _ (λρ=>ρ.2->Shape ρ.1.1.1.2.g) _ (push _ (λρ=>Type) _ (push _ (λρ=>Shape ρ.1.2.g) _ (push _ (λρ=>Shape ρ.2.g) _ (push _ (λρ=>Frame) _ Prog.empty (z.2)) ((w i).1)) ((z.many w).1)) (I)) (z.skeleton w)) (i)) (z.Map (w i) (z.many w)) (by exact imageFitsR (im (ad (ad (ad (ad (ad (ad start z.f) (w i).val) (z.many w).val) I) (z.skeleton w)) i) (z.Map (w i) (z.many w))) _))
def tuple {a:z.Reg} {w:I->z.Reg} (f:∀ i,z.Map a (w i)) :
  z.Map a (z.many w) :=
 (Prog.read ((ρ:(ρ:(_:(ρ:(ρ:(_:PUnit.{1})×Frame)×Shape ρ.2.g)×Shape ρ.1.2.g)×Type)×(ρ.2->Shape ρ.1.1.1.2.g))×(ρ.1.2->GermKit.D)) (λρ=>ρ.1.1.1.1.2.Hom ρ.1.1.1.2) (λρ=>want _ (LinearMap.pi λi=>want (ρ.1.1.1.1.2.Hom (ρ.1.2 i)) (ρ.2 i).val)) (push _ (λρ=>ρ.1.2->GermKit.D) _ (push _ (λρ=>ρ.2->Shape ρ.1.1.1.2.g) _ (push _ (λρ=>Type) _ (push _ (λρ=>Shape ρ.1.2.g) _ (push _ (λρ=>Shape ρ.2.g) _ (push _ (λρ=>Frame) _ Prog.empty (z.2)) (a.1)) ((z.many w).1)) (I)) (z.skeleton w)) (opack λi=>ibox (f i))) (z.Map a (z.many w)) (by exact imageFitsR (im (ad (ad (ad (ad (ad (ad start z.f) a.val) (z.many w).val) I) (z.skeleton w)) (opack λi=>ibox (f i))) (z.Map a (z.many w))) _))
def diag (I:NSA.Obj.{0}) (a:z.Reg):z.Map a (z.many λ _:I=>a) :=
 (Prog.read ((_:(ρ:(ρ:(_:PUnit.{1})×Frame)×Shape ρ.2.g)×Shape ρ.1.2.g)×Type) (λρ=>ρ.1.1.2.Hom ρ.1.2) (λρ=>want _ (LinearMap.pi λ _:ρ.2=>(LinearMap.id:ρ.1.1.2.Hom ρ.1.1.2))) (push _ (λρ=>Type) _ (push _ (λρ=>Shape ρ.1.2.g) _ (push _ (λρ=>Shape ρ.2.g) _ (push _ (λρ=>Frame) _ Prog.empty (z.2)) (a.1)) ((z.many λ _:I=>a).1)) (I)) (z.Map a (z.many λ _:I=>a)) (by exact imageFitsR (im (ad (ad (ad (ad start z.f) a.val) (z.many λ _:I=>a).val) I) (z.Map a (z.many λ _:I=>a))) _))
def subtotal (a:z.Reg) (p:IPred I) :
  z.Map (z.many λ _:I=>a) a :=
 (Prog.read ((ρ:(_:(ρ:(ρ:(_:PUnit.{1})×Frame)×Shape ρ.2.g)×Shape ρ.1.2.g)×Type)×(ρ.2->Prop)) (λρ=>ρ.1.1.1.2.Hom ρ.1.1.2) (λρ=>want _ (∑ᶠ (i:ρ.1.2),if ρ.2 i then LinearMap.proj (R:=ρ.1.1.1.1.2.g.𝕜) (φ:=λ _:ρ.1.2=>ρ.1.1.2.Sig) i else 0)) (push _ (λρ=>ρ.2->Prop) _ (push _ (λρ=>Type) _ (push _ (λρ=>Shape ρ.1.2.g) _ (push _ (λρ=>Shape ρ.2.g) _ (push _ (λρ=>Frame) _ Prog.empty (z.2)) ((z.many λ _:I=>a).1)) (a.1)) (I)) (p)) (z.Map (z.many λ _:I=>a) a) (by exact imageFitsR (im (ad (ad (ad (ad (ad start z.f) (z.many λ _:I=>a).val) a.val) I) p) (z.Map (z.many λ _:I=>a) a)) _))
lemma legal_eval:Legal (λ(I:NSA.Obj.{0}) [z.G.Small I] => @eval z I):=by
 refine legal_fun λ _ I hI=>plot_fun λ _ r s _ =>
  plot_fun λ _ t w hw =>
  plot_fun λP u i hi => ?_
 let IA:=λj:P=>I (r (t (u j)))
 have H:Plot IA:=((hI.reindex r).reindex t).reindex u
 have hs:∀ j,z.G.Small (IA j):=λj=>s (t (u j))
 have:∀ j,Testable (IA j):=λj => @Scale.Small.testable z.G _ (hs j)
 have W:=hw.reindex u
 have M:=plot_val (((z.legal_many.map H).app (plot_proof hs)).app W)
 have S:Plot (λj=>z.skeleton (w (u j))) :=
  plot_opack H (legal_auto _ P) (plot_fun λ _ y _ h=>plot_val ((W.reindex y).app h))
 exact plot_read _ _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (legal_auto _ P) M) (plot_val (W.app hi))) H) S) hi)
lemma legal_single:Legal (λ(I:NSA.Obj.{0}) [z.G.Small I] => @single z I):=by
 refine legal_fun λ _ I hI=>plot_fun λ _ r s _ =>
  plot_fun λ _ t w hw =>
  plot_fun λP u i hi => ?_
 let IA:=λj:P=>I (r (t (u j)))
 have H:Plot IA:=((hI.reindex r).reindex t).reindex u
 have hs:∀ j,z.G.Small (IA j):=λj=>s (t (u j))
 have:∀ j,Testable (IA j):=λj => @Scale.Small.testable z.G _ (hs j)
 have W:=hw.reindex u
 have M:=plot_val (((z.legal_many.map H).app (plot_proof hs)).app W)
 have S:Plot (λj=>z.skeleton (w (u j))) :=
  plot_opack H (legal_auto _ P) (plot_fun λ _ y _ h=>plot_val ((W.reindex y).app h))
 exact plot_read _ _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (legal_auto _ P) (plot_val (W.app hi))) M) H) S) hi)
lemma legal_tuple:Legal (λ(I:NSA.Obj.{0}) [z.G.Small I] => @tuple z I):=by
 refine legal_fun λ _ I hI=>plot_fun λ _ r s _ =>
  plot_fun λ _ t a ha =>
  plot_fun λL v w hw=>plot_fun λP u f hf => ?_
 let IA:=λj:P=>I (r (t (v (u j))))
 have H:Plot IA:=(((hI.reindex r).reindex t).reindex v).reindex u
 have hs:∀ j,z.G.Small (IA j):=λj=>s (t (v (u j)))
 have:∀ j,Testable (IA j):=λj => @Scale.Small.testable z.G _ (hs j)
 have W:=hw.reindex u
 have M:=plot_val (((z.legal_many.map H).app (plot_proof hs)).app W)
 have S:Plot (λj=>z.skeleton (w (u j))) :=
  plot_opack H (legal_auto _ P) (plot_fun λ _ y _ h=>plot_val ((W.reindex y).app h))
 have F:Plot (λj=>opack λi=>ibox (f j i)) :=
  plot_opack H (legal_auto _ P) (plot_fun λ _ y _ h=>plot_ibox ((hf.reindex y).app h))
 exact plot_read _ _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (legal_auto _ P) (plot_val ((ha.reindex v).reindex u))) M) H) S) F)
lemma legal_diag:Legal (λ(I:NSA.Obj.{0}) [z.G.Small I]=>z.diag I):=by exact (λ _=>(plot_fun (λ _ _ u w4=>(plot_fun (λ _ w6 sm _=>(plot_fun (λw9 w10 _ w12=>(Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ w9) (plot_val w12)) (plot_val (Plot.app (Plot.app (Plot.app (legal_many z w9) ((w4.reindex w6).reindex w10)) (plot_proof λj=>sm (w10 j))) (plot_fun (λ _ w14 _ _=>(w12.reindex w14)))))) ((w4.reindex w6).reindex w10))))))))))
lemma legal_subtotal:Legal (λ(I:NSA.Obj.{0}) [z.G.Small I] => @subtotal z I):=by exact (λ _=>(plot_fun (λ _ _ u w4=>(plot_fun (λ _ w6 sm _=>(plot_fun (λ _ w10 _ w12=>(plot_fun (λw13 w14 _ w16=>(Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ w13) (plot_val (Plot.app (Plot.app (Plot.app (legal_many z w13) (((w4.reindex w6).reindex w10).reindex w14)) (plot_proof λj=>sm (w10 (w14 j)))) (plot_fun (λ _ w18 _ _=>((w12.reindex w14).reindex w18)))))) (plot_val (w12.reindex w14))) (((w4.reindex w6).reindex w10).reindex w14)) w16)))))))))))
abbrev knobs:HX.Knobs where
 Wire:=z.Reg
 Arr a b:=z.Map a b
 ar:=z.G.Small
 prodCore:=z.pair
 idCore x:=(Prog.read ((ρ:(_:PUnit.{1})×Frame)×Shape ρ.2.g) (λρ=>ρ.2.Sig →ₗ[ρ.1.2.g.𝕜] ρ.2.Sig) (λρ=>LinearMap.id) (push _ (λρ=>Shape ρ.2.g) _ (push _ (λρ=>Frame) _ Prog.empty (z.2)) (x.1)) (z.Map x x) (by exact imageFitsR (im (ad (ad start z.f) x.val) (z.Map x x)) _))
 compCore:=λ{A B D} g f=>(Prog.read ((ρ:(ρ:(ρ:(ρ:(ρ:(_:PUnit.{1})×Frame)×Shape ρ.2.g)×Shape ρ.1.2.g)×Shape ρ.1.1.2.g)×ρ.1.2.Hom ρ.2)×ρ.1.1.1.2.Hom ρ.1.1.2) (λρ=>ρ.1.1.1.1.2.Sig →ₗ[ρ.1.1.1.1.1.2.g.𝕜] ρ.1.1.2.Sig) (λρ=>ρ.1.2 ∘ₗ ρ.2) (push _ (λρ=>ρ.1.1.1.2.Hom ρ.1.1.2) _ (push _ (λρ=>ρ.1.2.Hom ρ.2) _ (push _ (λρ=>Shape ρ.1.1.2.g) _ (push _ (λρ=>Shape ρ.1.2.g) _ (push _ (λρ=>Shape ρ.2.g) _ (push _ (λρ=>Frame) _ Prog.empty (z.2)) (A.1)) (B.1)) (D.1)) (g)) (f)) (z.Map A D) (by exact imageFitsR (im (ad (ad (ad (ad (ad (ad start z.f) A.val) B.val) D.val) g) f) (z.Map A D)) _))
 pairCore {A B D} f g :=
  ((Prog.read ((ρ:(ρ:(ρ:(ρ:(ρ:(_:PUnit.{1})×Frame)×Shape ρ.2.g)×Shape ρ.1.2.g)×Shape ρ.1.1.2.g)×ρ.1.1.2.Hom ρ.1.2)×ρ.1.1.1.2.Hom ρ.1.2) (λρ=>ρ.1.1.1.1.2.Sig →ₗ[ρ.1.1.1.1.1.2.g.𝕜] ρ.1.1.1.2.Sig×ρ.1.1.2.Sig) (λρ=>LinearMap.prod ρ.1.2 ρ.2) (push _ (λρ=>ρ.1.1.1.2.Hom ρ.1.2) _ (push _ (λρ=>ρ.1.1.2.Hom ρ.1.2) _ (push _ (λρ=>Shape ρ.1.1.2.g) _ (push _ (λρ=>Shape ρ.1.2.g) _ (push _ (λρ=>Shape ρ.2.g) _ (push _ (λρ=>Frame) _ Prog.empty (z.2)) (D.1)) (A.1)) (B.1)) (f)) (g)) (z.Map D (z.pair A B)) (by exact imageFitsR (im (ad (ad (ad (ad (ad (ad start z.f) D.val) A.val) B.val) f) g) (z.Map D (z.pair A B))) _)):z.Map D ⟨z.pairShape A.val B.val,(z.pair A B).property⟩)
 fstCore A B :=
  ((Prog.read ((ρ:(ρ:(_:PUnit.{1})×Frame)×Shape ρ.2.g)×Shape ρ.1.2.g) (λρ=>ρ.1.2.Sig×ρ.2.Sig →ₗ[ρ.1.1.2.g.𝕜] ρ.1.2.Sig) (λρ=>LinearMap.fst ρ.1.1.2.g.𝕜 ρ.1.2.Sig ρ.2.Sig) (push _ (λρ=>Shape ρ.1.2.g) _ (push _ (λρ=>Shape ρ.2.g) _ (push _ (λρ=>Frame) _ Prog.empty (z.2)) (A.1)) (B.1)) (z.Map (z.pair A B) A) (by exact imageFitsR (im (ad (ad (ad start z.f) A.val) B.val) (z.Map (z.pair A B) A)) _)):z.Map ⟨z.pairShape A.val B.val,(z.pair A B).property⟩ A)
 sndCore A B :=
  ((Prog.read ((ρ:(ρ:(_:PUnit.{1})×Frame)×Shape ρ.2.g)×Shape ρ.1.2.g) (λρ=>ρ.1.2.Sig×ρ.2.Sig →ₗ[ρ.1.1.2.g.𝕜] ρ.2.Sig) (λρ=>LinearMap.snd ρ.1.1.2.g.𝕜 ρ.1.2.Sig ρ.2.Sig) (push _ (λρ=>Shape ρ.1.2.g) _ (push _ (λρ=>Shape ρ.2.g) _ (push _ (λρ=>Frame) _ Prog.empty (z.2)) (A.1)) (B.1)) (z.Map (z.pair A B) B) (by exact imageFitsR (im (ad (ad (ad start z.f) A.val) B.val) (z.Map (z.pair A B) B)) _)):z.Map ⟨z.pairShape A.val B.val,(z.pair A B).property⟩ B)
 inlCore A B :=
  ((Prog.read ((ρ:(ρ:(_:PUnit.{1})×Frame)×Shape ρ.2.g)×Shape ρ.1.2.g) (λρ=>ρ.1.2.Sig →ₗ[ρ.1.1.2.g.𝕜] ρ.1.2.Sig×ρ.2.Sig) (λρ=>LinearMap.inl ρ.1.1.2.g.𝕜 ρ.1.2.Sig ρ.2.Sig) (push _ (λρ=>Shape ρ.1.2.g) _ (push _ (λρ=>Shape ρ.2.g) _ (push _ (λρ=>Frame) _ Prog.empty (z.2)) (A.1)) (B.1)) (z.Map A (z.pair A B)) (by exact imageFitsR (im (ad (ad (ad start z.f) A.val) B.val) (z.Map A (z.pair A B))) _)):z.Map A ⟨z.pairShape A.val B.val,(z.pair A B).property⟩)
 inrCore A B :=
  ((Prog.read ((ρ:(ρ:(_:PUnit.{1})×Frame)×Shape ρ.2.g)×Shape ρ.1.2.g) (λρ=>ρ.2.Sig →ₗ[ρ.1.1.2.g.𝕜] ρ.1.2.Sig×ρ.2.Sig) (λρ=>LinearMap.inr ρ.1.1.2.g.𝕜 ρ.1.2.Sig ρ.2.Sig) (push _ (λρ=>Shape ρ.1.2.g) _ (push _ (λρ=>Shape ρ.2.g) _ (push _ (λρ=>Frame) _ Prog.empty (z.2)) (A.1)) (B.1)) (z.Map B (z.pair A B)) (by exact imageFitsR (im (ad (ad (ad start z.f) A.val) B.val) (z.Map B (z.pair A B))) _)):z.Map B ⟨z.pairShape A.val B.val,(z.pair A B).property⟩)
 piCore:=z.many
 tupleCore:=z.tuple
 evalCore:=z.eval
 diagCore:=z.diag
 singleCore:=z.single
 subtotalCore:=z.subtotal
end Input
end FQ
end EllipticRank
end NumberTheory
end OAI
end
namespace OAI.NumberTheory.RankCircuits.NSA.Pin21
noncomputable section
open ShelfModel Transfer Transfer.Prog
universe u v w
variable {Γ:Type u} {C:Context Γ}
lemma packWire {I:Obj.{v}} {J:Obj.{w}}
  {a:Γ->Type v} {b:Γ->Type w} {f:I->J}
  (hi:Val C I a) (hj:Val C J b)
  {k:∀ t:Sigma a,b t.1}
  (hf:∀ x:I,Val (extend C x hi) (f x) (a:=λt=>b t.1) k) :
  Val C (opack f) (a:=λt=>a t->b t) (λt y=>k ⟨t,y⟩):=by
 constructor
 intro j s h
 exact opack_rep I J f _ _ (λi y=>k ⟨s i,y⟩) (hi.get h) (hj.get h)
  (λx r y e=>(hf x).get (s:=λi=>⟨s (r i),y i⟩) ⟨C.ext h r,e⟩)
lemma packInterD {I:Obj.{v}} {J:Obj.{w}}
  {a:Γ->Type v} {b:Γ->Type w} {f:I->J}
  (hi:Val C I a) (hj:Val C J b)
  {k:∀ t:Sigma a,b t.1}
  (hf:∀ x:I,Val (extend C x hi) (f x) (a:=λt=>b t.1) k)
  {d:Γ->Type (max v w)} {g:∀ t,d t}
  (r:(λt=>a t->b t)=d) (e:HEq (λt y=>k ⟨t,y⟩) g) :
  Val C (opack f) g:=by
 subst d
 obtain rfl:=eq_of_heq e
 exact packWire hi hj hf
lemma leInterR {α:Type v} [LE α] {x y:Hy α} {a b:Γ->α}
 (h:Val C x (a:=λ _=>α) a) (k:Val C y (a:=λ _=>α) b) :
 Rel C (x<=y) (λt=>a t<=b t):=⟨λg=>ple (h.get g) (k.get g)⟩
abbrev askInter (C:Context Γ) (p:Prop)
   (d:Claim C p:=by
     constructor
     repeat' first
       | apply here | apply hereD | apply here1 | apply here2
       | (with_reducible apply selfModelB1)
       | (solve | repeat' first | rfl | apply here | apply hereD | apply prev | apply backV)
       | apply emptyV | apply constV | apply pushV
       | (with_reducible apply leInterR) | apply packInterD | apply typeV | apply dataD | apply mapV | apply mapV₂ | apply propV | apply eqV | apply andV | apply orV
       | apply iffV | apply negV | apply impV | apply factV | apply inhabitedV
       | apply everyV | apply someV
       | (intro;apply laterV)
       | (dsimp +instances only [im,imB1,Sigma.casesOn];rfl) | rfl
     all_goals try rfl
     all_goals try (simp only [Sigma.casesOn];rfl)
     all_goals try rfl):=d
end
end OAI.NumberTheory.RankCircuits.NSA.Pin21
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.RankCircuits.HX
open NSA
variable {G:Scale} {kx:Sig G} {C:HX G kx} {s:Obs G} {I J K:NSA.Obj.{0}}
open Harp
namespace Obj
def powUnit (X:C.Obj):(HX.Obj.Iso (X.pow (fixed Unit)) X) where
 hom:=Hom.eval _ (std ())
 bijective:=Hom.bijective_of_inverse (Hom.diag _ _) (by
  intro x;apply El.pi_ext;intro i
  have:i=std ():=by (suffices q7:∀ (i:Unit),i=() by exact (zc (λw0=>(zx (i) (zs (Unit)) (λw1 w2=>(zb (zf (ze w2 (zs (()))) (λw3=>(@q7 (w1 w3))))))))));intro i;rfl
  subst i;simp) (by intro;simp)
end Obj
end OAI.NumberTheory.RankCircuits.HX
end
noncomputable section
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter Topology
open OAI.NumberTheory.RankCircuits.Square (Stamp)
variable {D:Script} [TapeTheory]
namespace Pack
variable (P:Pack D)
namespace Image
variable {P} {S:Square D} (I:P.Image S) {X Y:P.Cuts} {T:D.R}
variable {B:P.Hist} {m:Move D.K P.Cuts}
lemma degree_hi (k:P.Valid B) :
    S.tape.deg (B.instCut I.lift) ⊤ = P.degree B P.hi:=by
  induction B with
  | nil=>simp [P.degree_nil_hi]
  | cons m B ih =>
    rw [History.instCut_cons,S.tape.deg_cons_top,ih k.tail,P.degree_cons_hi k.head.good,
        Move.cost_map,Move.map_X,I.len_lift k.head.good]
    exact (I.small k.head).adm
lemma len_match (k:P.Valid B) :
    ∀ᶠ w in atTop,len (S.tape.sol (B.instCut I.lift) w)=len (I.sect B P.hi w):=by
  filter_upwards [eventually_gt_atTop B.cost] with w hw
  rw [I.count k P.bounded_hi w,k.count_hi hw,S.tape.len_sol,I.degree_hi k]
  rw [History.cost_instCut];exact hw.le
def common (B:P.Hist) (m:Move D.K P.Cuts) (f:D.R):S.Sections :=
 λw=>(S.send f (w - m.cost) w).map (I.sect B P.hi (w - m.cost))⊔I.sect B m.X w
variable {f:D.R}
lemma common_le (k:P.Valid (m :: B)) (hf:D.Clears m.v m.d f) :
  I.common B m f<=I.sect (m :: B) P.hi :=
 λw=>sup_le (I.clear k hf w) (I.anchor k w)
lemma common_len (k:P.Valid (m :: B)) (hf:D.Clears m.v m.d f) (w) :
  len (I.common B m f w)=P.count B P.hi (w-m.cost) +
   P.count B m.X w - P.count B m.X (w-m.cost):=by
 have g:=(S.send f (w - m.cost) w).len_grade
  (I.sect B P.hi (w-m.cost)) (I.sect B m.X w)
 have hw:w-m.cost+f.cost D.n<=w :=
  (add_le_add le_rfl hf.cost).trans_eq (sub_add_cancel w m.cost)
 rw [I.reflect k.tail k.head hf.good hf.scalar hf.ne hw,
   I.count k.tail k.head (w-m.cost),I.count k.tail P.bounded_hi,I.count k.tail k.head] at g
 exact eq_sub_of_add_eq' g
lemma common_dist (k:P.Valid (m :: B)) (hf:D.Clears m.v m.d f) :
  Tendsto (λw=>dist (I.common B m f w) (I.sect (m :: B) P.hi w)) atTop (𝓝 0):=by
 have ht:Tendsto (λw=>w-m.cost) atTop atTop :=
  tendsto_atTop_add_const_right _ _ tendsto_id
 obtain ⟨r,hr⟩:=k.tail.asymptote k.head
 have h:=(hr.comp ht).sub hr
 rw [sub_self] at h
 refine h.congr' ?_
 filter_upwards [eventually_gt_atTop (History.cost (m :: B)),
  ht.eventually (eventually_gt_atTop B.cost)] with w h₁ h₂
 rw [dist_rank_of_le (I.common_le k hf w),I.count k P.bounded_hi,I.common_len k hf,
   k.count_hi h₁,k.tail.count_hi h₂,P.degree_cons_hi k.head.good]
 simp only [Function.comp_apply]
 ring
private lemma le_sec_aux (k:P.Valid B) (hx:P.Bounded X)
  (eq:I.sect B P.hi=S.tape.sol (B.instCut I.lift)) :
  I.sect B X<=S.tape.sec (B.instCut I.lift) (I.lift X) :=
 λw=>le_inf (((I.inside k hx).trans_eq eq) w) (I.le_sat k hx w)
lemma common_sol (k:P.Valid (m :: B)) (hf:D.Clears m.v m.d f)
  (eq:I.sect B P.hi=S.tape.sol (B.instCut I.lift)) :
  I.common B m f<=S.tape.sol (History.instCut I.lift (m :: B)):=by
 intro w
 rw [common,eq,History.instCut_cons]
 exact sup_le
  (S.tape.sol_shift_clears (m:=m.map I.lift) _ hf (sub_add_cancel ..).le)
  ((I.le_sec_aux k.tail k.head eq w).trans
   (S.tape.sol_cons (m:=m.map I.lift) (I.small k.head) _ _))
lemma identify (k:P.Valid B):I.sect B P.hi=S.tape.sol (B.instCut I.lift):=by
  induction B with
  | nil =>
    rw [History.instCut_nil,S.tape.sol_nil]
    funext w
    apply eq_of_len_eq le_top
    rw [I.count k P.bounded_hi,P.count_nil]
    exact (S.V_vol w).symm
  | cons m B ih =>
    obtain ⟨f,hf⟩:=D.exists_clears m.v m.nonneg
    have le:=I.common_sol k hf (ih k.tail)
    funext w
    refine tendsto_nhds_unique
      ((I.closed k).tendsto_comap (I.common_dist k hf) w)
      ((S.tape.prefixClosed_sol _).tendsto_comap ((I.common_dist k hf).congr' ?_) w)
    filter_upwards [I.len_match k] with v hv
    rw [dist_rank_of_le (I.common_le k hf v),dist_rank_of_le (le v),hv]
lemma value (k:P.Valid B) (w) :
  len (S.tape.sol (B.instCut I.lift) w)=P.count B P.hi w:=by
 rw [← I.identify k,I.count k P.bounded_hi]
lemma degree_le (k:P.Valid B) (hx:P.Bounded X) :
  P.degree B X<=S.tape.deg (B.instCut I.lift) (I.lift X):=by
 apply ge_of_tendsto (S.tape.sec_growth _ (I.small hx))
 filter_upwards [eventually_ge_atTop 0] with w hw
 rw [le_sub_iff_add_le,I.len_lift hx.good]
 apply le_trans _ (len_mono (I.le_sec_aux k hx (I.identify k) w))
 simpa [I.count k hx,max_eq_left hw] using k.lower hx w
lemma hit (k:P.Valid B) {w} (hw:0<=w) :
   ∃ X,P.Bounded X/\S.tape.Opt (B.instCut I.lift) w (I.lift X) ∧
    I.sect B X w=S.tape.sol (B.instCut I.lift) w:=by
 obtain ⟨X,hx,score,count⟩:=k.hit hw
 refine ⟨X,hx,⟨I.small hx,?_⟩,?_⟩
 · apply (S.tape.le_len_sol _ (I.small hx) _).antisymm
   rw [I.value k,score,I.len_lift hx.good]
   exact add_le_add (I.degree_le k hx) le_rfl
 · rw [← I.identify k]
   apply eq_of_len_eq (I.inside k hx w)
   rw [I.count k hx,I.count k P.bounded_hi,count]
end Image
end Pack
end OAI.NumberTheory.RFS
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA
open Pin21
namespace OAI.NumberTheory.RankCircuits.HX
open NSA
variable {G:Scale} {kx:Sig G} {C:HX G kx} {s:Obs G} {I J K:NSA.Obj.{0}}
namespace Little
open Harp
structure Wire (G:Scale) where
 ix:NSA.Obj.{0}
 [small:G.Small ix]
instance rinstee7827d4:rankInstanceType (@Wire.small) := @Wire.small
instance:Law (Wire G) (internalSpace Dyn.{1}):=Law.pull Wire.ix
instance:AllLegal (Wire G):=⟨λW=>legal_all W.ix⟩
lemma Wire.legal_ix:Legal (@ix G):=by refine legal_fun λT W h => ?_;exact h
lemma Wire.legal_mk:Legal (@mk G):=by refine legal_fun λ _ bX0 bH0=>plot_fun λT bR1 m hm => ?_;have h:=(bH0.reindex bR1);exact h
def prod (A B:Wire G):Wire G:=⟨UnionObj A.ix B.ix⟩
lemma legal_prod:Legal (@prod G):=by unfold prod;exact λI=>plot_fun λJ r x a=>plot_fun λJ_1 r x_1 a_1=>Plot.app (Plot.app (Wire.legal_mk J_1) (Transfer.Prog.plot_readType _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (legal_auto Transfer.Prog.empty J_1) (Plot.app (Wire.legal_ix J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))) (Plot.app (Wire.legal_ix J_1) a_1)))) (plot_proof λi=>(λ{G} A B=>UnionObj.instSmall) (x (ieval r i)) (x_1 i))
section
variable (W:I->Wire G)
def pack:(Arr I (fixed Type)):=ipack λi=>(W i).ix
lemma pack_apply [G.Small I] (h:Legal W) (i):pack W i=(W i).ix :=
 letI:Testable I:=Scale.Small.testable G I
 ipack_apply (by exact λI_1=>plot_fun λJ r x a=>Plot.app (Wire.legal_ix J) (Plot.app (h J) a)) _
open Classical in
def pi:Wire G :=
 if h:G.Small I/\Legal W then
  haveI:=h.1
  haveI:∀ i,G.Small (pack W i):=λi=>by rw [pack_apply W h.2];infer_instance
  ⟨ISigma (pack W)⟩
 else ⟨fixed Unit⟩
lemma pi_ix [G.Small I] (h:Legal W):(pi W).ix=ISigma (pack W):=by
 rw [pi,dite_eq_left ⟨inferInstance,h⟩]
lemma legal_pack:Legal (λI [G.Small I] => @pack G I):=by unfold pack;exact λI=>plot_fun λJ r x a=>plot_fun λJ_1 r x_1 a_1=>plot_fun λJ_2 r_1 x_2 a_2=>have:∀ j,Testable (x (ieval r (ieval r_1 j))):=λj => @Scale.Small.testable G _ (x_1 (ieval r_1 j));plot_ipack (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) (legal_auto (fixed Type) J_2) (plot_fun λJ_3 r_2 x_3 a=>Plot.app (Wire.legal_ix J_3) (Plot.app (Plot.app (Plot.asLegal a_2 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))) a))
lemma legal_pi:Legal (λI [G.Small I] => @pi G I):=by
 refine legal_fun λ _ bX0 bH0=>plot_fun λ _ bR1 bX1 bH1=>plot_fun λT bR2 W hW => ?_;let I:=λj=>bX0 (bR1 (bR2 j));have hI:Plot I:=((bH0.reindex bR1).reindex bR2);let m:=λj=>bX1 (bR2 j);have hm:Plot m:=(bH1.reindex bR2)
 change Plot (λt=>(pi (W t)).ix)
 have:∀ i,G.Small (I i):=m
 simp_rw [pi_ix _ (hW.legal _)]
 exact Transfer.Prog.plot_readType _ _ (Transfer.Prog.plot_push _ _
  (Transfer.Prog.plot_push _ _ (legal_auto Transfer.Prog.empty T) hI)
  ((((legal_pack T).app hI).app hm).app hW))
variable [G.Small I]
def slot (h:Legal W) (i:I) (j:(W i).ix):(pi W).ix :=
 itransport _ _ (pi_ix W h).symm (ISigma.mk i (itransport _ _ (pack_apply W h i).symm j))
def splitSlot (h:Legal W) (z:(pi W).ix):Σ i,(W i).ix :=
 let x:=itransport _ _ (pi_ix W h) z
 ⟨ISigma.fst x,itransport _ _ (pack_apply W h _) (ISigma.snd x)⟩
lemma trPlotRF {T:Probe} {A B:T->NSA.Obj.{0}}
  (e:∀ j,A j=B j) {x:∀ j,A j} (hx:Plot x) :
  Plot (λj=>itransport _ _ (e j) (x j)):=by
 have eq:=funext e
 subst B
 simpa only [itransport_eq] using hx
lemma legal_slot:Legal (@slot G):=by
 refine legal_fun λP I hI=>plot_fun λQ u X hX=>plot_fun λR v m hm =>
  plot_fun λS w a ha=>plot_fun λU x i hi=>plot_fun λT y j hj => ?_
 have pk:=(((legal_pack R).app ((hI.reindex u).reindex v)).app hm).app (hX.reindex v)
 exact trPlotRF (λq=>(pi_ix _ (a (x (y q)))).symm) (Transfer.Prog.plot_read _ _ _
  (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _
  (Transfer.Prog.plot_push _ _ (legal_auto Transfer.Prog.empty T)
   (((((hI.reindex u).reindex v).reindex w).reindex x).reindex y))
   (((pk.reindex w).reindex x).reindex y)) (hi.reindex y))
   (trPlotRF (λq=>(pack_apply _ (a (x (y q))) (i (y q))).symm) hj)))
lemma legal_splitSlot:Legal (@splitSlot G):=by
 refine legal_fun λP I hI=>plot_fun λQ u X hX=>plot_fun λR v m hm =>
  plot_fun λS w a ha=>plot_fun λU x z hz => ?_
 have h:=(((hI.reindex u).reindex v).reindex w).reindex x
 have pk:=(((((legal_pack R).app ((hI.reindex u).reindex v)).app hm).app (hX.reindex v)).reindex w).reindex x
 have hp:=trPlotRF (λj => @pi_ix G _ (X (v (w (x j)))) (m (w (x j))) (a (x j))) hz
 have he:=Transfer.Prog.plot_push PUnit.{1} (λ _=>Type) (legal_auto Transfer.Prog.empty U) h
 let Z:=λj=>itransport _ _ (@pi_ix G _ (X (v (w (x j)))) (m (w (x j))) (a (x j))) (z j)
 have hx:Plot (λj=>ISigma.fst (Z j)) :=
  Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ he pk) hp)
 have hy:Plot (λj=>ISigma.snd (Z j)) :=
  Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ he pk) hp)
 exact plot_sigma_mk (γ:=λq i=>NSA.Obj.El (X (v (w (x q))) i).ix) hx (trPlotRF (λq => @pack_apply G _ (X (v (w (x q)))) (m (w (x q))) (a (x q)) (ISigma.fst (Z q))) hy)
lemma tr_tr {A B:NSA.Obj.{0}} (e:A=B) (e':B=A) (x:A) :
  itransport _ _ e' (itransport _ _ e x)=x:=by
 cases e;simp [itransport_eq]
@[simp] theorem slot_splitSlot (h:Legal W) (z:(pi W).ix) :
  slot W h (splitSlot W h z).1 (splitSlot W h z).2=z:=by
 unfold slot splitSlot;dsimp only;rw [tr_tr,ISigma.eta,tr_tr]
@[simp] theorem splitSlot_slot (h:Legal W) (i:I) (j:(W i).ix) :
  splitSlot W h (slot W h i j)=⟨i,j⟩:=by
 let f:∀ i,pack W i->Σ i,(W i).ix:=λi j=>⟨i,itransport _ _ (pack_apply W h i) j⟩
 let F (x:ISigma (pack W)):=f (ISigma.fst x) (ISigma.snd x)
 change F (itransport _ _ (pi_ix W h) (slot W h i j))=_
 rw [slot,tr_tr]
 unfold F
 rw [ISigma.apply_mk f]
 simp [f,tr_tr]
lemma slot_cases (h:Legal W) (z:(pi W).ix):∃ i j,z=slot W h i j :=
 ⟨_,_,(slot_splitSlot ..).symm⟩
@[simp] theorem slot_inj (h:Legal W) (i:I) (j k:(W i).ix) :
  slot W h i j=slot W h i k↔j=k :=
 .intro (λe=>by simpa using congrArg (splitSlot W h) e) (congrArg _)
lemma slot_ne (h:Legal W) {i i':I} (ne:i≠i') (j j') :
  slot W h i j≠slot W h i' j' :=
 λe=>ne (by simpa using congrArg (λz=>(splitSlot W h z).1) e)
end
end Little
namespace Hom
variable {X Y:C.Obj}
lemma splice_dim (f:(HX.Hom X Y)) (U:X.Sub) (V:Y.Sub) :
  (U⊓f.preimage V).dim+(f.image U⊔V).dim=U.dim+V.dim:=by
 have e:=f.leak_image U V
 rw [Obj.Sub.leak_eq,Obj.Sub.leak] at e
 linarith
lemma id_preimage (U:X.Sub):(id X).preimage U=U:=by apply Obj.Sub.ext;intro;simp
lemma id_image (U:X.Sub):(id X).image U=U:=by apply Obj.Sub.ext;intro;simp [mem_image]
end Hom
namespace Obj.Sub
variable {X:C.Obj} (U V:X.Sub) (I:NSA.Obj.{0}) [G.Small I]
lemma pow_top:(⊤ : X.Sub).pow I = ⊤ := pi_top (by exact legalK _)
lemma pow_inf:(U⊓V).pow I=U.pow I⊓V.pow I:=pi_inf (legalK _) (legalK _) (legalK _)
lemma pow_sup:(U⊔V).pow I=U.pow I⊔V.pow I:=pi_sup (legalK _) (legalK _) (legalK _)
end Sub
end Obj
end HX
end RankCircuits
end NumberTheory
end OAI
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open OAI.NumberTheory.RankCircuits.NSA
namespace OAI.NumberTheory.RankCircuits.HX
open NSA Growth HX
variable {G:Scale} {κ:Sig G} {C:HX G κ} {s:Obs G}
variable {X Y Z:C.Obj} {I J:NSA.Obj.{0}} [G.Small I] [G.Small J]
variable {T:C.Obj}
lemma Obj.Lucid.pow (X:C.Obj) [X.Lucid] (I:NSA.Obj.{0}) [G.Small I] :
  (X.pow I).Lucid:=⟨by
 rw [Obj.pi_den,den X]
 apply Zone.ext;intro y
 rw [Zone.mem_pi (hW:=legalK _) (hU:=legalK _)]
 simp only [Zone.mem_bot]
 exact ⟨λh=>Pin.pi_ext (hW:=legalK _) λi=>by simp [h],by rintro rfl;simp⟩⟩
def Spell.double {f:(HX.Hom X Y)} {g:(HX.Hom Z T)} (p:Spell f) (q:Spell g) :
  Spell (f.prod g) :=
 (p.comp (fst ..)).pair (q.comp (snd ..))
set_option synthInstance.maxSize 2048 in
lemma Spell.legal_double:Legal (@double G κ C):=by
 refine legal_fun λP X hX=>plot_fun λQ v Y hY=>plot_fun λR w Z hZ =>
  plot_fun λS x T hT=>plot_fun λU y f hf=>plot_fun λV z g hg =>
  plot_fun λW b p hp=>plot_fun λA c q hq => ?_
 have i:=((((((hX.reindex v).reindex w).reindex x).reindex y).reindex z).reindex b).reindex c
 have j:=(((((hY.reindex w).reindex x).reindex y).reindex z).reindex b).reindex c
 have k:=((((hZ.reindex x).reindex y).reindex z).reindex b).reindex c
 have l:=(((hT.reindex y).reindex z).reindex b).reindex c
 have m:=((hf.reindex z).reindex b).reindex c
 have n:=(hg.reindex b).reindex c
 have a:=((Obj.legal_prod A).app i).app k
 have r:=((Hom.legal_fst A).app i).app k
 have s:=((Hom.legal_snd A).app i).app k
 exact (((((((legal_pair A).app a).app j).app l).app
  (((((Hom.legal_comp A).app a).app i).app j).app m |>.app r)).app
  (((((Hom.legal_comp A).app a).app k).app l).app n |>.app s)).app
  ((((((((legal_comp A).app a).app i).app j).app r).app m).app (hp.reindex c)).app
   (((legal_fst A).app i).app k))).app
  ((((((((legal_comp A).app a).app k).app l).app s).app n).app hq).app
   (((legal_snd A).app i).app k))
def Spell.raise {f:(HX.Hom X Y)} (p:Spell f) (I:NSA.Obj.{0}) [G.Small I] :
  Spell (f.pow I) :=
 block (v:=λ _=>f) (λ _=>p) (by exact legalK _) (by exact legalK _) (by exact legalK _)
structure Fold (X Y:C.Obj) where
 iso:(HX.Obj.Iso X Y)
 sp:Spell iso.hom
 sp':Spell iso.symm.hom
namespace Fold
variable (p:Fold X Y)
private lemma mono [Y.Lucid] {f:(HX.Hom X Y)} (a:Spell f)
  {w:∀ {A},C.Zone A->G.R} (hw:IsWeight (@w)) (U:X.Sub) :
  w (f.image U).zone<=w U.zone:=by
 rw [←a.hom,Descends.zone_image,Obj.Lucid.den Y]
 simpa using hw.image_le U.zone a.val
lemma weight [X.Lucid] [Y.Lucid] {w:∀ {A},C.Zone A->G.R} (hw:IsWeight (@w)) (U:X.Sub) :
  w (p.iso.image U).zone=w U.zone:=by
 refine le_antisymm (mono p.sp hw U) ?_
 simpa using mono p.sp' hw (p.iso.image U)
def refl (X:C.Obj):Fold X X :=
 ⟨Obj.Iso.refl _,Spell.id _,(Spell.id _).move (by simp;rfl)⟩
def trans (q:Fold Y Z):Fold X Z :=
 ⟨p.iso.trans q.iso,q.sp.comp p.sp,(p.sp'.comp q.sp').move (by simp;rfl)⟩
def combine {f:(HX.Hom X Y)} {g:(HX.Hom Y X)} (a:Spell f) (b:Spell g)
  (l:∀ x:X.El ⊤, g (f x)=x)
  (r:∀ y:Y.El ⊤, f (g y)=y):Fold X Y :=
 let e:(HX.Obj.Iso X Y):=⟨f,Hom.bijective_of_inverse g l r⟩
 ⟨e,a,b.move <| Hom.ext λy=>by
  simpa using congrArg (λt=>e.symm t) (show e (g y)=y from r y)⟩
def prod (q:Fold Z T):Fold ((HX.Obj.prod X Z)) ((HX.Obj.prod Y T)) :=
 combine (p.sp.double q.sp) (p.sp'.double q.sp') (by intro;simp) (by intro;simp)
def pow (I:NSA.Obj.{0}) [G.Small I]:Fold (X.pow I) (Y.pow I) :=
 combine (p.sp.raise I) (p.sp'.raise I)
  (λ _=>Obj.El.pi_ext λ _=>by simp)
  (λ _=>Obj.El.pi_ext λ _=>by simp)
@[simp] theorem prod_apply (q:Fold Z T) (x:((HX.Obj.prod X Z)).El s) :
  (p.prod q).iso x=(p.iso x.fst).pair (q.iso x.snd):=by
 change (p.iso.hom.prod q.iso.hom) x=_
 simp
@[simp] theorem pow_apply (x:(X.pow I).El s) (i:I) :
  ((p.pow I).iso x).eval i=p.iso (x.eval i):=by
 change ((p.iso.hom.pow I) x).eval i=_
 simp
@[simp] theorem trans_iso (q:Fold Y Z):(p.trans q).iso=p.iso.trans q.iso:=rfl
private lemma evalSF (X:C.Obj) {I:NSA.Obj.{0}} [G.Small I] :
  Legal (λi:I=>Spell.eval (λ _:I=>X) i) :=
 legal_fun λT _ h =>
  ((((Spell.legal_eval T).app (legal_auto I T)).app (plot_proof λ _ => ‹G.Small I›)).app
   (legalK (X:=I.El) X T)).app h
private lemma evalDSF (X Y:C.Obj) (I:NSA.Obj.{0}) [G.Small I] :
  Legal (λi:I=>(Spell.eval (λ _=>X) i).double (Spell.eval (λ _=>Y) i)) :=
 legal_fun λT _ h =>
  ((((((((Spell.legal_double T).app (legal_auto (X.pow I) T)).app (legal_auto X T)).app
  (legal_auto (Y.pow I) T)).app (legal_auto Y T)).app ((Obj.evalFR X).map h)).app
  ((Obj.evalFR Y).map h)).app ((evalSF X).map h)).app ((evalSF Y).map h)
private lemma evalSSF (X:C.Obj) (I J:NSA.Obj.{0}) [G.Small I] [G.Small J] (i:I) :
  Legal (λj:J=>(Spell.eval (λ _=>X) i).comp (Spell.eval (λ _=>X.pow I) j)) :=
 legal_fun λT _ h =>
  (((((((Spell.legal_comp T).app (legal_auto ((X.pow I).pow J) T)).app (legal_auto (X.pow I) T)).app
  (legal_auto X T)).app ((Obj.evalFR _).map h)).app (legal_auto (Hom.eval (λ _=>X) i) T)).app
  (legal_auto (Spell.eval (λ _=>X) i) T)).app ((evalSF _).map h)
private lemma evalHSF (X:C.Obj) (I J:NSA.Obj.{0}) [G.Small I] [G.Small J] :
  Legal (λi:I=>Hom.pi (λj:J=>(Hom.eval (λ _=>X) i).comp (Hom.eval (λ _=>X.pow I) j))) :=
 legal_fun λT _ h =>
  (((((Hom.legal_pi T).app (legal_auto J T)).app (plot_proof λ _ => ‹G.Small J›)).app
   (legal_auto ((X.pow I).pow J) T)).app (legalK (X:=J.El) X T)).app
   (plot_fun λP u _ k=>(((((Hom.legal_comp P).app (legal_auto ((X.pow I).pow J) P)).app
   (legal_auto (X.pow I) P)).app (legal_auto X P)).app ((Obj.evalFR X).map (h.reindex u))).app
    ((Obj.evalFR _).map k))
private lemma evalPSF (X:C.Obj) (I J:NSA.Obj.{0}) [G.Small I] [G.Small J] :
  Legal (λi:I=>Spell.pi (λj:J=>(Spell.eval (λ _=>X) i).comp
   (Spell.eval (λ _=>X.pow I) j)) (legalK _) (evalSSF X I J i)) :=
 legal_fun λT _ h =>
  ((((((((Spell.legal_pi T).app (legal_auto J T)).app (legal_auto ((X.pow I).pow J) T)).app
   (legalK (X:=J.El) X T)).app (plot_proof λ _ => ‹G.Small J›)).app
   (plot_fun λP u _ k=>(((((Hom.legal_comp P).app (legal_auto ((X.pow I).pow J) P)).app
   (legal_auto (X.pow I) P)).app (legal_auto X P)).app ((Obj.evalFR X).map (h.reindex u))).app
    ((Obj.evalFR _).map k))).app
   (plot_fun λP u _ k=>(((((((Spell.legal_comp P).app (legal_auto ((X.pow I).pow J) P)).app
   (legal_auto (X.pow I) P)).app (legal_auto X P)).app ((Obj.evalFR _).map k)).app
    ((Obj.evalFR X).map (h.reindex u))).app ((evalSF X).map (h.reindex u))).app
     ((evalSF _).map k))).app (plot_proof λ _=>legalK _)).app (plot_proof λ _=>evalSSF X I J _)
def prodPow (X Y:C.Obj) (I:NSA.Obj.{0}) [G.Small I] :
    Fold (((HX.Obj.prod X Y)).pow I) ((HX.Obj.prod (X.pow I) (Y.pow I))) where
  iso:=X.prodPow Y I
  sp:=((Spell.fst X Y).raise I).pair ((Spell.snd X Y).raise I)
  sp':=(Spell.pi (λi:I=>(Spell.eval (λ _=>X) i).double
    (Spell.eval (λ _=>Y) i)) (legalK _) (evalDSF X Y I)).move
      (Hom.ext λ _=>Obj.El.pi_ext λi=>by simp (disch:=(first | assumption | exact legalK _ | exact Obj.eprod2FR X Y I)))
def swapSpell (X:C.Obj) (I J:NSA.Obj.{0}) [G.Small I] [G.Small J] :
    Spell (X.powSwap I J).hom :=
  (Spell.pi (λi:I=>Spell.pi (λj:J =>
    (Spell.eval (λ _=>X) i).comp (Spell.eval (λ _=>X.pow I) j)) (legalK _) (evalSSF X I J i)) (legalK _) (evalPSF X I J)).move
    (Hom.ext λ _=>Obj.El.pi_ext λi=>Obj.El.pi_ext λj=>by simp (disch:=(first | assumption | exact legalK _ | exact evalHSF X I J | exact Obj.ecompFR (legalK _) (Obj.evalFR _))))
def powSwap (X:C.Obj) (I J:NSA.Obj.{0}) [G.Small I] [G.Small J] :
  Fold ((X.pow I).pow J) ((X.pow J).pow I) :=
 ⟨_,swapSpell X I J,(swapSpell X J I).move (by simp)⟩
end Fold
end HX
namespace HX.Hom
open OAI.NumberTheory.RankCircuits NSA HX HX.Obj
variable {G:Scale} {kx:HX.Sig G} {C:HX G kx} {X Y:C.Obj}
lemma Links.kernel {f:(HX.Hom X Y)} {a:(HX.Hom X X)} {b:(HX.Hom Y Y)}
   (h:f.Links a b) (hf:f.Bijective) :
   a.ker.dim=b.ker.dim:=by
 rw [← hf.1.dim_image];congr 1
 apply Obj.Sub.ext;intro y
 rw [mem_image,mem_ker]
 simp only [mem_ker]
 constructor
 · rintro ⟨x,hx,rfl⟩
   rw [← h.app,hx,apply_zero]
 · obtain ⟨x,rfl⟩:=hf.2 y
   intro e
   refine ⟨x,hf.1 ?_,rfl⟩
   rw [h.app,e,apply_zero]
variable (I:NSA.Obj.{0}) [G.Small I]
abbrev many (a:(HX.Hom X Y)):=Hom.block (λ _:I=>a)
@[simp] theorem eval_many (a:(HX.Hom X Y)) {s} (x:((HX.Obj.pi (λ _:I=>X))).El s) (i) :
 (many I a x).eval i=a (x.eval i):=Hom.eval_block (g:=λ _=>a) (legalK _) (legalK _) (legalK _)
lemma Links.many_maps {a:(HX.Hom X X)} {b:(HX.Hom Y Y)} {f:(HX.Hom X Y)}
  (h:f.Links a b):(many I f).Links (many I a) (many I b):=by
 unfold Links;apply Hom.ext;intro;apply El.pi_ext;intro;simp [h.app]
lemma Links.many_pi {f:I->(HX.Hom X Y)} {a:(HX.Hom X X)} {b:(HX.Hom Y Y)}
    (h:∀ i,(f i).Links a b) (hf:Legal f:=by assumption) :
    (Hom.pi f).Links a (many I b):=by
  unfold Links;apply Hom.ext;intro x;apply El.pi_ext;intro i;simp (disch:=(first | assumption | exact legalK _)) [(h i).app]
lemma kernel_many (a:(HX.Hom X Y)) :
  (many I a).ker.dim=G.res (hcard I)*a.ker.dim:=by
 rw [many,ker_block (g:=λ _=>a),Obj.Sub.dim_pi (λ _=>a.ker),Scale.sum_const] <;> exact legalK _
instance [X.Lucid]:Lucid (no_index ((HX.Obj.pi (λ _:I=>X)))):=⟨by
 rw [pi_den,Lucid.den];simp <;> exact legalK _⟩
instance [X.Whole]:Whole (no_index ((HX.Obj.pi (λ _:I=>X)))) where
 le U:=by
  rw [pi_num (by exact legalK _)]
  apply Zone.le_iff.mpr
  intro x hx
  rw [Zone.mem_pi] <;> try exact legalK _
  intro i
  exact Whole.le X _ (Zone.act_mem_image (Knobs.eval _ i) hx)
variable [X.Whole] [Y.Whole]
lemma byMap_many (f:kx.Arr X.wire Y.wire) :
  ((HX.Obj.pi (λ _:I=>X))).byMap ((HX.Obj.pi (λ _:I=>Y))) (Knobs.block λ _=>f) =
   many I (X.byMap Y f) :=
 Descends.hom_block (λ _=>X.descends Y f) (legalK _) (legalK _) (legalK _)
lemma byMap_pair {Z:C.Obj} [Z.Whole]
  (i:kx.Arr X.wire Y.wire) (j:kx.Arr X.wire Z.wire) :
  X.byMap _ (i.pair j)=(X.byMap Y i).pair (X.byMap Z j):=by
 apply Hom.ext;intro;apply El.raw_inj.mp;simp
lemma weight_many (a:(HX.Hom X Y)) {w:∀ {A},C.Zone A->G.R} (hw:IsWeight (@w))
    (h:w a.graph.zone=0) :
    w (many I a).graph.zone=0:=by
  let p:=(Knobs.block λ _:I=>Knobs.fst X.wire Y.wire).pair
      (Knobs.block λ _:I=>Knobs.snd X.wire Y.wire)
  let u:=many I (Hom.fst X Y)
  let v:=many I (Hom.snd X Y)
  have wire:((HX.Obj.pi (λ _:I=>(HX.Obj.prod X Y)))).byMap _ p=u.pair v:=by
    unfold p
    rw [byMap_pair,byMap_many,byMap_many]
    rfl
  let Gs:=Obj.Sub.pi λ _:I=>a.graph
  have e:(many I a).graph=(u.pair v).image Gs:=by
    apply Obj.Sub.ext;intro x
    rw [mem_image]
    constructor
    · intro hx
      have t:many I a x.fst=x.snd:=by simpa using hx
      have pairL:Legal (λi=>(x.fst.eval i).pair (x.snd.eval i)):=by
        refine legal_fun λT z he => ?_
        have lk {B:C.Obj} (y:(Obj.pi (λ _:I=>B)).El ⊤) :
            Plot (λj=>y.eval (z j)):=by
          exact (((((El.legal_eval T).app (legal_auto I T)).app (plot_proof λ _ => ‹G.Small I›)).app
            (legalK (X:=I.El) B T)).app (legal_auto y T)).app he
        exact ((((El.legal_pair T).app (legal_auto X T)).app (legal_auto Y T)).app
          (lk x.fst)).app (lk x.snd)
      refine ⟨El.pi (λi=>(x.fst.eval i).pair (x.snd.eval i)), ?_, ?_⟩
      · rw [Obj.Sub.mem_pi] <;> try exact legalK _
        intro i
        simpa (disch:=(first | assumption | exact legalK _ | exact pairL)) using congrArg (λy=>y.eval i) t
      · apply El.ext <;> apply El.pi_ext <;> intro <;> simp (disch:=(first | assumption | exact legalK _ | exact pairL)) [u,v]
    · rintro ⟨y,hy,rfl⟩
      suffices many I a (u y)=v y by simpa using this
      rw [Obj.Sub.mem_pi] at hy <;> try exact legalK _
      apply El.pi_ext;intro i
      simpa [u,v] using hy i
  rw [e,← wire,zone_byMap_image]
  refine le_antisymm ((hw.image_le _ _).trans ?_) (hw.nonneg _)
  rw [Obj.Sub.zone_pi (U:=λ _:I=>a.graph),hw.pi (λ _:I=>a.graph.zone) (hW:=legalK _) (hU:=legalK _)] <;> try exact legalK _
  simp [h,Scale.sum_const]
end RankCircuits.HX.Hom
end OAI.NumberTheory
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
variable {G L:Scale} {kx:Sig G} {ky:Sig L} {C:HX G kx} {D:HX L ky}
variable {X Y Z:C.Obj} {x y z:D.Obj}
variable {t:Tune G L}
namespace Portal
variable [C.Rolls] [D.Rolls]
variable {a:Portal t X x} {b:Portal t Y y} {c:Portal t Z z}
variable {F:(HX.Hom X Y)} {f:(HX.Hom x y)} {U U':X.Sub} {u u':x.Sub}
variable {V:Y.Sub} {v:y.Sub}
lemma Gentle.mono (h:b.Gentle) (m:a.Maps b F f) (e:F.Injective) :
  a.Gentle where
 roll hU k:=by
  simpa only [← Hom.image_roll,e.preimage_image,(m.mono e).preimage_image]
   using m.preimage (h.roll (m.image hU) k)
 back hU k:=by
  simpa only [Hom.preimage_back,e.preimage_image,(m.mono e).preimage_image]
   using m.preimage (h.back (m.image hU) k)
lemma Gentle.epi (h:a.Gentle) (m:a.Maps b F f) (e:F.Surjective) :
  b.Gentle where
 roll hV k:=by
  simpa only [Hom.image_roll,e.image_preimage,(m.epi e).image_preimage]
   using m.image (h.roll (m.preimage hV) k)
 back hV k:=by
  simpa only [← Hom.preimage_back,e.image_preimage,(m.epi e).image_preimage]
   using m.image (h.back (m.preimage hV) k)
lemma Gentle.obj (h:a.Gentle) (k:a.Matches U u):k.obj.Gentle :=
 h.mono k.inc U.inc_injective
lemma Gentle.quo (h:a.Gentle) (k:a.Matches U u):k.quo.Gentle :=
 h.epi k.proj U.proj_surjective
lemma Gentle.free (h:a.Gentle) (k:a.Matches U u)
  {B s M m} (d:t.Fix B s) (n:t.Span M m) (p:U.Free B M) :
  u.Free s m where
 nonneg:=t.fix0.le d p.nonneg
 dim_roll r:=by
  obtain ⟨R,hR⟩:=t.lift_fix r
  exact (h.roll k hR).dim.eq (((d.sub (hR.max t.fix0)).max t.fix0).times n)
   (p.dim_roll R)
end Portal
end Low
end EllipticRank
end NumberTheory
end OAI
end
