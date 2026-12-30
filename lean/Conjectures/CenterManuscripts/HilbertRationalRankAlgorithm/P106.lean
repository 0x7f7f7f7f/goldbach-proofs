import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P103
/- SPDX-License-Identifier: Apache-2.0
Modified for this proof from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
CGandGameEngineLearner/goldbach-proofs@e1d01966a06688ad52742408695dc1c57c922722
and cadamcat/tate-shafarevich-finiteness-lean4@7f684fc5d47bc2c0db67b59a84d9485c237994bf.
https://www.apache.org/licenses/LICENSE-2.0 -/
noncomputable section
namespace OAI.NumberTheory.RFS.Square
open Filter Topology Conjectures.Bsd.SeedC03.HeckeWeil.AR OAI.NumberTheory.RankCircuits
open Stage Stage.Obj Tower WC WC.Bundle
variable {D:Script} {S:Square D} [TapeTheory]
variable {s:S.menu} {X Y:S.tape.Cut} {f:D.R}
variable {d w w' r:ℝ} {u:FinPlace D.K}
namespace Show
variable (h:S.Show)
include h
private lemma fuse (hx:S.Frugal S.tape X) (hy:S.Frugal S.tape Y) (hf:f.Good D.n) :
  let K:=X⊓(S.tape.act f).comap Y
  let I:=(S.tape.act f).map X⊔Y
  (S.Frugal S.tape K/\S.Frugal S.tape I) ∧
  ∀ s,S.pic s K=S.pic s X⊓((S.slot s).vert f).comap (S.pic s Y):=by
 intro K I
 let P:=λs=>S.pic s X⊓((S.slot s).vert f).comap (S.pic s Y)
 have le (s):S.pic s K<=P s :=
  le_inf (S.pic_mono s inf_le_left)
   ((Obj.Hom.gc ..).mp (S.vert_pic s hf ((Obj.Hom.gc ..).mpr inf_le_right)))
 have total (s):len (P s)+len (S.pic s I)=s.val.width*(len K+len I):=by
  unfold K I P
  rw [S.pic_image s hx.1 hy.1 hf,Obj.Hom.len_grade,Obj.Hom.len_grade,
   h.len_pic hx s,h.len_pic hy s,mul_add]
 obtain ⟨hk,hi⟩:=h.frugal_pair (X:=K) (Y:=I) (hx.1.inf (hy.1.comap hf))
  ((hx.1.map hf).sup hy.1)
  (λs=>(add_le_add (len_mono (le s)) le_rfl).trans_eq (total s))
 refine ⟨⟨hk,hi⟩,λs=>eq_of_len_eq (le s) ?_⟩
 apply add_right_cancel (b:=len (S.pic s I))
 rw [total,h.len_pic hk s,h.len_pic hi s,mul_add]
lemma core:S.Core (S.Frugal S.tape) (λs X=>S.scene (S.tape.sat X) s):=by
 suffices S.Core (S.Frugal S.tape) S.pic from this
 exact
  { adm:=λhx=>hx.1.adm
    bot:=⟨S.tape.small_bot,λs=>by
     change len (S.pic s ⊥)<=_
     simp [S.pic_bot]⟩
    top:=⟨S.tape.small_top,λs=>by
     rw [S.tape.len_top,mul_one]
     exact (len_mono le_top).trans_eq ((Obj.len_top _).trans (S.slot_vol s))⟩
    grade hx hy _ hf:=(h.fuse hx hy hf).1
    show_grade s _ _ hx hy _ hf :=
     ⟨(h.fuse hx hy hf).2 s,S.pic_image s hx.1 hy.1 hf⟩
    split s _ hx:=S.split_pic s hx.1.adm
    len_branch s σ _ hx:=(h.len_branch hx s σ).trans (by ring)
    cal_branch s σ X hx :=
     h.radial (S.tape.sat X) σ (λz=>h.len_branch hx z σ)
      (λz=>(S.stable_pic z hx.1.adm).branch σ) s }
end Show
end OAI.NumberTheory.RFS.Square
end
noncomputable section
namespace OAI.NumberTheory
namespace RFS.Area
open OAI.NumberTheory.RankCircuits Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter Topology
variable {D:Script} {S:Square D} [TapeTheory]
open Stage.Obj
omit [TapeTheory] in
lemma joint_le (h:S.Show) {W} (F:Fleet S.menu W) {X:(S.V W).obj.Cut}
  (Y:∀ i,(S.slot (F.tag i)).obj.Cut)
  (k:∀ i,(S.ev (F.tag i) W).map X<=Y i) :
  len X <= ∑ i,len (Y i):=by
 have hi:Function.Injective (Hom.pi (λi=>S.ev (F.tag i) W)) :=
  (injective_iff_map_eq_zero _).mpr (λx hx =>
   h.joint F.tag F.apart F.width.symm x (λi=>congrFun hx i))
 rw [← Hom.len_map_of_injective hi X, <- Cut.len_pi Y]
 exact len_mono (Hom.map_le.mpr (λ _ hx i=>k i ((S.ev (F.tag i) W).map_mem hx)))
namespace Trial
open WC
variable (T:Trial S)
def Book (t x:ℝ):Prop :=
 ∀ r:ℝ,r<x -> ∀ᶠ W in atTop, ∃ P:S.menu->Prop,
  (∀ᶠ s in T.low W,P s) ∧
  ∀ F:Fleet S.menu W,(∀ i,P (F.tag i)) →
   ∃ X:∀ i,(S.slot (F.tag i)).obj.Cut,
    (∀ i,(T.charged (F.tag i) W).Good (X i)) ∧
    r*W <= ∑ i,T.cash W t (F.tag i) (X i)
lemma close {t x} (h:∀ ε:ℝ,0<ε->T.Book t (x-ε)):T.Book t x :=
 λr hr=>h _ (half_pos (sub_pos.mpr hr)) r (by linarith)
lemma start (t):T.Book t 0:=by
 intro r hr
 filter_upwards [eventually_ge_atTop 0] with W hw
 refine ⟨λ _=>True,eventually_true _,λF _=>⟨_,λi=>(T.charged _ _).good_bot,?_⟩⟩
 refine le_trans (mul_nonpos_of_nonpos_of_nonneg hr.le hw) (le_of_eq ?_)
 symm
 apply Finset.sum_eq_zero
 intro i _
 exact show T.cash W t (F.tag i) ⊥ = 0 by
  unfold cash
  rw [(T.charged (F.tag i) W).price_bot]
  simp
lemma cash_next (W t u s X) :
 T.cash W u s X=T.cash W t s X+(u-t)*len X:=by unfold cash;ring
lemma step {t x u y} (ht:0<=t) (h:T.Book t x) (hu:t<=u)
  (hy:y<=x+(u-t)*len (T.bank t)) :
  T.Book u y:=by
 intro r hr
 let ε:=(y-r)/3
 have he:0<ε:=by unfold ε;linarith
 have hc:r-(x-ε)+ε<(u-t)*len (T.bank t):=by unfold ε;linarith
 filter_upwards [h _ (sub_lt_self x he),eventually_gt_atTop 0,eventually_ge_atTop (t+T.mu),
  ((T.tendsto_bank t).const_mul (u-t)).eventually (le_mem_nhds hc)]
  with W h₀ hw hw' hi
 obtain ⟨P,hP,hp⟩:=h₀
 refine ⟨_,hP.and (T.update ht hw' he),λF hF => ?_⟩
 obtain ⟨X,hX,hx⟩:=hp F (λi=>(hF i).1)
 choose Y hY hy k using λi=>(hF i).2 (X i) (hX i)
 refine ⟨Y,hY,?_⟩
 have j:=mul_le_mul_of_nonneg_left (joint_le T.showData F Y hy) (sub_nonneg.mpr hu)
 have b:=Finset.sum_le_sum (s:=Finset.univ) λi _=>k i
 rw [Finset.sum_add_distrib, <- Finset.mul_sum,F.width] at b
 rw [← mul_div_assoc,le_div_iff₀ hw] at hi
 simp only [T.cash_next W t u,Finset.sum_add_distrib, <- Finset.mul_sum]
 linarith only [j,b,hi,hx]
end Trial
end Area
end OAI.NumberTheory.RFS
end
noncomputable section
section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI
namespace NumberTheory
namespace EllipticRank
namespace Geo
open OAI.NumberTheory.RankCircuits NSA Growth HX HX.Obj
open Housing NSA.Lift NSA.Tiny
open scoped Classical
variable {G:Scale} {kx:Sig G} {C:HX G kx}
namespace Console
variable {p:(fixed Stage)} {V:C.Obj} (a:Console p V)
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
private def dens (s:M8 p):(fixed ℝ):=(by refine (im (ad (ad start p) s) _).pick ?_;exact (λρ=>Basket.density ρ.2))
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
private lemma SS (s:M8 p):0<=dens s/\dens s<=1:=by
 let D:=ad (ad start p) s
 have v:Val D (dens s) (a:=λ _=>ℝ) (λρ=>Basket.density ρ.2):=by
  exact dataV (pushV (pushV emptyV here1) here)
 obtain ⟨j,r,hr⟩:=D.ok
 have h:=v.get hr
 exact ⟨(ple (pz j) h).mpr (Filter.Eventually.of_forall λi=>(Basket.density_bound (r i).2).1),
  (ple h (po j)).mpr (Filter.Eventually.of_forall λi=>(Basket.density_bound (r i).2).2)⟩
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
private lemma KI (G:Scale) (s:M8 p):G.Mod (dens s):=Scale.Mod.of_between G.mod_one (SS s).1 (SS s).2
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
private def deficit (s:M8 p):=a.Q7 s - G.res' (dens s) (KI G s)
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
private lemma bounded (s:M8 p) : |a.deficit s| <= 1:=by
 have l:0<=G.res (dens s):=by
  rw [← G.res_zero,Scale.res_le_iff G.mod_zero (KI G s)]
  exact AlmostLE.of_le (SS s).1
 have h:G.res (dens s)<=1:=by
  rw [← G.res_one,Scale.res_le_iff (KI G s) G.mod_one]
  exact AlmostLE.of_le (SS s).2
 have l':0<=a.Q7 s:=Sub.dim_nonneg _
 have h':a.Q7 s<=1:=(Sub.dim_le _).trans_eq a.length
 rw [deficit,Scale.res',abs_le]
 constructor <;> linarith
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
private lemma total_zero:a.deficit (by refine (im (ad start p) _).pick ?_;exact (λρ=>Finset.univ))=0:=by
  rw [deficit,qIQ,Scale.res']
  have e:dens (p:=p) (by refine (im (ad start p) _).pick ?_;exact (λρ=>Finset.univ))=1/2:=by (refine (ask (ad start p) _).use ?_;rintro ⟨_,p⟩);exact Basket.density_all _
  have two:G.Mod 2:=by simpa only [one_add_one_eq_two] using G.mod_one.add G.mod_one
  have nt:¬ G.Tiny 2:=λk=>k (Grow.of_abs_le (by norm_num))
  rw [e,Scale.res_div G.mod_one two nt]
  simp
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
private lemma adds {s t u:M8 p} (e:(pred (ad (ad (ad (ad start p) s) t) u) (λρ=>Basket.Adds ρ.1.1.2 ρ.1.2 ρ.2))) :
  a.deficit u=a.deficit s+a.deficit t:=by
 have den:dens u=dens s+dens t:=by (revert e;refine (ZT (ad (ad (ad (ad start p) s) t) u) _).use ?_;rintro ⟨⟨⟨⟨_,p⟩,s⟩,t⟩,u⟩ e);exact e.sum
 have dim:a.Q7 u=a.Q7 s+a.Q7 t:=by
  apply a.dim_add
  · (revert e;refine (ZT (ad (ad (ad (ad start p) s) t) u) _).use ?_;rintro ⟨⟨⟨⟨_,p⟩,s⟩,t⟩,u⟩ e);exact e.cover
  · (revert e;refine (ZT (ad (ad (ad (ad start p) s) t) u) _).use ?_;rintro ⟨⟨⟨⟨_,p⟩,s⟩,t⟩,u⟩ e);exact e.disj
 unfold deficit Scale.res'
 rw [den,Scale.res_add (KI G s) (KI G t),dim]
 abel
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
private lemma twin {s t:M8 p} (e:(pred (ad (ad (ad start p) s) t) (λρ=>Finset.card ρ.1.2=Finset.card ρ.2))) :
  a.deficit s=a.deficit t:=by
 have den:dens s=dens t:=by
  (revert e;refine (ask (ad (ad (ad start p) s) t) _).use ?_;rintro ⟨⟨⟨_,p⟩,s⟩,t⟩ e)
  rw [Basket.density,Basket.density,e]
 have dim:a.Q7 s=a.Q7 t:=a.trade (by (revert e;refine (ask (ad (ad (ad start p) s) t) _).use ?_;rintro ⟨⟨⟨_,p⟩,s⟩,t⟩ e);exact Basket.exchange e)
 unfold deficit Scale.res'
 rw [den,dim]
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
private lemma advance {s t u:M8 p} (e:(pred (ad (ad (ad (ad start p) s) t) u) (λρ=>Basket.Advance ρ.1.1.2 ρ.1.2 ρ.2))) :
    a.deficit u - a.deficit t=a.deficit s:=by
  have step :
      (∃ v:M8 p,(pred (ad (ad (ad start p) s) v) (λρ=>Finset.card ρ.1.2=Finset.card ρ.2))/\(pred (ad (ad (ad (ad start p) t) v) u) (λρ=>Basket.Adds ρ.1.1.2 ρ.1.2 ρ.2))) ∨
      (∃ w v:M8 p,(pred (ad (ad (ad start p) w) v) (λρ=>Finset.card ρ.1.2=Finset.card ρ.2))/\(pred (ad (ad (ad (ad start p) u) v) s) (λρ=>Basket.Adds ρ.1.1.2 ρ.1.2 ρ.2)) ∧
        (pred (ad (ad (ad start p) t) w) (λρ=>Basket.Adds ρ.1.2 ρ.2 Finset.univ))):=by
    (revert e;refine (ZT (ad (ad (ad (ad start p) s) t) u) _).use ?_;rintro ⟨⟨⟨⟨_,p⟩,s⟩,t⟩,u⟩ e)
    rcases e with h | ⟨v,h,g⟩
    · exact .inl h
    · exact .inr ⟨tᶜ,v,h,g,Basket.adds_compl t⟩
  rcases step with ⟨v,h,g⟩ | ⟨w,v,h,g,j⟩
  · rw [a.adds g,a.twin h];abel
  · have k:a.deficit (by refine (im (ad start p) _).pick ?_;exact (λρ=>Finset.univ))=a.deficit t+a.deficit w :=
      a.adds (by (revert j;refine (ask (ad (ad (ad start p) t) w) _).use ?_;rintro ⟨⟨⟨_,p⟩,t⟩,w⟩ j);exact j)
    rw [a.total_zero,a.twin h] at k
    rw [a.adds g]
    linarith
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
private lemma qr6 (s:M8 p):a.deficit s=0:=by
 have seq:∃ f:(Arr (fixed ℕ) ((obj (ad start p) (λρ=>Basket ρ.2)))),
    (pred (ad (ad (ad start p) s) f) (λ(ρ:(ρ:(ρ:(_:Unit)×Stage)×Basket ρ.2)×(ℕ->Basket ρ.1.2))=>∀ (i:ℕ),Basket.Advance ρ.1.2 (ρ.2 i) (ρ.2 (i+1)))):=by
   (refine (ask (ad (ad start p) s) _).use ?_;rintro ⟨⟨_,p⟩,s⟩)
   choose g hg using Basket.exists_advance s
   exact ⟨λi=>g^[i] s,λi=>by dsimp only;rw [Function.iterate_succ_apply'];exact hg _⟩
 obtain ⟨f,h⟩:=seq
 refine qjR (λi=>a.deficit (f i)) ?_ (λ _=>a.bounded _) _ ?_
 · unfold deficit Q7;exact λI=>plot_fun λJ r x a_1=>Plot.app (Plot.app (Scale.legal_sub J) (Plot.app (Plot.app (Sub.legal_dim J) (legal_auto V J)) (Plot.app (legal_view a J) (Transfer.Prog.plot_read ((ρ:(_:PUnit.{1})×Stage)×Basket ρ.2) (λρ=>Scope ρ.1.2) (λρ=>Basket.roof ρ.2) (Transfer.Prog.plot_push ((_:PUnit.{1})×Stage) (λρ=>Basket ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (λρ=>Stage) (fixed Stage) Transfer.Prog.empty p) J) (Plot.app (legal_ieval_const f J) ‹Plot x›)))))) (Plot.app (Plot.app (Scale.legal_res' J) (Transfer.Prog.plot_read ((ρ:(_:PUnit.{1})×Stage)×Basket ρ.2) (λρ=>ℝ) (λρ=>Basket.density ρ.2) (Transfer.Prog.plot_push ((_:PUnit.{1})×Stage) (λρ=>Basket ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (λρ=>Stage) (fixed Stage) Transfer.Prog.empty p) J) (Plot.app (legal_ieval_const f J) ‹Plot x›)))) (plot_proof λi=>KI G (ieval f (x i))))
 · intro i;apply a.advance
   (revert h;refine (ask (ad (ad (ad (ad start p) s) f) i) _).use ?_;rintro ⟨⟨⟨⟨_,p⟩,s⟩,f⟩,i⟩ h);exact h i
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
lemma size (M:V6 p):(a.TK M).dim=G.res (by refine (im (ad (ad start p) M) _).pick ?_;exact (λρ=>stake ρ.2)):=by
  have e:dens (p:=p) (by refine (im (ad (ad start p) M) _).pick ?_;exact (λρ=>Basket.load ρ.2))=(by refine (im (ad (ad start p) M) _).pick ?_;exact (λρ=>stake ρ.2)):=by
    (refine (ask (ad (ad start p) M) _).use ?_;rintro ⟨⟨_,p⟩,M⟩);exact Basket.density_load _
  rw [←e,a.qS1]
  exact sub_eq_zero.mp (a.qr6 _)
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
lemma sized (M:V6 p) {d:(fixed ℝ)} (e:(pred (ad (ad (ad start p) M) d) (λρ=>stake ρ.1.2=ρ.2))) :
  (a.TK M).dim=G.res d:=by
 rw [a.size]
 congr 1;(revert e;refine (ask (ad (ad (ad start p) M) d) _).use ?_;rintro ⟨⟨⟨_,p⟩,M⟩,d⟩ e);exact e
end Console
end Geo
namespace Geo
open OAI.NumberTheory.RankCircuits NSA Growth HX HX.Obj
open Housing NSA.Lift
open scoped Classical
variable {G:Scale} {kx:Sig G} {C:HX G kx}
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
abbrev F3 (p:(fixed Stage)):Type:=(obj (ad start p) (λρ=>Recipe ρ.2))
namespace Console
variable {p:(fixed Stage)} {V:C.Obj} (a:Console p V)
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
def run (r:F3 p) (f:Steps p):=a.play (by refine (im (ad (ad (ad start p) r) f) _).pick ?_;exact (λρ=>Recipe.table ρ.1.2 ρ.2))
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
lemma legal_run:Legal a.run:=by unfold run;exact λI=>plot_fun λJ r x a_1=>plot_fun λJ_1 r x_1 a_2=>Plot.app (legal_play a J_1) (Transfer.Prog.plot_read ((ρ:(ρ:(_:PUnit.{1})×Stage)×Recipe ρ.2)×Step ρ.1.2) (λρ=>Stock.Table (Stage.stock ρ.1.1.2)) (λρ=>Recipe.table ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ:(_:PUnit.{1})×Stage)×Recipe ρ.2) (λρ=>Step ρ.1.2) (Transfer.Prog.plot_push ((_:PUnit.{1})×Stage) (λρ=>Recipe ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (λρ=>Stage) (fixed Stage) Transfer.Prog.empty p) J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›))
variable (r:F3 p) (f:Steps p)
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
lemma run_congr {r t:F3 p} (h:(pred (ad (ad (ad start p) r) t) (λρ=>ρ.1.2=ρ.2))):a.run r f=a.run t f:=by
 congr 1;(revert h;refine (ask (ad (ad (ad start p) r) t) _).use ?_;rintro ⟨⟨⟨_,p⟩,r⟩,t⟩ h);exact h
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
lemma run_add {r t v:F3 p} (h:(pred (ad (ad (ad (ad (ad start p) v) f) r) t) (λρ=>Recipe.table ρ.1.1.1.2 ρ.1.1.2=Recipe.table ρ.1.2 ρ.1.1.2+Recipe.table ρ.2 ρ.1.1.2))) :
  a.run v f=a.run r f+a.run t f:=by
 apply a.play_add;(revert h;refine (ask (ad (ad (ad (ad (ad start p) v) f) r) t) _).use ?_;rintro ⟨⟨⟨⟨⟨_,p⟩,v⟩,f⟩,r⟩,t⟩ h)
 exact ⟨r.gate _,t.gate _,v.gate _,h⟩
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
lemma cross {f g f' g':Steps p} (d:(pred (ad (ad (ad (ad (ad start p) f) g) f') g') (λρ=>Diamond ρ.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2))) :
  (a.run r g').comp (a.run r f)=(a.run r f').comp (a.run r g):=by
 apply a.square;(revert d;refine (ask (ad (ad (ad (ad (ad (ad start p) f) g) f') g') r) _).use ?_;rintro ⟨⟨⟨⟨⟨⟨_,p⟩,f⟩,g⟩,f'⟩,g'⟩,r⟩ d)
 exact ⟨r.gate _,r.gate _,r.gate _,r.gate _,r.square _ d⟩
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
def wave (n:(fixed ℤ)):=a.chip (by refine (im (ad (ad start p) n) _).pick ?_;exact (λρ=>rotor ρ.1.2 ρ.2))
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
lemma qQ2:Legal a.wave:=by unfold wave;exact λI=>plot_fun λJ r x a_1=>Plot.app (legal_chip a J) (Transfer.Prog.plot_read ((_:(_:PUnit.{1})×Stage)×ℤ) (λρ=>ChipScalar ρ.1.2) (λρ=>rotor ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_:PUnit.{1})×Stage) (λρ=>ℤ) (legal_auto (Transfer.Prog.push PUnit.{1} (λρ=>Stage) (fixed Stage) Transfer.Prog.empty p) J) ‹Plot x›))
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
lemma run_lock (n):(a.run r f).comp (a.wave n)=(a.wave n).comp (a.run r f):=by
 apply a.swap;(refine (ask (ad (ad (ad (ad start p) r) f) n) _).use ?_;rintro ⟨⟨⟨⟨_,p⟩,r⟩,f⟩,n⟩)
 exact ⟨r.gate _,r.gate _,rotor.scalar .., rotor.scalar .., r.lock ..⟩
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
lemma phase {r t:F3 p} (n:(fixed ℤ)) (h:(pred (ad (ad (ad (ad start p) t) r) n) (λρ=>ρ.1.1.2=Recipe.offset ρ.1.2 ρ.2))) :
  a.run t f=(a.wave n).comp (a.run r f):=by
 apply a.post;(revert h;refine (ask (ad (ad (ad (ad (ad start p) t) r) n) f) _).use ?_;rintro ⟨⟨⟨⟨⟨_,p⟩,t⟩,r⟩,n⟩,f⟩ h);dsimp only at h ⊢; rw [h]
 exact ⟨r.gate _,rotor.scalar ..,(r.post ..).symm⟩
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
lemma oR {P:Window p} (h:(pred (ad (ad start p) P) (λρ=>Rotates ρ.2))) (n) :
  (a.wave n).image (a.view P)<=a.view P:=by
 apply a.chip_sends;(revert h;refine (ask (ad (ad (ad start p) P) n) _).use ?_;rintro ⟨⟨⟨_,p⟩,P⟩,n⟩ h)
 exact ⟨rotor.scalar .., h.sends _⟩
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
lemma wave_zero:a.wave 0 = .id V :=
 a.chip_identity (by (refine (ask (ad start p) _).use ?_;rintro ⟨_,p⟩);exact rotor.zero _)
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
lemma zNi (m n):a.wave (m+n)=(a.wave m).comp (a.wave n):=by
 apply a.chip_mul
 (refine (ask (ad (ad (ad start p) m) n) _).use ?_;rintro ⟨⟨⟨_,p⟩,m⟩,n⟩);exact ⟨rotor.scalar .., rotor.scalar .., rotor.add ..⟩
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
lemma zNo [Track p G] (n:(fixed ℤ)):a.wave ((meter p G).N*n) = .id V:=by
 have e:(meter p G).N=(by refine (im (ad start p) _).pick ?_;exact (λρ=>2*ρ.2.half)):=Track.turn.symm
 rw [e]
 apply a.chip_identity
 (refine (ask (ad (ad start p) n) _).use ?_;rintro ⟨⟨_,p⟩,n⟩)
 exact rotor.period ..
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
lemma wave_half [Track p G]:a.wave (((meter p G).N/2:(fixed ℕ)):(fixed ℤ)) = -Hom.id V:=by
 have e:(meter p G).N=(by refine (im (ad start p) _).pick ?_;exact (λρ=>2*ρ.2.half)):=Track.turn.symm
 rw [e, <-a.wave_zero]
 apply eq_neg_of_add_eq_zero_left
 rw [←a.chip_zero (u:=(by refine (im (ad start p) _).pick ?_;exact (λρ=>0))) (by (refine (ask (ad start p) _).use ?_;rintro ⟨_,p⟩);rfl)]
 symm
 apply a.chip_add
 (refine (ask (ad start p) _).use ?_;rintro ⟨_,p⟩)
 refine ⟨rotor.scalar ..,rotor.scalar ..,Scalar.zero,?_⟩
 change 0=rotor p ((2*p.half/2:ℕ):ℤ)+rotor p 0
 rw [show 2*p.half/2=p.half by omega,rotor.half,rotor.zero,neg_add_cancel]
end Console
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
abbrev Points (p:(fixed Stage)):NSA.Obj:=(obj (ad start p) (λρ=>Node ρ.2))
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
abbrev K9 (p:(fixed Stage)):NSA.Obj:=(obj (ad start p) (λρ=>Flash ρ.2))
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
def aperture {p:(fixed Stage)} (P:Window p) (l:IPred (Points p)) :
 Window p:=(by refine (im (ad (ad (ad start p) P) l) _).pick ?_;exact λρ=>focus ρ.1.2 ρ.2)
namespace Console
variable {p:(fixed Stage)} {V:C.Obj} (a:Console p V)
variable (P:Window p)
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
def zoom (l:IPred (Points p)) :=
 (a.view P).inc.preimage (a.view (aperture P l))
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
lemma legal_zoom:Legal (a.zoom P):=by unfold zoom;exact λI=>plot_fun λJ r x a_1=>Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_preimage J) (legal_auto (Sub.obj (view a P)) J)) (legal_auto V J)) (legal_auto (Sub.inc (view a P)) J)) (Plot.app (legal_view a J) (Transfer.Prog.plot_read ((ρ:(ρ:(_:PUnit.{1})×Stage)×Scope ρ.2)×(Node ρ.1.2->Prop)) (λρ=>Scope ρ.1.1.2) (λρ=>focus ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ:(_:PUnit.{1})×Stage)×Scope ρ.2) (λρ=>Node ρ.1.2->Prop) (legal_auto (Transfer.Prog.push ((_:PUnit.{1})×Stage) (λρ=>Scope ρ.2) (Transfer.Prog.readType ((_:PUnit.{1})×Stage) (λρ=>Scope ρ.2) (Transfer.Prog.push PUnit.{1} (λρ=>Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (λρ=>Stage) (fixed Stage) Transfer.Prog.empty p) P) J) a_1)))
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
lemma Rr (l) :
  (a.view P).inc.image (a.zoom P l)=a.view (aperture P l):=by
 rw [zoom,Hom.image_preimage,Sub.inc_range]
 exact inf_eq_right.mpr (a.view_mono (by (refine (ask (ad (ad (ad start p) P) l) _).use ?_;rintro ⟨⟨⟨_,p⟩,P⟩,l⟩);exact λ _=>And.left))
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
lemma zPy (l):(a.zoom P l).dim=(a.view (aperture P l)).dim:=by
 rw [← Rr,(a.view P).inc_injective.dim_image]
open IPred
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
def screen:SAM.Screen (Points p) (a.view P).obj where
 atSet:=a.zoom P
 legal_atSet:=a.legal_zoom _
 full:=by
  have e:aperture P fullP=P:=by
   (refine (ask (ad (ad start p) P) _).use ?_;rintro ⟨⟨_,p⟩,P⟩);funext;exact propext (and_iff_left trivial)
  rw [zoom,e]
  apply HX.Obj.Sub.ext;intro x;simp
 empty:=by
  have k:a.view (aperture P emptyP) = ⊥ :=
   a.view_bot (by (refine (ask (ad (ad start p) P) _).use ?_;rintro ⟨⟨_,p⟩,P⟩);exact λ _=>And.right)
  rw [←Sub.dim_eq_zero,a.zPy,k,Sub.dim_bot]
 cap {u v t} h:=by
  have e:a.view (aperture P t)=a.view (aperture P u)⊓a.view (aperture P v):=by
   apply a.view_inf;(revert h;refine (ask (ad (ad (ad (ad (ad start p) t) u) v) P) _).use ?_;rintro ⟨⟨⟨⟨⟨_,p⟩,t⟩,u⟩,v⟩,P⟩ h)
   intro i
   dsimp only at h
   simp only [focus,h]
   tauto
  rw [zoom,e,Hom.preimage_inf]
  rfl
 cup {u v t} h:=by
  have e:a.view (aperture P t)=a.view (aperture P u)⊔a.view (aperture P v):=by
   apply a.view_sup;(revert h;refine (ask (ad (ad (ad (ad (ad start p) t) u) v) P) _).use ?_;rintro ⟨⟨⟨⟨⟨_,p⟩,t⟩,u⟩,v⟩,P⟩ h)
   intro i
   dsimp only at h
   simp only [focus,h]
   tauto
  rw [← (a.view P).inc_injective.preimage_image (a.zoom P u⊔a.zoom P v),
   Hom.image_sup,Rr,Rr,←e]
  rfl
variable [track:Track p G]
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
def beat:SAM.Beat (meter p G) V where
 w:=a.wave
 legal_w:=a.qQ2
 zero:=a.wave_zero
 add:=a.zNi
 half:=a.wave_half
 period:=a.zNo
 two_ker:=a.odd
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
def TX (h:(pred (ad (ad start p) P) (λρ=>Rotates ρ.2))):SAM.Beat (meter p G) (a.view P).obj where
 w n:=(a.wave n).subMap _ _ (a.oR h n)
 legal_w:=by exact λI=>plot_fun λJ r x a_1=>Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_subMap J) (legal_auto V J)) (legal_auto V J)) (Plot.app (qQ2 a J) a_1)) (legal_auto (view a P) J)) (legal_auto (view a P) J)) (plot_proof λi=>oR a h (x i))
 zero:=by
  apply HX.Hom.ext;intro x;apply (a.view P).inc_injective
  simp [a.wave_zero]
 add m n:=by
  apply HX.Hom.ext;intro x;apply (a.view P).inc_injective
  simp [a.zNi]
 period n:=by
  apply HX.Hom.ext;intro x;apply (a.view P).inc_injective
  simp [a.zNo]
 half:=by
  apply HX.Hom.ext;intro x;apply (a.view P).inc_injective
  simp [a.wave_half]
 two_ker:=by
  apply bot_unique;rw [Sub.le_iff]
  intro x hx
  rw [Sub.mem_bot, <- Sub.inc_eq_zero, <- Sub.mem_bot, <- a.odd]
  rw [Hom.mem_ker,Hom.add_apply,Hom.id_apply] at hx ⊢
  rw [← Hom.apply_add,hx,Hom.apply_zero]
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
@[simp] theorem zES (h n) (x:(a.view P).obj.El ⊤) :
  (a.view P).inc ((a.TX P h).w n x)=a.wave n ((a.view P).inc x) :=
 Hom.inc_subMap _ _ _ (a.oR h n) _
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
lemma zET (h l):(a.TX P h).Stable (a.zoom P l):=by
 intro n
 rw [Hom.image_le_iff,zoom]
 simp only [Hom.mem_preimage,zES]
 exact λ _ hx=>Hom.map_mem
  (a.oR (P:=aperture P l) (by (revert h;refine (ask (ad (ad (ad start p) P) l) _).use ?_;rintro ⟨⟨⟨_,p⟩,P⟩,l⟩ h);exact h.focus _) n) hx
end Console
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
abbrev L8 (p:(fixed Stage)):=HFin (bands p)
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
abbrev Tests (p:(fixed Stage)):=HFin (tests p)
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
abbrev TH (p:(fixed Stage)):=(Arr (K9 p) (fixed ℤ))
variable {p:(fixed Stage)}
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
def EP (f:Steps p):(Arr (Points p) ((Arr (L8 p) (fixed ℝ)))):=(by refine (im (ad (ad start p) f) _).pick ?_;exact (λρ=>Step.zh0 ρ.2))
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
def ZV (f:Steps p):(Arr (Points p) ((Arr (L8 p) (fixed ℝ)))):=(by refine (im (ad (ad start p) f) _).pick ?_;exact (λρ=>Step.posZ ρ.2))
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
def FP (p:(fixed Stage)):(Arr (K9 p) ((Arr (L8 p) (fixed ℝ)))):=(by refine (im (ad start p) _).pick ?_;exact (λ _=>zh2))
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
def s8 (f:Steps p):Window p:=(by refine (im (ad (ad start p) f) _).pick ?_;exact (λρ=>Seat (Step.input ρ.2)))
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
def oN (f:Steps p):Window p:=(by refine (im (ad (ad start p) f) _).pick ?_;exact (λρ=>Seat (Step.output ρ.2)))
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
def note (f:Steps p) (s:TH p) (u:IPred (K9 p)):F3 p :=
 (by refine (im (ad (ad (ad (ad start p) f) s) u) _).pick ?_;exact (λρ=>Recipe.filter (Step.solo ρ.1.1.2 ρ.1.2) ρ.2))
namespace Console
variable {V:C.Obj} (a:Console p V)
variable (f:Steps p)
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
abbrev X:=a.view (s8 f)
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
abbrev Z:=a.view (oN f)
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
lemma Li (s u) :
  (a.run (note f s u) f).image (a.X f)<=a.Z f:=by
 apply a.play_sends;(refine (ask (ad (ad (ad (ad start p) f) s) u) _).use ?_;rintro ⟨⟨⟨⟨_,p⟩,f⟩,s⟩,u⟩)
 exact ⟨Recipe.gate .., λ _ _ _ e _=>(f.Qo _ _ e).1.2⟩
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
def shift (s:TH p) (u:IPred (K9 p)):(HX.Hom ((a.X f).obj) ((a.Z f).obj)) :=
 Hom.subMap _ _ _ (a.Li f s u)
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
@[simp] theorem xX (s u) (x:(a.X f).obj.El ⊤) :
  (a.Z f).inc (a.shift f s u x)=a.run (note f s u) f ((a.X f).inc x) :=
 Hom.inc_subMap _ _ _ (a.Li f s u) x
private def swift {p:Stage} (f:Step p) (x:Node p) (y:Flash p) (z:Node p) :=
 ∀ i, |f.zh0 x i - (f.posZ z i+zh2 y i)| <= p.e.s^2
private def inRange (x:Points p) (y:K9 p) (z:Points p):Prop :=
 (by refine (pred (adFast (adFast (adFast (adFast (adFast start p) f) x) y) z) ?_)
     exact λρ=>swift ρ.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2)
private lemma zlI {Γ:Type} {E:Context Γ}
  {q:Γ->Stage} {F:∀ t,Step (q t)}
  {X Z:∀ t,Node (q t)} {Y:∀ t,Flash (q t)}
  {x z:Points p} {y:K9 p}
  (hp:Val E p (a:=λ _=>Stage) q) (hf:Val E f (a:=λt=>Step (q t)) F)
  (hx:Val E x (a:=λt=>Node (q t)) X) (hy:Val E y (a:=λt=>Flash (q t)) Y)
  (hz:Val E z (a:=λt=>Node (q t)) Z) :
  Rel E (inRange f x y z) (λt=>swift (F t) (X t) (Y t) (Z t)):=by
 let T:=adFast (adFast (adFast (adFast (adFast start p) f) x) y) z
 have md:Model E T.e (λt=>⟨⟨⟨⟨⟨(),q t⟩,F t⟩,X t⟩,Y t⟩,Z t⟩):=by
  refine pushV ?_ hz
  refine pushV ?_ hy
  refine pushV ?_ hx
  refine pushV ?_ hf
  exact pushV emptyV hp
 have R:=propV (p:=by exact λt=>swift t.1.1.1.2 t.1.1.2 t.1.2 t.2) md
 exact R
set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000 in
private lemma zf8 (s:TH p) (u:IPred (K9 p)) (l r:IPred (Points p))
 (k:∀ x,x∈l -> ∀ y,y∈u -> ∀ z,inRange f x y z->z∈r) :
 (a.run (note f s u) f).image (a.view (aperture (s8 f) l)) ≤
  a.view (aperture (oN f) r):=by
 let E:=adFast (adFast (adFast (adFast (adFast start p) f) l) u) r
 have A:Val E (Points p) (λt=>Node t.1.1.1.1.2):=typeV (pushV emptyV (prev (prev (prev (prev here)))))
 have B:Val E (K9 p) (λt=>Flash t.1.1.1.1.2):=typeV (pushV emptyV (prev (prev (prev (prev here)))))
 have pass:pred E (λt=>∀ x,t.1.1.2 x -> ∀ y,t.1.2 y -> ∀ z,swift t.1.1.1.2 x y z->t.2 z):=by
  refine qFi ?_ k
  refine everyV (q:=by exact λt=>t.1.1.1.2 t.2 -> ∀ y,t.1.1.2 y -> ∀ z,swift t.1.1.1.1.2 t.2 y z->t.1.2 z) A (λx => ?_)
  refine impV (Ae (prev A) (prev (prev (prev here))) here) ?_
  refine everyV (q:=by exact λt=>t.1.1.1.2 t.2 -> ∀ z,swift t.1.1.1.1.1.2 t.1.2 t.2 z->t.1.1.2 z) (prev (x:=x) (h:=A) B) (λy => ?_)
  refine impV (Ae (prev (prev B)) (prev (prev (prev here))) here) ?_
  refine everyV (q:=by exact λt=>swift t.1.1.1.1.1.1.2 t.1.1.2 t.1.2 t.2->t.1.1.1.2 t.2) (prev (x:=y) (h:=prev (x:=x) (h:=A) B) (prev A)) (λz => ?_)
  refine impV ?_ (Ae (prev (prev (prev A))) (prev (prev (prev here))) here)
  let E3:=extend (extend (extend E x A) y (prev B)) z (prev (prev A))
  refine zlI (E:=E3) f (q:=λt=>t.1.1.1.1.1.1.1.2)
   (F:=λt=>t.1.1.1.1.1.1.2) (X:=λt=>t.1.1.2)
   (Y:=λt=>t.1.2) (Z:=λt=>t.2) ?_ ?_ ?_ ?_ ?_
  · exact prev (prev (prev (prev (prev (prev (prev here))))))
  · exact prev (prev (prev (prev (prev (prev here)))))
  · exact prev (prev here)
  · exact prev here
  · exact here
 apply a.play_missing
 revert pass
 refine (askFast (adFast E s) _).use ?_
 intro t h
 exact ⟨Recipe.gate _ t.1.1.1.1.2,Step.zA3 t.1.1.1.1.2 t.2 t.1.1.2 t.1.1.1.2 t.1.2
  h⟩
set_option maxRecDepth 4096 in
private lemma qJm [track:Track p G] (x:Points p) (y:K9 p) (z:Points p)
  (h:inRange f x y z) (i:L8 p) :
  |EP f x i - (ZV f z i+FP p y i)| <= ((meter p G).M:(fixed ℝ))⁻¹:=by
 refine le_trans ?_ (Track.tolerance (p:=p) (G:=G))
 revert h
 refine (askFast (adFast (adFast (adFast (adFast (adFast (adFast start p) f) x) y) z) i) _).use ?_
 intro t k
 exact k t.2
variable [track:Track p G]
set_option maxHeartbeats 290000 in
set_option maxRecDepth 4096 in
lemma momentum (s:TH p) (u:IPred (K9 p)) (l r:IPred (Points p))
  (h:∀ x,x∈l -> ∀ y,y∈u -> ∀ z,
   (∀ i, |EP f x i - (ZV f z i+FP p y i)| <= ((meter p G).M:(fixed ℝ))⁻¹)->z∈r) :
  (a.shift f s u).image (a.zoom (s8 f) l)<=a.zoom (oN f) r:=by
 have e:(a.run (note f s u) f).image (a.view (aperture (s8 f) l)) ≤
   a.view (aperture (oN f) r):=by
  have k:∀ x,x∈l -> ∀ y,y∈u -> ∀ z,inRange f x y z->z∈r :=
   λx hx y hy z hz=>h x hx y hy z (qJm (G:=G) f x y z hz)
  exact a.zf8 f s u l r k
 rw [Hom.image_le_iff,zoom,zoom]
 intro x hx
 rw [Hom.mem_preimage] at hx ⊢
 rw [a.xX]
 exact Hom.map_mem e hx
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
def rig:SAM.Rig (L8 p) (Tests p) (meter p G) (a.X f).obj (a.Z f).obj where
 A:=Points p
 B:=K9 p
 C':=Points p
 x:=EP f
 y:=FP p
 z:=ZV f
 sx:=a.screen _
 sz:=a.screen _
 u:=a.TX (s8 f) (by (refine (ask (ad (ad start p) f) _).use ?_;rintro ⟨⟨_,p⟩,f⟩);exact f.zrK)
 v:=a.TX (oN f) (by (refine (ask (ad (ad start p) f) _).use ?_;rintro ⟨⟨_,p⟩,f⟩);exact f.zrL)
 stable_x l:=a.zET _ _ l
 stable_z r:=a.zET _ _ r
 shift _:=a.shift f
 legal_shift:=by unfold shift;exact λI=>plot_fun λJ r x a_1=>plot_fun λJ_1 r x a_2=>plot_fun λJ r x_1 a_3=>Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_subMap J) (legal_auto V J)) (legal_auto V J)) (Plot.app (Plot.app (legal_run a J) (Transfer.Prog.plot_read ((ρ:(ρ:(ρ:(_:PUnit.{1})×Stage)×Step ρ.2)×(Flash ρ.1.2->ℤ))×(Flash ρ.1.1.2->Prop)) (λρ=>Recipe ρ.1.1.1.2) (λρ=>Recipe.filter (Step.solo ρ.1.1.2 ρ.1.2) ρ.2) (Transfer.Prog.plot_push ((ρ:(ρ:(_:PUnit.{1})×Stage)×Step ρ.2)×(Flash ρ.1.2->ℤ)) (λρ=>Flash ρ.1.1.2->Prop) (Transfer.Prog.plot_push ((ρ:(_:PUnit.{1})×Stage)×Step ρ.2) (λρ=>Flash ρ.1.2->ℤ) (legal_auto (Transfer.Prog.push ((_:PUnit.{1})×Stage) (λρ=>Step ρ.2) (Steps p) (Transfer.Prog.push PUnit.{1} (λρ=>Stage) (fixed Stage) Transfer.Prog.empty p) f) J) (Plot.app (Plot.asLegal ‹Plot x› J) (Plot.app (legal_ieval_const r J) (plot_id J)))) ‹Plot x_1›))) (legal_auto f J))) (legal_auto (X a f) J)) (legal_auto (Z a f) J)) (plot_proof λi=>Li a f (x (ieval r i)) (x_1 i))
 lock _ s u n:=by
  apply HX.Hom.ext;intro x;apply (a.Z f).inc_injective
  simp only [Hom.comp_apply,xX,zES]
  simpa using Hom.congr (a.run_lock (note f s u) f n) ((a.X f).inc x)
 plus _ s {u v w} h disj:=by
  have e:a.run (note f s w) f=a.run (note f s u) f+a.run (note f s v) f:=by
   apply a.run_add;(revert h disj;refine (ask (ad (ad (ad (ad (ad (ad start p) w) u) v) f) s) _).use ?_;rintro ⟨⟨⟨⟨⟨⟨_,p⟩,w⟩,u⟩,v⟩,f⟩,s⟩ h disj)
   exact Recipe.plus _ _ h disj
  apply HX.Hom.ext;intro x;apply (a.Z f).inc_injective
  simp [e]
 phase _ s t u j h:=by
  have e:a.run (note f t u) f=(a.wave j).comp (a.run (note f s u) f):=by
   apply a.phase;(revert h;refine (ask (ad (ad (ad (ad (ad (ad start p) u) t) s) j) f) _).use ?_;rintro ⟨⟨⟨⟨⟨⟨_,p⟩,u⟩,t⟩,s⟩,j⟩,f⟩ h)
   exact f.zA4 _ _ h
  apply HX.Hom.ext;intro x;apply (a.Z f).inc_injective
  simp [e]
 momentum _:=a.momentum f
end Console
end Geo
namespace Geo
open OAI.NumberTheory.RankCircuits NSA Growth HX HX.Obj
open Housing NSA.Lift
open scoped Classical
variable {G:Scale} {kx:Sig G} {C:HX G kx}
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
def gap (p:(fixed Stage)) (G:Scale) (k:ℕ):=1/(G.res (Abar p))^k
variable {p:(fixed Stage)}
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
def rate (f:Steps p):(fixed ℝ):=(by refine (im (ad (ad start p) f) _).pick ?_;exact (λρ=>Rise.beta (Step.r ρ.2)))
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
def keep (f:Steps p):(Arr (Tests p) (IPred (Points p))):=(by refine (im (ad (ad start p) f) _).pick ?_;exact (λρ=>Step.theta ρ.2))
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
def good (f:Steps p):IPred (Points p):=(by refine (im (ad (ad start p) f) _).pick ?_;exact (λρ=>Step.ok ρ.2))
set_option maxHeartbeats 560000 in
set_option maxRecDepth 4096 in
lemma reads (f:Steps p) (d:Tests p):SAM.Reads (reso p) (EP f) (good f) (keep f d):=by
 refine ⟨(obj (ad start p) (λρ=>Rise.Stamp ρ.2)), ?_,(by refine (im (ad (ad (ad start p) f) d) _).pick ?_;exact (λρ=>Step.scan ρ.1.2 ρ.2)),bands p, ?_⟩
 · (refine (ask (ad start p) _).use ?_;rintro ⟨_,p⟩);infer_instance
 refine ⟨?_, ?_, ?_, ?_, ?_⟩
 · refine (ask (ad start p) _).use ?_
   rintro ⟨_,p⟩
   change (Nat.card (Rise.Stamp p):ℝ)<=p.precision
   rw [Nat.card_eq_fintype_card]
   exact Rise.stamp_bound p
 · refine (ask (ad start p) _).use ?_
   rintro ⟨_,p⟩
   change (p.e.d:ℝ)<=p.precision
   rw [p.cast_d,p.precision_eq,p.cast_A,←pow_mul]
   exact pow_le_pow_right₀ p.N1 (by decide)
 · intro x _ y _
   refine (askFast (adFast (adFast (adFast (adFast (adFast start p) f) d) x) y) _).use ?_
   intro t
   exact Step.start t.1.1.1.2 t.1.1.2 t.1.2 t.2
 · intro t ht _
   have ex:∃ i:L8 p,hval i=t:=by
    revert ht
    refine (ask (ad (ad start p) t) _).use ?_
    rintro ⟨⟨_,p⟩,t⟩ ht
    exact ⟨⟨t,ht⟩,rfl⟩
   obtain ⟨i,rfl⟩:=ex
   refine ⟨i, ?_⟩
   intro x hx y hy ex ey zjY
   have e:=ex.trans ey.symm
   revert hx hy e zjY
   refine (askFast (adFast (adFast (adFast (adFast (adFast (adFast start p) f) d) i) x) y) _).use ?_
   intro t hx hy zjY e
   exact Step.next t.1.1.1.1.2 t.1.1.1.2 t.1.1.2 (x:=t.1.2) (y:=t.2) hx hy e zjY
 · intro x _ y _ e h
   revert e h
   refine (askFast (adFast (adFast (adFast (adFast (adFast start p) f) d) x) y) _).use ?_
   intro t e h
   have eq:=Step.final t.1.1.1.2 (d:=t.1.1.2) (x:=t.2)
   exact eq.mpr (λhn=>(Step.final t.1.1.1.2 (d:=t.1.1.2) (x:=t.1.2)).mp h (e.trans hn))
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
lemma qpo (f:Steps p):(cols f:(fixed ℝ))<=rate f*Rows p:=by
 (refine (ask (ad (ad start p) f) _).use ?_;rintro ⟨⟨_,p⟩,f⟩);exact f.r.cols_le
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
def weight {p:(fixed Stage)} (m:V6 p):(fixed ℝ):=(by refine (im (ad (ad start p) m) _).pick ?_;exact λρ=>stake ρ.2)
namespace Track
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
lemma zNx (m:V6 p) :
  0<=weight m/\weight m<=1/2:=by
 (refine (ask (ad (ad start p) m) _).use ?_;rintro ⟨⟨_,p⟩,m⟩)
 simpa using p.stake_rule m
lemma weight_mod (m:V6 p) (G:Scale):G.Mod (weight m) :=
 Scale.Mod.of_between G.mod_one (zNx m).1 ((zNx m).2.trans (by norm_num))
lemma GY (p:fixed Stage):3<=Abar p:=by
 (refine (ask (ad start p) _).use ?_;rintro ⟨_,p⟩)
 exact (by norm_num:(3:ℝ)<=2^40).trans p.A_big
lemma WL (p:fixed Stage):1<=Abar p :=
 (by norm_num:(1:Hy ℝ)<=3).trans (GY p)
lemma A_pos (p:fixed Stage):0<Abar p :=
 zero_lt_one.trans_le (WL p)
variable (p:fixed Stage) (G:Scale) [Track p G]
lemma zpR:3<=G.res (Abar p):=by
 have hm:G.Mod 3:=by
  convert (G.mod_one.add G.mod_one).add G.mod_one using 1
  norm_num
 simpa using (Scale.res_le_iff hm (A_mod p G)).mpr (AlmostLE.of_le (GY p))
lemma KW:1<=G.res (Abar p) :=
 (by norm_num:(1:G.R)<=3).trans (zpR p G)
lemma iH:0<G.res (Abar p) :=
 zero_lt_one.trans_le (KW p G)
lemma zp1:G.res (Rows p)=(G.res (Abar p))^64:=by
 rw [rows_rule,Scale.res_pow (A_mod p G)]
lemma zNz (m:V6 p) (n:ℕ) (h:weight m<=1/(Abar p)^n) :
  G.res (weight m)<=gap p G n:=by
 rw [gap,le_div_iff₀ (pow_pos (iH p G) _),←Scale.res_pow (A_mod p G),
  <-Scale.res_mul (weight_mod m G) ((A_mod p G).pow n),←G.res_one,
  Scale.res_le_iff ((weight_mod m G).mul ((A_mod p G).pow n)) G.mod_one]
 exact AlmostLE.of_le ((le_div_iff₀ (pow_pos (A_pos p) n)).mp h)
lemma kQ (m n:ℕ) :
  (G.res (Abar p))^m*gap p G (m+n)=gap p G n:=by
 rw [gap,gap,pow_add,←mul_div_assoc]
 exact mul_div_mul_left _ _ (pow_ne_zero m (iH p G).ne')
lemma kE {m n:ℕ} (h:m<=n):gap p G n<=gap p G m :=
 one_div_le_one_div_of_le (pow_pos (iH p G) m)
  (pow_le_pow_right₀ (KW p G) h)
lemma gap_nonneg (m:ℕ):0<=gap p G m :=
 div_nonneg zero_le_one (pow_nonneg (iH p G).le _)
lemma te (n:ℕ):3*gap p G (n+1)<=gap p G n:=by
 have e:=kQ p G 1 n
 rw [pow_one,Nat.add_comm] at e
 exact (mul_le_mul_of_nonneg_right (zpR p G) (gap_nonneg p G _)).trans_eq e
lemma qpn (f:Steps p):G.Mod (cols f) :=
 Scale.Mod.of_between (rows_mod p G) (trop_hnatCast _) (cols_rule f)
end Track
namespace Console
variable {V:C.Obj} (a:Console p V) (f:Steps p)
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
lemma NL (m:V6 p) {P:Window p} (e:(pred (ad (ad (ad start p) P) m) (λρ=>ρ.1.2=Seat ρ.2))) :
  (a.view P).dim=G.res (weight m):=by
 rw [show a.view P=a.TK m by unfold TK;congr 1;(revert e;refine (ask (ad (ad (ad start p) P) m) _).use ?_;rintro ⟨⟨⟨_,p⟩,P⟩,m⟩ e);exact e]
 exact a.sized m (by (refine (ask (ad (ad start p) m) _).use ?_;rintro ⟨⟨_,p⟩,m⟩);rfl)
variable [Track p G]
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
private lemma qTG :
  (a.X f).obj.dim - (a.zoom (s8 f) (good f)).dim<=gap p G 99:=by
 let m:V6 p:=(by refine (im (ad (ad start p) f) _).pick ?_;exact (λρ=>Step.lost ρ.2 (Step.suite ρ.2)))
 have e:=a.dim_add (P:=aperture (s8 f) (good f))
  (Q:=(by refine (im (ad (ad start p) f) _).pick ?_;exact (λρ=>Seat (Step.lost ρ.2 (Step.suite ρ.2))))) (R:=s8 f)
  (by (refine (ask (ad (ad start p) f) _).use ?_;rintro ⟨⟨_,p⟩,f⟩);change ∀ i,Seat f.input i↔focus (Seat f.input) f.ok i\/Seat (f.lost f.suite) i;rw [←f.qCj];intro i;exact ⟨λh=>(Classical.em _).elim (λg=>Or.inl ⟨h,g⟩) (λg=>Or.inr ⟨h,g⟩),λh=>h.elim And.left And.left⟩)
  (by (refine (ask (ad (ad start p) f) _).use ?_;rintro ⟨⟨_,p⟩,f⟩);change ∀ i,focus (Seat f.input) f.ok i -> ¬ Seat (f.lost f.suite) i;rw [←f.qCj];exact λ _ h g=>g.2 h.2)
 rw [Sub.dim_obj,X,e,a.zPy,add_sub_cancel_left,
  a.NL m (by unfold m;(refine (ask (ad (ad start p) f) _).use ?_;rintro ⟨⟨_,p⟩,f⟩);rfl)]
 have h:weight m<=1/(Abar p)^100:=by
  unfold m;(refine (ask (ad (ad start p) f) _).use ?_;rintro ⟨⟨_,p⟩,f⟩);exact f.lost_bound
 exact (Track.zNz p G m 100 h).trans (Track.kE p G (by decide))
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
lemma input_dim:(a.X f).obj.dim<=gap p G 62:=by
 let m:V6 p:=(by refine (im (ad (ad start p) f) _).pick ?_;exact (λρ=>Step.input ρ.2))
 have h:weight m<=Abar p/Rows p:=by
  unfold m;(refine (ask (ad (ad start p) f) _).use ?_;rintro ⟨⟨_,p⟩,f⟩);exact f.input_stake
 rw [Sub.dim_obj,X,a.NL m (by unfold m;(refine (ask (ad (ad start p) f) _).use ?_;rintro ⟨⟨_,p⟩,f⟩);rfl)]
 apply Track.zNz
 rw [Track.rows_rule] at h
 apply h.trans
 rw [div_le_div_iff₀ (pow_pos (Track.A_pos p) 64) (pow_pos (Track.A_pos p) 62),one_mul,
  <-pow_succ']
 exact pow_le_pow_right₀ (Track.WL p) (by decide)
open IPred
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
private lemma qMv (d:Tests p) :
  a.zoom (s8 f) (keep f d)⊓((a.rig f).bare d).ker = ⊥ := by
 let s:TH p:=iconst _ (0:(fixed ℤ))
 have e:a.view (aperture (s8 f) (keep f d))⊓(a.run (note f s fullP) f).ker = ⊥ := by
  apply a.test_ready
  unfold s;(refine (ask (ad (ad (ad start p) f) d) _).use ?_;rintro ⟨⟨⟨_,p⟩,f⟩,d⟩)
  refine ⟨Recipe.gate .., ?_⟩
  change ∃ g Q,Ready p.e p.stock p.L⁻¹ g/\onGate Q
   (((f.solo 0).filter (λ _=>True)).table f) (focus (Seat f.input) (f.theta d)) =
    p.stock.pre g (diag (focus (Seat f.input) (f.theta d)))
  rw [f.qCl,Recipe.full]
  exact f.zHb _
 apply bot_unique;rw [Sub.le_iff]
 intro x hx
 rw [Sub.mem_bot, <- Sub.inc_eq_zero, <- Sub.mem_bot, <- e,Sub.mem_inf,Hom.mem_ker]
 rw [Sub.mem_inf,Hom.mem_ker,zoom,Hom.mem_preimage] at hx
 have k:a.shift f s fullP x=0:=hx.2
 exact ⟨hx.1,by rw [← a.xX,k,Hom.apply_zero]⟩
set_option maxHeartbeats 560000 in
set_option maxRecDepth 4096 in
def qMu:(a.rig f).Laser (reso p) (rate f) (gap p G 99) where
 bound_x:=by
  change ∀ x i, |EP f x i| <= _
  intro x i
  refine (askFast (adFast (adFast (adFast (adFast start p) f) x) i) _).use ?_
  rintro ⟨⟨⟨⟨_,p⟩,f⟩,x⟩,i⟩
  refine (f.zh1 x i).trans ?_
  change _<=p.precision
  rw [p.precision_eq]
  exact (le_trans (by norm_num) p.A_big).trans (le_self_pow₀ p.A1 (by decide))
 bound_y:=by
  change ∀ y i, |FP p y i| <= _
  intro y i
  refine (askFast (adFast (adFast (adFast start p) y) i) _).use ?_
  rintro ⟨⟨⟨_,p⟩,y⟩,i⟩
  refine (zh3 y i).trans ?_
  change _<=p.precision
  rw [p.precision_eq]
  exact (le_trans (by norm_num) p.A_big).trans (le_self_pow₀ p.A1 (by decide))
 bound_z:=by
  change ∀ z i, |ZV f z i| <= _
  intro z i
  refine (askFast (adFast (adFast (adFast (adFast start p) f) z) i) _).use ?_
  rintro ⟨⟨⟨⟨_,p⟩,f⟩,z⟩,i⟩
  refine (f.zh4 z i).trans ?_
  change _<=p.precision
  rw [p.precision_eq]
  exact (le_trans (by norm_num) p.A_big).trans (le_self_pow₀ p.A1 (by decide))
 dim_x:=(a.input_dim f).trans (by
  rw [Track.reso_rule,Scale.res_pow (Track.A_mod p G)]
  apply le_trans _ (one_le_pow₀ (Track.KW p G))
  simpa [gap] using (Track.kE p G (show 0<=62 by decide)))
 nonneg:=by (refine (ask (ad (ad start p) f) _).use ?_;rintro ⟨⟨_,p⟩,f⟩);linarith [f.r.beta_rule]
 le_one:=by (refine (ask (ad (ad start p) f) _).use ?_;rintro ⟨⟨_,p⟩,f⟩);exact f.r.beta_rule.2
 θ:=keep f
 good:=good f
 coverage:=by
  change ∀ x,x∈good f -> rate f<=SAM.Rig.freq (keep f) x
  (refine (ask (ad (ad start p) f) _).use ?_;rintro ⟨⟨_,p⟩,f⟩);exact f.coverage
 reads:=reads f
 loss d:=by
  change (_ - (a.zoom (s8 f) (good f)).dim) +
   (a.zoom (s8 f) (keep f d)⊓_).dim<=_
  rw [a.qMv,Sub.dim_bot,add_zero]
  exact a.qTG f
end Console
end Geo
namespace Geo
open OAI.NumberTheory.RankCircuits NSA Growth HX HX.Obj
open Housing NSA.Lift
open scoped Classical
variable {G:Scale} {kx:Sig G} {C:HX G kx}
section
variable {p:(fixed Stage)}
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
def front (f:Steps p):Window p:=(by refine (im (ad (ad start p) f) _).pick ?_;exact (λρ=>Seat (Step.head ρ.2)))
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
def ZK (f:Steps p) (j:HFin (cols f)):Ferries p:=(by refine (im (ad (ad (ad start p) f) j) _).pick ?_;exact (λρ=>Step.XC ρ.1.2 ρ.2))
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
def eo (f:Steps p) (i:HFin (Rows p)):Ferries p:=(by refine (im (ad (ad (ad start p) f) i) _).pick ?_;exact (λρ=>Step.CK ρ.1.2 ρ.2))
end
namespace Console
variable {p:(fixed Stage)} {V:C.Obj} (a:Console p V)
variable [track:Track p G]
variable (f:Steps p)
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
abbrev head:=a.view (front f)
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
abbrev Columns:=SAM.Stage (a.X f).obj (cols f)
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
def harness:(HX.Hom (a.Columns f) V) :=
 Hom.copi λj=>(a.liftS (ZK f j)).comp (a.X f).inc
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
lemma Je (j) (x:(a.X f).obj.El ⊤) :
  a.harness f (Hom.single _ j x)=a.liftS (ZK f j) ((a.X f).inc x):=by
 rw [harness,Hom.copi_single (hA:=by exact λI=>plot_fun λJ r x a_1=>legal_auto (Sub.obj (X a f)) J) (hf:=by exact λI=>plot_fun λJ r x a_1=>Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_comp J) (legal_auto (Sub.obj (X a f)) J)) (legal_auto V J)) (legal_auto V J)) (Plot.app (legal_liftS a J) (Transfer.Prog.plot_read ((ρ:(ρ:(_:PUnit.{1})×Stage)×Step ρ.2)×Fin (Rise.cols (Step.r ρ.2))) (λρ=>Switch ρ.1.1.2) (λρ=>Step.XC ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ:(_:PUnit.{1})×Stage)×Step ρ.2) (λρ=>Fin (Rise.cols (Step.r ρ.2))) (legal_auto (Transfer.Prog.push ((_:PUnit.{1})×Stage) (λρ=>Step ρ.2) (Steps p) (Transfer.Prog.push PUnit.{1} (λρ=>Stage) (fixed Stage) Transfer.Prog.empty p) f) J) ‹Plot x›)))) (legal_auto (Sub.inc (X a f)) J)),Hom.comp_apply]
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
lemma qGK (i:HFin (cols f)) :
   (a.backS (ZK f i)).comp (a.harness f)=(a.X f).inc.comp (Hom.eval _ i):=by
 refine Hom.pi_left_ext (hA:=by exact λI=>plot_fun λJ r x a_1=>legal_auto (Sub.obj (X a f)) J) ?_
 intro j
 apply HX.Hom.ext;intro x
 simp only [Hom.comp_apply,a.Je,Hom.eval_apply]
 rw [←Hom.comp_apply]
 by_cases e:i=j
 · subst j
   rw [a.back_lift (P:=s8 f) _ (by (refine (ask (ad (ad (ad start p) f) i) _).use ?_;rintro ⟨⟨⟨_,p⟩,f⟩,i⟩);exact f.zhe _),Hom.eval_single_self (hA:=by exact λI=>plot_fun λJ r x a_1=>legal_auto (Sub.obj (X a f)) J)]
   exact a.mem_view.mp ((a.X f).inc_mem x)
 · rw [a.separates _ _ (by
    (revert e;refine (ask (ad (ad (ad (ad start p) f) i) j) _).use ?_;rintro ⟨⟨⟨⟨_,p⟩,f⟩,i⟩,j⟩ e)
    exact λ _ h g=>e (f.zhf _ _ _ h g)),Hom.eval_single_of_ne (hA:=by exact λI=>plot_fun λJ r x a_1=>legal_auto (Sub.obj (X a f)) J) e]
   simp
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
lemma qGL:(a.harness f).Injective:=by
 rw [Hom.injective_iff]
 intro x hx
 apply HX.Obj.El.pi_ext;intro i
 have e:=Hom.congr (a.qGK f i).symm x
 simpa [hx] using e
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
lemma qGO:(a.harness f).range<=a.head f:=by
 suffices h:(a.proj (front f)).comp (a.harness f)=a.harness f by
  rw [←Hom.image_top,Hom.image_le_iff];intro x _
  exact a.mem_view.mpr (by simpa using Hom.congr h x)
 refine Hom.pi_left_ext (hA:=by exact λI=>plot_fun λJ r x a_1=>legal_auto (Sub.obj (X a f)) J) ?_
 intro j
 apply HX.Hom.ext;intro x
 simp only [Hom.comp_apply,a.Je]
 apply a.mem_view.mp
 have sub:(a.liftS (ZK f j)).range<=a.head f :=
  a.lift_range _ (by (refine (ask (ad (ad (ad start p) f) j) _).use ?_;rintro ⟨⟨⟨_,p⟩,f⟩,j⟩);exact f.zhd _)
 exact Sub.le_iff.mp sub (Hom.apply_mem_range ..)
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
lemma qGM:(a.harness f).range=a.head f:=by
 apply Sub.eq_of_le_of_dim_ge (a.qGO f)
 rw [← Hom.rank,(a.qGL f).rank]
 unfold Columns SAM.Stage head X
 rw [Obj.dim_pi (hA:=by exact λI=>plot_fun λJ r x a_1=>legal_auto (Sub.obj (X a f)) J) (λ _:HFin (cols f)=>(a.X f).obj),Scale.sum_const,hcard_hFin,Sub.dim_obj]
 let m:V6 p:=(by refine (im (ad (ad start p) f) _).pick ?_;exact (λρ=>Step.input ρ.2))
 let k:V6 p:=(by refine (im (ad (ad start p) f) _).pick ?_;exact (λρ=>Step.head ρ.2))
 have e:weight k=cols f*weight m:=by
   unfold k m;(refine (ask (ad (ad start p) f) _).use ?_;rintro ⟨⟨_,p⟩,f⟩);exact f.qG1
 rw [a.NL k (by unfold k;(refine (ask (ad (ad start p) f) _).use ?_;rintro ⟨⟨_,p⟩,f⟩);rfl),a.NL m (by unfold m;(refine (ask (ad (ad start p) f) _).use ?_;rintro ⟨⟨_,p⟩,f⟩);rfl),
   e,Scale.res_mul (Track.qpn p G f) (Track.weight_mod m G)]
end Console
section
variable {p:(fixed Stage)}
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
abbrev Choir (p:(fixed Stage)):=SAM.Choir (L8 p) (Tests p) (Rows p)
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
abbrev ZH (p:(fixed Stage)):NSA.Obj:=(obj (ad start p) (λρ=>rF ρ.2))
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
def KH (c:Choir p):ZH p :=
 (by refine (im (ad (ad start p) c) _).pick ?_;exact (λρ i j y=>if h:i<Stage.rows ρ.1.2 then ((ρ.2 ⟨i,h⟩ j).2) (zh2 y) else 0))
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
def zMd (f:Steps p) (t:ZH p):F3 p:=(by refine (im (ad (ad (ad start p) f) t) _).pick ?_;exact (λρ=>Step.amp ρ.1.2 ρ.2))
end
namespace Console
variable {p:(fixed Stage)} {V:C.Obj} (a:Console p V)
variable [track:Track p G]
variable (f:Steps p) (c:Choir p)
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
def sing (t:ZH p):=a.run (zMd f t) f
omit track in
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
lemma qQi:Legal a.sing:=by unfold sing;exact λI=>plot_fun λJ r x a_1=>plot_fun λJ_1 r x_1 a_2=>Plot.app (Plot.app (legal_run a J_1) (Transfer.Prog.plot_read ((ρ:(ρ:(_:PUnit.{1})×Stage)×Step ρ.2)×rF ρ.1.2) (λρ=>Recipe ρ.1.1.2) (λρ=>Step.amp ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ:(_:PUnit.{1})×Stage)×Step ρ.2) (λρ=>rF ρ.1.2) (Transfer.Prog.plot_push ((_:PUnit.{1})×Stage) (λρ=>Step ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (λρ=>Stage) (fixed Stage) Transfer.Prog.empty p) J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›))) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))
open IPred
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
private lemma zf1 {p:Stage} (f:Step p) (t:rF p) (i:Fin p.rows) (j:Fin f.r.cols)
  (s:iM p) (e:s=t i j) :
  ((f.solo s).filter (λ _=>True)).table f =
   p.stock.post (f.CK i).rev.op (p.stock.pre ((f.amp t).table f) (f.XC j).op):=by
 rw [f.qjf,Recipe.full,e]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 560000 in
private lemma block (i:HFin (Rows p)) (j:HFin (cols f)) :
  ((a.Z f).inc).comp ((a.rig f).eval (c i (hval j))) =
   ((a.backS (eo f i)).comp ((a.sing f (KH c)).comp (a.liftS (ZK f j)))).comp (a.X f).inc:=by
 let s:TH p:=icomp (isnd (c i (hval j))) (FP p)
 have e:a.run (note f s fullP) f =
   (a.backS (eo f i)).comp ((a.sing f (KH c)).comp (a.liftS (ZK f j))):=by
  apply a.sandwich
  unfold s
  (refine (ask (ad (ad (ad (ad (ad start p) f) c) j) i) _).use ?_;rintro ⟨⟨⟨⟨⟨_,p⟩,f⟩,c⟩,j⟩,i⟩)
  refine ⟨Recipe.gate .., Switch.scalar .., Switch.scalar .., ?_⟩
  let t:rF p:=λi j y=>if h:i<p.rows then (c ⟨i,h⟩ j).2 (zh2 y) else 0
  refine zf1 f t i j (λy=>(c i j).2 (zh2 y)) ?_
  funext y
  simp [t,i.isLt]
 rw [←e]
 apply HX.Hom.ext;intro x;rw [Hom.comp_apply,Hom.comp_apply]
 exact a.xX f s fullP x
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
set_option synthInstance.maxSize 2048 in
lemma readout (i:HFin (Rows p)) :
  (a.Z f).inc.comp ((Hom.eval _ i).comp ((a.rig f).run (cols f) c)) =
   (a.backS (eo f i)).comp ((a.sing f (KH c)).comp (a.harness f)):=by
 refine Hom.pi_left_ext (hA:=by exact λI=>plot_fun λJ r x a_1=>legal_auto (Sub.obj (X a f)) J) ?_
 intro j
 apply HX.Hom.ext;intro x
 simp only [Hom.comp_apply,Hom.eval_apply,SAM.Rig.run,a.Je]
 rw [Hom.eval_pi (hA:=by exact λI=>plot_fun λJ r x a_1=>legal_auto (Sub.obj (Z a f)) J) (hf:=by exact λI=>plot_fun λJ r x a_1=>Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_copi J) (legal_auto (HFin (cols f)) J)) (plot_proof λi=>Track.instSmallHFinCols G f)) (legal_auto (Sub.obj (Z a f)) J)) (plot_fun λJ_1 r x a_2=>legal_auto (Sub.obj (X a f)) J_1)) (plot_fun λJ_1 r x_1 a_2=>Plot.app (SAM.Rig.legal_eval (rig a f) J_1) (Plot.app (Plot.app (Plot.app (Plot.app (legal_ieval J_1) (legal_auto (fixed ℕ) J_1)) (legal_auto (SAM.Play (L8 p) (Tests p)) J_1)) (Plot.app (legal_ieval_const c J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))) (Transfer.Prog.plot_read ((ρ:(_:PUnit.{1})×ℕ)×Fin ρ.2) (λρ=>ℕ) (λρ => ↑ρ.2) (Transfer.Prog.plot_push ((_:PUnit.{1})×ℕ) (λρ=>Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (λρ=>ℕ) (fixed ℕ) Transfer.Prog.empty (cols f)) J_1) ‹Plot x_1›))))),Hom.copi_single (hA:=by exact λI=>plot_fun λJ r x a_1=>legal_auto (Sub.obj (X a f)) J) (hf:=by exact λI=>plot_fun λJ r x a_1=>Plot.app (SAM.Rig.legal_eval (rig a f) J) (Plot.app (legal_ieval_const (ieval c i) J) (Transfer.Prog.plot_read ((ρ:(_:PUnit.{1})×ℕ)×Fin ρ.2) (λρ=>ℕ) (λρ => ↑ρ.2) (Transfer.Prog.plot_push ((_:PUnit.{1})×ℕ) (λρ=>Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (λρ=>ℕ) (fixed ℕ) Transfer.Prog.empty (cols f)) J) ‹Plot x›))))]
 simpa using Hom.congr (a.block f c i j) x
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
lemma zMe :
  (a.head f⊓(a.sing f (KH c)).ker).dim<=((a.rig f).run (cols f) c).ker.dim:=by
 apply le_trans _ (Hom.dim_image_le (a.harness f) _)
 apply Sub.dim_mono
 rw [Sub.le_iff, <- a.qGM]
 intro x hx
 rw [Sub.mem_inf,Hom.mem_range,Hom.mem_ker] at hx
 obtain ⟨⟨y,rfl⟩,hy⟩:=hx
 apply Hom.mem_image_of_mem
 rw [Hom.mem_ker]
 apply HX.Obj.El.pi_ext;intro i
 apply (a.Z f).inc_injective
 simpa [hy] using Hom.congr (a.readout f c i) y
end Console
end OAI.NumberTheory.EllipticRank.Geo
end
namespace OAI.NumberTheory.EllipticRank.Geo
open OAI.NumberTheory.RankCircuits NSA Growth HX HX.Obj
open Housing NSA.Lift
open scoped Classical
variable {G:Scale} {kx:Sig G} {C:HX G kx}
namespace Console
variable {p:(fixed Stage)} {V:C.Obj} (a:Console p V)
variable [track:Track p G]
variable {M:SAM.Menu (L8 p) (Tests p) (Rows p)}
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
private lemma one (h:M.Solves V (meter p G) (reso p) (gap p G 50)) (f:Steps p) :
  ∃ s,(a.head f⊓(a.sing f (KH (M.trial s))).ker).dim<=gap p G 25:=by
 let b:=(G.res (Abar p))^33
 have bh:0<=b:=by
  unfold b;exact pow_nonneg (Track.iH p G).le _
 have b2:G.res (Rows p)<=b^2:=by
  unfold b
  rw [Track.zp1,←pow_mul]
  exact pow_le_pow_right₀ (Track.KW p G) (by decide)
 obtain ⟨s,e⟩:=h (a.rig f) (a.qMu f) (qpo f) (a.harness f) (a.qGL f).ker
  b bh b2
 refine ⟨s,(a.zMe ..).trans (e.trans ?_)⟩
 unfold b
 rw [Track.zp1]
 have h1:(G.res (Abar p))^64*gap p G 99<=gap p G 26 :=
  (Track.kQ p G 64 35).le.trans (Track.kE p G (by decide))
 have h2:(G.res (Abar p))^33*(a.X f).obj.dim<=gap p G 26 :=
  (mul_le_mul_of_nonneg_left (a.input_dim f) (pow_nonneg (Track.iH p G).le 33)).trans
   ((Track.kQ p G 33 29).le.trans (Track.kE p G (by decide)))
 have h3:=Track.kE p G (show 26<=50 by decide)
 have h4:3*gap p G 26<=gap p G 25:=Track.te p G 25
 linarith only [h1,h2,h3,h4]
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
lemma select (h:M.Solves V (meter p G) (reso p) (gap p G 50)) :
  ∃ t:(Arr (Steps p) (ZH p)),
   ∀ f,(a.head f⊓(a.sing f (t f)).ker).dim<=gap p G 25:=by
 have:Testable (Steps p):=Scale.Small.testable G _
 have legal_score:Legal (λf s=>(a.head f⊓(a.sing f (KH (M.trial s))).ker).dim):=by
  unfold head;exact λI=>plot_fun λJ r x a_1=>plot_fun λJ_1 r x_1 a_2=>Plot.app (Plot.app (Sub.legal_dim J_1) (legal_auto V J_1)) (Plot.app (Plot.app (Plot.app (Sub.legal_inf J_1) (legal_auto V J_1)) (Plot.app (legal_view a J_1) (Transfer.Prog.plot_read ((ρ:(_:PUnit.{1})×Stage)×Step ρ.2) (λρ=>Slot ρ.1.2->Prop) (λρ=>Seat (Step.head ρ.2)) (Transfer.Prog.plot_push ((_:PUnit.{1})×Stage) (λρ=>Step ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (λρ=>Stage) (fixed Stage) Transfer.Prog.empty p) J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))))) (Plot.app (Plot.app (Plot.app (Hom.legal_ker J_1) (legal_auto V J_1)) (legal_auto V J_1)) (Plot.app (Plot.app (qQi a J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) (Transfer.Prog.plot_read ((ρ:(_:PUnit.{1})×Stage)×(Fin (Stage.rows ρ.2)->ℕ->Fin (Stage.tests ρ.2)×((Fin (Stage.e ρ.2).d->ℝ)->ℤ))) (λρ=>ℕ->ℕ->Flash ρ.1.2->ℤ) (λρ i j y=>if h:i<Stage.rows ρ.1.2 then (ρ.2 ⟨i,h⟩ j).2 (zh2 y) else 0) (Transfer.Prog.plot_push ((_:PUnit.{1})×Stage) (λρ=>Fin (Stage.rows ρ.2)->ℕ->Fin (Stage.tests ρ.2)×((Fin (Stage.e ρ.2).d->ℝ)->ℤ)) (legal_auto (Transfer.Prog.push PUnit.{1} (λρ=>Stage) (fixed Stage) Transfer.Prog.empty p) J_1) (Plot.app (legal_ieval_const M.trial J_1) ‹Plot x_1›))))))
 obtain ⟨pick,lp,best⟩:=legal_score.choose_min (by exact λI=>plot_fun λJ r x a=>legal_auto M.seeds J)
 let t0:=λf=>KH (M.trial (pick f))
 have lt:Legal t0:=by unfold t0;exact λI=>plot_fun λJ r x a=>Transfer.Prog.plot_read ((ρ:(_:PUnit.{1})×Stage)×(Fin (Stage.rows ρ.2)->ℕ->Fin (Stage.tests ρ.2)×((Fin (Stage.e ρ.2).d->ℝ)->ℤ))) (λρ=>ℕ->ℕ->Flash ρ.1.2->ℤ) (λρ i j y=>if h:i<Stage.rows ρ.1.2 then (ρ.2 ⟨i,h⟩ j).2 (zh2 y) else 0) (Transfer.Prog.plot_push ((_:PUnit.{1})×Stage) (λρ=>Fin (Stage.rows ρ.2)->ℕ->Fin (Stage.tests ρ.2)×((Fin (Stage.e ρ.2).d->ℝ)->ℤ)) (legal_auto (Transfer.Prog.push PUnit.{1} (λρ=>Stage) (fixed Stage) Transfer.Prog.empty p) J) (Plot.app (legal_ieval_const M.trial J) (Plot.app (lp J) ‹Plot x›)))
 obtain ⟨t,e⟩:=lt.internal
 refine ⟨t,λf => ?_⟩
 obtain ⟨s,k⟩:=a.one h f
 have g:t f=t0 f:=by rw [e]
 rw [g]
 exact (best f s).trans k
end Console
end OAI.NumberTheory.EllipticRank.Geo
section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.EllipticRank.Geo
open OAI.NumberTheory.RankCircuits NSA Growth HX HX.Obj
open Housing NSA.Lift
open scoped Classical
variable {G:Scale} {kx:Sig G} {C:HX G kx}
namespace Track
variable (p:fixed Stage) (G:Scale) [Track p G]
lemma qYu:Grow ((meter p G).q:Hy ℝ) (Nbar p) 1:=by
 rw [link p G]
 exact (Grow.selfBound _).powOne _
lemma nZ:Grow ((meter p G).q:Hy ℝ) (Abar p) 1:=by
 rw [A_rule]
 exact (qYu p G).powOne _
lemma zpU:Grow (meter p G).d (G.res (Abar p)) 1:=by
 have h:G.Mod ((meter p G).q:Hy ℝ):=Grow.of_not_flip (meter p G).q_trigger.1
 rw [A_rule,link p G,Scale.res_pow (h.pow 128),Scale.res_pow h]
 exact ((Grow.selfBound (meter p G).d).powOne 128).powOne 500
lemma gap_pos (n:ℕ):0<gap p G n :=
 one_div_pos.mpr (pow_pos (iH p G) _)
lemma qEq (n:ℕ):Grow (meter p G).d 1 (gap p G n):=by
 apply Grow.inverse _ (gap_pos p G n).ne'
 rw [gap,one_div,inv_inv]
 exact (zpU p G).powOne n
lemma qgw {d u v:G.R} (h:AlmostLE (meter p G).d (d-u) (d-v))
  (b:u<=gap p G 25):v<=gap p G 24:=by
 have small:max ((d-u)-(d-v)) 0<=gap p G 25:=by
  by_contra! z
  exact h ((qEq p G 25).trans (Grow.of_nonneg_le (gap_nonneg p G 25) z.le))
 have e:=(le_max_left _ _).trans small
 have x:3*gap p G 25<=gap p G 24:=te p G 24
 linarith only [b,e,x,gap_nonneg p G 25]
lemma qlF:G.res (hcard (Steps p))*gap p G 24<=gap p G 19:=by
 have e:G.res (hcard (Steps p))<=G.res (Abar p)^3:=by
  rw [←Scale.res_pow (A_mod p G)]
  exact (Scale.res_le_iff (G.small_mod _) ((A_mod p G).pow 3)).mpr
   (AlmostLE.of_le (step_rule p))
 exact (mul_le_mul_of_nonneg_right e (gap_nonneg p G 24)).trans
  ((kQ p G 3 21).le.trans (kE p G (by decide)))
end Track
namespace Console
variable {p:(fixed Stage)} {V:C.Obj} (a:Console p V)
open IPred
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
def xE (r:F3 p) (j:Steps p):F3 p :=
 (by refine (im (ad (ad (ad start p) r) j) _).pick ?_;exact (λρ=>Recipe.slice ρ.1.2 ρ.2))
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
private def cut (r:F3 p) (s:IPred (Steps p)):F3 p :=
 (by refine (im (ad (ad (ad start p) r) s) _).pick ?_;exact (λρ=>Recipe.filter ρ.1.2 λy=>ρ.2 (Flash.step y)))
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
lemma zCK (r:F3 p) (f:Steps p) [G.Small (Steps p)] :
   a.run r f=(HX.Hom.sum (λj=>a.run (xE r j) f)):=by
 have e:=Hom.sum_of_steps (hu:=by exact λI=>plot_fun λJ r_1 x a_1=>Plot.app (Plot.app (legal_run a J) (Transfer.Prog.plot_read ((ρ:(ρ:(_:PUnit.{1})×Stage)×Recipe ρ.2)×(Step ρ.1.2->Prop)) (λρ=>Recipe ρ.1.1.2) (λρ=>Recipe.filter ρ.1.2 λy=>ρ.2 (Flash.step y)) (Transfer.Prog.plot_push ((ρ:(_:PUnit.{1})×Stage)×Recipe ρ.2) (λρ=>Step ρ.1.2->Prop) (legal_auto (Transfer.Prog.push ((_:PUnit.{1})×Stage) (λρ=>Recipe ρ.2) (Transfer.Prog.readType ((_:PUnit.{1})×Stage) (λρ=>Recipe ρ.2) (Transfer.Prog.push PUnit.{1} (λρ=>Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (λρ=>Stage) (fixed Stage) Transfer.Prog.empty p) r) J) a_1))) (legal_auto f J)) (hf:=by exact λI=>plot_fun λJ r_1 x a_1=>Plot.app (Plot.app (legal_run a J) (Transfer.Prog.plot_read ((ρ:(ρ:(_:PUnit.{1})×Stage)×Recipe ρ.2)×Step ρ.1.2) (λρ=>Recipe ρ.1.1.2) (λρ=>Recipe.slice ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ:(_:PUnit.{1})×Stage)×Recipe ρ.2) (λρ=>Step ρ.1.2) (legal_auto (Transfer.Prog.push ((_:PUnit.{1})×Stage) (λρ=>Recipe ρ.2) (Transfer.Prog.readType ((_:PUnit.{1})×Stage) (λρ=>Recipe ρ.2) (Transfer.Prog.push PUnit.{1} (λρ=>Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (λρ=>Stage) (fixed Stage) Transfer.Prog.empty p) r) J) a_1))) (legal_auto f J)) (λs=>a.run (cut r s) f)
   (λj=>a.run (xE r j) f)
   (λs j h=>a.run_add f (by
    (revert h;refine (ask (ad (ad (ad (ad (ad start p) s) j) r) f) _).use ?_;rintro ⟨⟨⟨⟨⟨_,p⟩,s⟩,j⟩,r⟩,f⟩ h)
    unfold Recipe.slice
    refine Recipe.plus r f (P:=λy=>y.step=j) (Q:=λy=>s y.step) (R:=λy=>y.step=j\/s y.step) (λ _=>Iff.rfl) ?_
    intro y E
    exact λhs=>h (E ▸ hs)))
 have z:a.run (cut r emptyP) f=0 :=
   a.play_zero (by (refine (ask (ad (ad (ad start p) r) f) _).use ?_;rintro ⟨⟨⟨_,p⟩,r⟩,f⟩);exact Recipe.empty ..)
 rw [← a.run_congr f (r:=cut r fullP) (t:=r) (by (refine (ask (ad (ad start p) r) _).use ?_;rintro ⟨⟨_,p⟩,r⟩);exact r.full),e,z,add_zero]
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
def num (p:(fixed Stage)):(Arr (Steps p) (fixed ℕ)) :=
 (by refine (im (ad start p) _).pick ?_;exact λρ f=>(Fintype.equivFin (Step ρ.2) f).val)
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
lemma qZH (i j:Steps p):num p i=num p j->i=j:=by
 (refine (ask (ad (ad (ad start p) i) j) _).use ?_;rintro ⟨⟨⟨_,p⟩,i⟩,j⟩);exact λh=>(Fintype.equivFin _).injective (Fin.ext h)
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
private lemma qZI (i:Steps p):(num p i:(fixed ℝ))<hcard (Steps p):=by
 (refine (ask (ad (ad start p) i) _).use ?_;rintro ⟨⟨_,p⟩,i⟩)
 change (((Fintype.equivFin (Step p)) i).val:ℝ)<(Nat.card (Step p):ℝ)
 rw [Nat.card_eq_fintype_card,Nat.cast_lt]
 exact Fin.isLt _
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
def ZG {n:(fixed ℕ)} (r:F3 p) (x y:HFin n):F3 p :=
 (by refine (im (ad (ad (ad (ad (ad start p) r) n) x) y) _).pick ?_;exact (λρ=>Recipe.tint ρ.1.1.1.2 λi=>Nat.cast ρ.1.2.val*Nat.cast ((λf=>(DFunLike.coe (Fintype.equivFin (Step ρ.1.1.1.1.2)) f).val) i)+Nat.cast ρ.2.val*Nat.cast ((λf=>(DFunLike.coe (Fintype.equivFin (Step ρ.1.1.1.1.2)) f).val) i)^2))
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
def VX (t:(Arr (Steps p) (ZH p))):F3 p:=(by refine (im (ad (ad start p) t) _).pick ?_;exact (λρ=>qYe ρ.2))
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
lemma diagonal (t:(Arr (Steps p) (ZH p))) (f) :
  a.run (xE (VX t) f) f=a.sing f (t f) :=
 a.run_congr f (by (refine (ask (ad (ad (ad start p) t) f) _).use ?_;rintro ⟨⟨⟨_,p⟩,t⟩,f⟩);exact zzM ..)
variable [track:Track p G]
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
lemma qZJ (i:Steps p) :
  (Grow (((meter p G).q:(fixed ℝ))) ((num p i:(fixed ℝ))) 1):=by
 exact (Grow.of_nonneg_le (trop_hnatCast _) ((qZI i).le.trans (Track.step_rule p))).trans
  ((Track.nZ p G).powOne 3)
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
lemma zlC (r:F3 p) (f) (x y:HFin (meter p G).N) :
  a.run (ZG r x y) f=SAM.echo a.beat (num p)
   (λj=>a.run (xE r j) f) x y:=by
 rw [a.zCK,SAM.echo]
 apply Hom.sum_congr
 intro j
 apply a.phase f
 unfold SAM.phaseShift
 (refine (ask (ad (ad (ad (ad (ad (ad start p) r) (SAM.Clock.N (meter p G))) x) y) j) _).use ?_;rintro ⟨⟨⟨⟨⟨⟨_,p⟩,r⟩,cap2⟩,x⟩,y⟩,j⟩)
 exact Recipe.zzN r j (λk =>
  (x.val:ℤ)*((Fintype.equivFin (Step p) k).val:ℤ) +
  (y.val:ℤ)*((Fintype.equivFin (Step p) k).val:ℤ)^2)
end Console
end OAI.NumberTheory.EllipticRank.Geo
end
section
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX
open HX.Obj
variable {G:Scale} {κ:Sig G} {C:HX G κ} {o:Obs G}
variable {X Y Z X' Y' Z':C.Obj}
variable {r:Trace X X'} {s:Trace Y Y'} {t:Trace Z Z'}
variable {L U:X.Sub} {K V:Y.Sub}
variable {f:(HX.Hom X Y)} {f':(HX.Hom X' Y')}
section
open Classical
def BL (h:L<=U):Σ Y,Trace X Y :=
 let s:X.Sector:=⟨L,U,h⟩
 ⟨s.obj,stone s⟩
def XI (X:C.Obj):Σ Y,Trace X Y :=
 ⟨(⊥ : X.Sub).obj,⊥⟩
lemma Ng:Legal (@BL G κ C):=by unfold BL;exact λI=>plot_fun λJ r x a=>plot_fun λJ_1 r x_1 a=>plot_fun λJ_2 r_1 x_2 a=>plot_fun λJ_3 r_2 x_3 a=>plot_sigma_mk (Plot.app (Plot.app (Sector.legal_obj J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.app (Plot.app (Plot.app (Sector.legal_mk J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))) (plot_proof λi=>x_3 i))) (Plot.app (Plot.app (legal_stone J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.app (Plot.app (Plot.app (Sector.legal_mk J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))) (plot_proof λi=>x_3 i)))
lemma Hg:Legal (@XI G κ C):=by unfold XI;exact λI=>plot_fun λJ r x a=>plot_sigma_mk (Plot.app (Plot.app (Sub.legal_obj J) ‹Plot x›) (Plot.app (Sub.legal_bot J) ‹Plot x›)) (Plot.app (Sub.legal_bot J) (Plot.app (Plot.app (legal_prod J) ‹Plot x›) (Plot.app (Plot.app (Sub.legal_obj J) ‹Plot x›) (Plot.app (Sub.legal_bot J) ‹Plot x›))))
lemma Qp (h:L<=U):Frames (BL h).2 L U :=
 stone_frames (X:=X) ⟨L,U,h⟩
lemma Cc:(XI X).1.dim=0 :=
 Sub.dim_bot
end
def Params.TA (z:Params) (s t p):=∃ k,z.Pairing s t p k
open NSA.Transfer NSA.Transfer.Prog
private abbrev Ol:=((_:((_:((_:((_:((_:Unit)×Stamp))×Stamp))×Nat.Primes))×ℝ))×Finset Nat.Primes)
private def zmT (ρ:Ol):Prop :=
 let s:=ρ.1.1.1.1.2
 let t:=ρ.1.1.1.2
 let p:=ρ.1.1.2
 let l:=ρ.1.2
 let q:=ρ.2
 ∃ k:ℕ,((s.b<=l/\s.a⁻¹<=l/\s.t<=l)/\(t.b<=l/\t.a⁻¹<=l/\t.t<=l)/\p∈q/\0<k/\t.a=(↑p.val:ℝ)^k*s.a/\t.b=(↑p.val:ℝ)^k*s.b)
private def Pl (z:Params) (s t:Slot) (p:HPrime):Env Ol :=
 (push _ (λ _=>Finset Nat.Primes) (HFinset hPrimes) (push _ (λ _=>ℝ) (fixed ℝ) (push _ (λ _=>Nat.Primes) (fixed Nat.Primes) (push _ (λ _=>Stamp) (fixed Stamp) (push _ (λ _=>Stamp) (fixed Stamp) empty s) t) p) z.slotCap) z.primes)
set_option maxHeartbeats 660000 in
private lemma zmV (z:Params) (s t:Slot) (p:HPrime) :
  z.TA s t p↔readProp Ol zmT (Pl z s t p):=by
 unfold Pl
 refine (askSt (adB1 (adB1 (adB1 (adB1 (adB1 start s) t) p) z.slotCap) z.primes) _).use ?_
 rintro ⟨⟨⟨⟨⟨_,_⟩,_⟩,_⟩,_⟩,_⟩
 rfl
lemma Params.Pg (z:Params):Legal z.TA:=by
 suffices ∀ (I:Probe) (s:I->Slot) (t:I->Slot) (p:I->HPrime),
  Plot s->Plot t->Plot p →
  Plot (λi=>z.TA (s i) (t i) (p i)) by
  refine legal_fun λ _ _ hs =>
   plot_fun λ _ j1 _ ht =>
   plot_fun λ _ j2 _ hp =>
    this _ _ _ _
     ((hs.reindex j1).reindex j2) (ht.reindex j2) hp
 intro I s t p hs ht hp
 simp only [zmV]
 unfold Pl
 exact plot_readProp _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (legal_auto empty I) hs) ht) hp) (legal_auto z.slotCap I)) (legal_auto z.primes I))
open HX.Obj
namespace Span
variable {z:Plates true} [Rooted z] (b:Span z)
open Classical
lemma n7 {I:Probe} {s:I->Slot} (z:Params) (hs:Plot s):Plot (λi=>z.Live (s i)):=by
 have h:=Lift.plot_map Stamp.toBand hs
 have m:=legal_auto z.slotCap I
 exact ((legal_and I).app (legal_truth.map (Lift.plot_map₂ (λl r:ℝ=>l<=r) (Lift.plot_map Band.b h) m))).app
  (((legal_and I).app (legal_truth.map (Lift.plot_map₂ (λl r:ℝ=>l<=r) (Lift.plot_map (λl:ℝ=>l⁻¹) (Lift.plot_map Band.a h)) m))).app
   (legal_truth.map (Lift.plot_map₂ (λl r:ℝ=>l<=r) (Lift.plot_map Stamp.t hs) m)))
open Transfer.Prog in
lemma m7 {I:Probe} {p:I->HPrime} (z:Params) (hp:Plot p) :
  Plot (λi=>z.Has (p i)):=by
 exact plot_readProp _ _ (plot_push _ _ (plot_push _ _ (legal_auto _ I) (legal_auto z.primes I)) hp)
def gF (s p m):Σ W,Trace (z.Y s p m) W :=
 if z.Live s then
  if z.Has p then BL (z.knot_mono b.le ..) else XI _
 else ⟨b.sheets.Vy s.mu p,⊥⟩
def y₂Tab (s p):Σ W,Trace (z.Y₂ s p) W :=
 if z.Live s/\z.Has p then BL (z.knot₂_mono b.le ..) else XI _
def TJ (s t p):Σ W,Trace (z.Lens s t p) W :=
 if z.TA s t p then BL (z.qFx b.le ..) else XI _
abbrev hot (s p m):=(b.gF s p m).1
abbrev hot₂ (s p):=(b.y₂Tab s p).1
abbrev lens (s t p):=(b.TJ s t p).1
abbrev ry (s p m):Trace (z.Y s p m) (b.hot s p m):=(b.gF s p m).2
abbrev ry₂ (s p):Trace (z.Y₂ s p) (b.hot₂ s p):=(b.y₂Tab s p).2
abbrev rl (s t p):Trace (z.Lens s t p) (b.lens s t p):=(b.TJ s t p).2
set_option maxHeartbeats 425000 in
lemma qQ7:Legal b.gF:=by
 unfold gF
 refine legal_fun λJ xs hs=>plot_fun λJ1 r xp hp=>plot_fun λJ2 q xm hm => ?_
 have hs:=(hs.reindex r).reindex q
 have hp:=hp.reindex q
 have he:=Lift.plot_map₂ (λu v:ℝ=>u*v) (Lift.plot_map Stamp.t hs) (Lift.plot_map Band.ell (Lift.plot_map Stamp.toBand hs))
 have hw:=((b.sheets.legal_Vy J2).app he).app hp
 have hy:=(((z.legal_Y J2).app hs).app hp).app hm
 have hbot:=(Sub.legal_bot J2).app (((legal_prod J2).app hy).app hw)
 have hl:=((((z.qPk J2).app (legal_auto b.L J2)).app hs).app hp).app hm
 have hu:=((((z.qPk J2).app (legal_auto b.U J2)).app hs).app hp).app hm
 exact plot_ite (n7 z.toParams hs) (plot_ite (m7 z.toParams hp)
  (((((Ng J2).app hy).app hl).app hu).app (plot_proof _)) ((Hg J2).app hy)) (plot_sigma_mk hw hbot)
set_option maxHeartbeats 425000 in
lemma legal_y₂Tab:Legal b.y₂Tab:=by unfold y₂Tab;exact λI=>plot_fun λJ r x a=>plot_fun λJ_1 r x_1 a=>plot_ite (((legal_and J_1).app (n7 z.toParams (‹Plot x›.reindex r))).app (m7 z.toParams ‹Plot x_1›)) (Plot.app (Plot.app (Plot.app (Plot.app (Ng J_1) (Plot.app (Plot.app (Plates.legal_Y₂ z J_1) (Plot.reindex ‹Plot x› r)) ‹Plot x_1›)) (Plot.app (Plot.app (Plot.app (Plates.legal_knot₂ z J_1) (legal_auto b.L J_1)) (Plot.reindex ‹Plot x› r)) ‹Plot x_1›)) (Plot.app (Plot.app (Plot.app (Plates.legal_knot₂ z J_1) (legal_auto b.U J_1)) (Plot.reindex ‹Plot x› r)) ‹Plot x_1›)) (plot_proof λi=>(λ{z:Plates true} (b:Span z) (s:Slot) (p:HPrime)=>Plates.knot₂_mono z b.le s p) b (x (ieval r i)) (x_1 i))) (Plot.app (Hg J_1) (Plot.app (Plot.app (Plates.legal_Y₂ z J_1) (Plot.reindex ‹Plot x› r)) ‹Plot x_1›))
set_option maxHeartbeats 425000 in
lemma qPm:Legal b.TJ:=by unfold TJ;exact λI=>plot_fun λJ r x a=>plot_fun λJ_1 r x_1 a=>plot_fun λJ_2 r_1 x_2 a=>plot_ite (Plot.app (Plot.app (Plot.app (Params.Pg z.toParams J_2) (Plot.reindex (Plot.reindex ‹Plot x› r) r_1)) (Plot.reindex ‹Plot x_1› r_1)) ‹Plot x_2›) (Plot.app (Plot.app (Plot.app (Plot.app (Ng J_2) (Plot.app (Plot.app (Plot.app (Plates.legal_Lens z J_2) (Plot.reindex (Plot.reindex ‹Plot x› r) r_1)) (Plot.reindex ‹Plot x_1› r_1)) ‹Plot x_2›)) (Plot.app (Plot.app (Plot.app (Plot.app (Plates.qO3 z J_2) (legal_auto b.L J_2)) (Plot.reindex (Plot.reindex ‹Plot x› r) r_1)) (Plot.reindex ‹Plot x_1› r_1)) ‹Plot x_2›)) (Plot.app (Plot.app (Plot.app (Plot.app (Plates.qO3 z J_2) (legal_auto b.U J_2)) (Plot.reindex (Plot.reindex ‹Plot x› r) r_1)) (Plot.reindex ‹Plot x_1› r_1)) ‹Plot x_2›)) (plot_proof λi=>(λ{z:Plates true} (b:Span z) (s t:Slot) (p:HPrime)=>Plates.qFx z b.le s t p) b (x (ieval r (ieval r_1 i))) (x_1 (ieval r_1 i)) (x_2 i))) (Plot.app (Hg J_2) (Plot.app (Plot.app (Plot.app (Plates.legal_Lens z J_2) (Plot.reindex (Plot.reindex ‹Plot x› r) r_1)) (Plot.reindex ‹Plot x_1› r_1)) ‹Plot x_2›))
lemma legal_hot:Legal b.hot:=by unfold hot;exact λI=>plot_fun λJ r x a=>plot_fun λJ_1 r x_1 a=>plot_fun λJ_2 r_1 x_2 a=>plot_sigma_fst (Plot.app (Plot.app (Plot.app (qQ7 b J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) ‹Plot x_2›)
lemma legal_hot₂:Legal b.hot₂:=by unfold hot₂;exact λI=>plot_fun λJ r x a=>plot_fun λJ_1 r x_1 a=>plot_sigma_fst (Plot.app (Plot.app (legal_y₂Tab b J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›)
lemma xG:Legal b.lens:=by unfold lens;exact λI=>plot_fun λJ r x a=>plot_fun λJ_1 r x_1 a=>plot_fun λJ_2 r_1 x_2 a=>plot_sigma_fst (Plot.app (Plot.app (Plot.app (qPm b J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) ‹Plot x_2›)
lemma oB:Legal b.ry:=by unfold ry;exact λI=>plot_fun λJ r x a=>plot_fun λJ_1 r x_1 a=>plot_fun λJ_2 r_1 x_2 a=>plot_sigma_snd (Plot.app (Plot.app (Plot.app (qQ7 b J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) ‹Plot x_2›)
lemma legal_ry₂:Legal b.ry₂:=by unfold ry₂;exact λI=>plot_fun λJ r x a=>plot_fun λJ_1 r x_1 a=>plot_sigma_snd (Plot.app (Plot.app (legal_y₂Tab b J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›)
lemma SJ:Legal b.rl:=by unfold rl;exact λI=>plot_fun λJ r x a=>plot_fun λJ_1 r x_1 a=>plot_fun λJ_2 r_1 x_2 a=>plot_sigma_snd (Plot.app (Plot.app (Plot.app (qPm b J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) ‹Plot x_2›)
lemma fy {s p} (hs:z.Live s) (hp:z.Has p) (m) :
  Frames (b.ry s p m) (z.knot b.L s p m) (z.knot b.U s p m):=by
 unfold ry hot gF
 rw [ite_eq_left hs,ite_eq_left hp]
 exact Qp _
lemma fy₂ {s p} (hs:z.Live s) (hp:z.Has p) :
  Frames (b.ry₂ s p) (z.knot₂ b.L s p) (z.knot₂ b.U s p):=by
 unfold ry₂ hot₂ y₂Tab
 rw [ite_eq_left (And.intro hs hp)]
 exact Qp _
lemma fl {s t p k} (h:z.Pairing s t p k) :
  Frames (b.rl s t p) (z.glaze b.L s t p) (z.glaze b.U s t p):=by
 unfold rl lens TJ
 rw [ite_eq_left (show z.TA s t p from ⟨_,h⟩)]
 exact Qp _
end Span
end Square
namespace Square
open NSA Growth HX
open ScaleSeq
open HX.Obj
namespace Span
variable {z:Plates true} [Rooted z] (b:Span z)
open Classical
def S9 (z:Plates true) (q:(fixed ℕ)) (m:Mode):(fixed ℕ) :=
 if z.Board m/\z.Sit q then q else 0
lemma zmH (z:Params) {I:Probe} {e:I->Hy ℤ} (he:Plot e) :
  Plot (λi => |z.load (e i)| <= z.ledge) :=
 legal_truth.map (Lift.plot_map₂ (λl r:ℝ=>l<=r)
  (legal_abs.map (Lift.plot_map₂ (λl r:ℝ=>l/r) (Lift.plot_map (λk:ℤ=>(k:ℝ)) he)
   (legal_auto (z.n:Hy ℝ) I))) (legal_auto z.ledge I))
lemma QP (z:Params) {I:Probe} {m:I->Mode} (hm:Plot m) :
 Plot (λi=>z.Board (m i)):=zmH z (Lift.plot_map Gauge.shift hm)
lemma qNY (z:Plates true):Legal (S9 z):=by
 unfold S9
 exact legal_fun λ _ _ hq=>plot_fun λJ r _ hm =>
  plot_ite (((legal_and J).app (QP z.toParams hm)).app
   (zmH z.toParams (Lift.plot_map (λk:ℕ=>(k:ℤ)) (hq.reindex r))))
   (hq.reindex r) (legal_auto 0 J)
lemma qeV (q m):z.Seat (S9 z q m):=by
 unfold S9
 split
 · exact z.seat ‹_/\_›.2
 · exact z.zOQ
lemma qeU {q m} (hq:b.sheets.Seat q) (hm:b.sheets.Valid m) :
  S9 z q m=q :=
 ite_eq_left ⟨b.board hm,b.sit hq⟩
lemma oT {s p U} (u:Sync z U) (hs:z.Live s) (hp:z.Has p) (q m) :
  drip (z.pour s p (S9 z q m) m) (z.knot₂ U s p)=z.knot U s p m:=by
 unfold S9
 by_cases h:z.Board m/\z.Sit q
 · rw [ite_eq_left h];exact u.qv4 hs hp (z.seat h.2) (z.valid h.1)
 · rw [ite_eq_right h];rfl
def mI (s p q m) :=
 (b.ry₂ s p).down (z.tray s p (S9 z q m) m)
def spill (s p q m):(HX.Hom ((b.mI s p q m).obj) (b.hot s p m)) :=
 etch ((b.ry₂ s p).on (z.tray s p (S9 z q m) m) _) (b.ry s p m)
  (z.pour s p (S9 z q m) m) (z.Live s/\z.Has p) (by
   rintro ⟨hs,hp⟩
   exact Preserves.between ((b.fy₂ hs hp).on_frames rfl) (b.fy hs hp m)
    (oT b.syncL hs hp q m).le (oT b.syncU hs hp q m).le)
def flood (s p m) :=
 if z.Live s/\z.Has p then
  (b.mI s p 0 m).dim - (3/4)*(b.hot₂ s p).dim
 else 0
lemma Fg:Legal b.mI:=by unfold mI;exact λI=>plot_fun λJ r x a=>plot_fun λJ_1 r x_1 a=>plot_fun λJ_2 r_1 x_2 a=>plot_fun λJ_3 r_2 x_3 a=>Plot.app (Plot.app (Plot.app (Plot.app (Trace.legal_down J_3) (Plot.app (Plot.app (Plates.legal_Y₂ z J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.app (legal_hot₂ b J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.app (legal_ry₂ b J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.app (Plot.app (Plot.app (Plates.legal_tray z J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.app (qNY z J_3) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))) ‹Plot x_3›)) ‹Plot x_3›)
set_option maxHeartbeats 820000 in
lemma legal_spill:Legal b.spill:=by
 unfold spill
 refine legal_fun λJ0 xs hs => ?_
 refine plot_fun λJ1 r1 xp hp => ?_
 refine plot_fun λJ2 r2 xq hq => ?_
 refine plot_fun λJ3 r3 xm hm => ?_
 have hs:=(((hs.reindex r1).reindex r2).reindex r3)
 have hp:=((hp.reindex r2).reindex r3)
 have hq:=(hq.reindex r3)
 have hy:=((z.legal_Y₂ J3).app hs).app hp
 have h2:=((b.legal_hot₂ J3).app hs).app hp
 have ht:=(((b.legal_hot J3).app hs).app hp).app hm
 have hy1:=(((z.legal_Y J3).app hs).app hp).app hm
 have hk:=((qNY z J3).app hq).app hm
 have hx:=((((z.legal_tray J3).app hs).app hp).app hk).app hm
 have hc:=((((b.Fg J3).app hs).app hp).app hq).app hm
 have hx':=((Sub.legal_obj J3).app hy).app hx
 have hc':=((Sub.legal_obj J3).app h2).app hc
 have hr2:=((b.legal_ry₂ J3).app hs).app hp
 have hr:=(((b.oB J3).app hs).app hp).app hm
 have ho:=(((((Trace.legal_on J3).app hy).app h2).app hr2).app hx).app hc
 have hw:=((((z.legal_pour J3).app hs).app hp).app hk).app hm
 have hu:=((legal_and J3).app (n7 z.toParams hs)).app (m7 z.toParams hp)
 exact (((((((((legal_etch J3).app hx').app hy1).app hc').app ht).app ho).app hr).app hw).app hu).app (plot_proof _)
lemma qOY:Legal b.flood:=by unfold flood;exact λI=>plot_fun λJ r x a=>plot_fun λJ_1 r x_1 a=>plot_fun λJ_2 r_1 x_2 a=>plot_ite (((legal_and J_2).app (n7 z.toParams ((‹Plot x›.reindex r).reindex r_1))).app (m7 z.toParams (‹Plot x_1›.reindex r_1))) (Plot.app (Plot.app (Scale.legal_sub J_2) (Plot.app (Plot.app (Sub.legal_dim J_2) (Plot.app (Plot.app (legal_hot₂ b J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.app (Plot.app (Plot.app (Fg b J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) (legal_auto 0 J_2)) ‹Plot x_2›))) (Plot.app (Plot.app (Scale.legal_mul J_2) (legal_auto (3/4) J_2)) (Plot.app (legal_dim J_2) (Plot.app (Plot.app (legal_hot₂ b J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))))) (legal_auto 0 J_2)
lemma ziq {s p} (hs:z.Live s) (hp:z.Has p) (q m) :
  Ported (b.ry₂ s p) (b.ry s p m) (z.pour s p (S9 z q m) m) (b.spill s p q m) :=
 ⟨rfl,etch_spec ⟨hs,hp⟩⟩
end Span
end Square
namespace Square
open NSA Growth HX
open ScaleSeq
namespace Params
variable (z:Params)
def XH (s t r u p) :=
 ∃ k,z.Pairing s t p k/\r <= s/\u<=t/\z.Pairing r u p k
def x5 (s t p) (A B:z.localMat p) :=
 ∃ k,z.Pairing s t p k/\z.OkLocal A/\z.OkLocal B ∧
  z.Coherent A/\z.Coherent B ∧
  ∀ v σ,A v σ=B v (z.k.asHigh v k σ)
open NSA.Transfer NSA.Transfer.Prog
private abbrev Kl:=((_:((_:((_:((_:((_:((_:((_:Unit)×Stamp))×Stamp))×Stamp))×Stamp))×Nat.Primes))×ℝ))×Finset Nat.Primes)
private def zmM (ρ:Kl):Prop :=
 let s:=ρ.1.1.1.1.1.1.2
 let t:=ρ.1.1.1.1.1.2
 let r:=ρ.1.1.1.1.2
 let u:=ρ.1.1.1.2
 let p:=ρ.1.1.2
 let l:=ρ.1.2
 let q:=ρ.2
 ∃ k:ℕ,((s.b<=l/\s.a⁻¹<=l/\s.t<=l)/\(t.b<=l/\t.a⁻¹<=l/\t.t<=l)/\p∈q/\0<k/\t.a=(↑p.val:ℝ)^k*s.a/\t.b=(↑p.val:ℝ)^k*s.b)/\r <= s/\u<=t/\((r.b<=l/\r.a⁻¹<=l/\r.t<=l)/\(u.b<=l/\u.a⁻¹<=l/\u.t<=l)/\p∈q/\0<k/\u.a=(↑p.val:ℝ)^k*r.a/\u.b=(↑p.val:ℝ)^k*r.b)
private def Ll (z:Params) (s t r u:Slot) (p:HPrime):Env Kl :=
 (push _ (λ _=>Finset Nat.Primes) (HFinset hPrimes) (push _ (λ _=>ℝ) (fixed ℝ) (push _ (λ _=>Nat.Primes) (fixed Nat.Primes) (push _ (λ _=>Stamp) (fixed Stamp) (push _ (λ _=>Stamp) (fixed Stamp) (push _ (λ _=>Stamp) (fixed Stamp) (push _ (λ _=>Stamp) (fixed Stamp) empty s) t) r) u) p) z.slotCap) z.primes)
set_option maxHeartbeats 660000 in
private lemma zmO (z:Params) (s t r u:Slot) (p:HPrime) :
  z.XH s t r u p↔readProp Kl zmM (Ll z s t r u p):=by
 unfold Ll
 refine (askSt (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 start s) t) r) u) p) z.slotCap) z.primes) _).use ?_
 rintro ⟨⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩
 rfl
set_option maxHeartbeats 660000 in
lemma qQh:Legal z.XH:=by
 suffices ∀ (I:Probe) (s:I->Slot) (t:I->Slot) (r:I->Slot) (u:I->Slot) (p:I->HPrime),
  Plot s->Plot t->Plot r->Plot u->Plot p →
  Plot (λi=>z.XH (s i) (t i) (r i) (u i) (p i)) by
  refine legal_fun λ _ _ hs =>
   plot_fun λ _ j1 _ ht =>
   plot_fun λ _ j2 _ hr =>
   plot_fun λ _ j3 _ hu =>
   plot_fun λ _ j4 _ hp =>
    this _ _ _ _ _ _
     ((((hs.reindex j1).reindex j2).reindex j3).reindex j4) (((ht.reindex j2).reindex j3).reindex j4) ((hr.reindex j3).reindex j4) (hu.reindex j4) hp
 intro I s t r u p hs ht hr hu hp
 simp only [zmO]
 unfold Ll
 exact plot_readProp _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (legal_auto empty I) hs) ht) hr) hu) hp) (legal_auto z.slotCap I)) (legal_auto z.primes I))
open NSA.Transfer NSA.Transfer.Prog
open Transfer.Prog in
private abbrev uW:=(_:(_:(_:Unit)×StationField)×Nat.Primes)×Type
private abbrev RP (ρ:uW):=FinEmb ρ.1.1.2.K ρ.1.2 →
 (ρ.1.1.2.K ≃ₐ[ℚ] ρ.1.1.2.K)->Matrix ρ.2 ρ.2 ρ.1.1.2.K
private abbrev rbD:=(ρ:(ρ:uW)×RP ρ)×RP ρ.1
private abbrev sW:=(_:(_:(_:(_:rbD)×Stamp)×Stamp)×ℝ)×Finset Nat.Primes
private def zmx (ρ:sW):Prop :=
 let s:=ρ.1.1.1.2
 let t:=ρ.1.1.2
 let l:=ρ.1.2
 let y:=ρ.1.1.1.1
 let p:=y.1.1.1.2
 ∃ k:ℕ,((s.b<=l/\s.a⁻¹<=l/\s.t<=l)/\(t.b<=l/\t.a⁻¹<=l/\t.t<=l) ∧
  p∈ρ.2/\0<k/\t.a=(↑p.val:ℝ)^k*s.a/\t.b=(↑p.val:ℝ)^k*s.b) ∧
  ∀ v σ,y.1.2 v σ=y.2 v ((frobeniusAt v)^k*σ)
open Transfer.Prog in
private def tW (s t:Slot) (p:HPrime) (A B:z.localMat p):Env sW :=
 push _ (λ _=>Finset Nat.Primes) (HFinset hPrimes)
  (push _ (λ _=>ℝ) (fixed ℝ)
   (push _ (λ _=>Stamp) (fixed Stamp)
    (push _ (λ _=>Stamp) (fixed Stamp)
     (push _ (λρ:(ρ:uW)×RP ρ=>RP ρ.1) (z.localMat p)
      (push uW RP (z.localMat p)
       (push _ (λ _=>Type) (fixed Type)
        (push _ (λ _=>Nat.Primes) (fixed Nat.Primes)
         (push Unit (λ _=>StationField) (fixed StationField) empty z.k) p) z.L) A) B) s) t) z.slotCap) z.primes
open Transfer.Prog in
set_option maxHeartbeats 900000 in
private lemma zmK (s t:Slot) (p:HPrime) (A B:z.localMat p) :
   z.x5 s t p A B↔readProp sW zmx (tW z s t p A B) ∧
    z.OkLocal A/\z.OkLocal B/\z.Coherent A/\z.Coherent B:=by
 have h:(∃ k,z.Pairing s t p k /\ ∀ v σ,A v σ=B v (z.k.asHigh v k σ)) ↔
    readProp sW zmx (tW z s t p A B):=by
   unfold tW
   refine (askSt (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 start z.k) p) z.L) A) B) s) t) z.slotCap) z.primes) _).use ?_
   rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩
   rfl
 rw [← h]
 constructor
 · rintro ⟨k,hk,a,b,c,d,e⟩
   exact ⟨⟨k,hk,e⟩,a,b,c,d⟩
 · rintro ⟨⟨k,hk,e⟩,a,b,c,d⟩
   exact ⟨k,hk,a,b,c,d,e⟩
set_option maxHeartbeats 950000 in
lemma qQf:Legal z.x5:=by
 suffices ∀ (I:Probe) (s:I->Slot) (t:I->Slot) (p:I->HPrime) (A:∀ i,z.localMat (p i)) (B:∀ i,z.localMat (p i)),
   Plot s->Plot t->Plot p->Plot A->Plot B →
   Plot (λi=>z.x5 (s i) (t i) (p i) (A i) (B i)) by
   refine legal_fun λ _ _ hs =>
    plot_fun λ _ j1 _ ht =>
    plot_fun λ _ j2 _ hp =>
    plot_fun λ _ j3 _ hA =>
    plot_fun λ _ j4 _ hB =>
     this _ _ _ _ _ _
      ((((hs.reindex j1).reindex j2).reindex j3).reindex j4) (((ht.reindex j2).reindex j3).reindex j4) ((hp.reindex j3).reindex j4) (hA.reindex j4) hB
 intro I s t p A B hs ht hp hA hB
 simp only [zmK]
 refine Plot.app (Plot.app (legal_and I) ?_) ?_
 · unfold tW
   exact plot_readProp _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _
    (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (legal_auto (push Unit (λ _=>StationField) (fixed StationField) empty z.k) I) hp)
    (legal_auto z.L I)) hA) hB) hs) ht) (legal_auto z.slotCap I)) (legal_auto z.primes I))
 refine Plot.app (Plot.app (legal_and I) ?_) ?_
 · unfold OkLocal NF.localCore
   exact plot_readProp _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (legal_auto (push Unit (λ _=>StationField) (fixed StationField) empty z.k) I) hp) (legal_auto z.L I)) hA)
 refine Plot.app (Plot.app (legal_and I) ?_) ?_
 · unfold OkLocal NF.localCore
   exact plot_readProp _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (legal_auto (push Unit (λ _=>StationField) (fixed StationField) empty z.k) I) hp) (legal_auto z.L I)) hB)
 refine Plot.app (Plot.app (legal_and I) ?_) ?_
 · unfold Coherent
   exact plot_readProp _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (legal_auto (push Unit (λ _=>StationField) (fixed StationField) empty z.k) I) hp) (legal_auto z.L I)) hA)
 · unfold Coherent
   exact plot_readProp _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (legal_auto (push Unit (λ _=>StationField) (fixed StationField) empty z.k) I) hp) (legal_auto z.L I)) hB)
end Params
namespace Sync
variable {z:Plates true} [Rooted z] {U} (w:Sync z U)
include w
lemma focus {s t r u p} (v:z.XH s t r u p) :
  (z.focus s t r u p).image (z.glaze U s t p)<=z.glaze U r u p:=by
 obtain ⟨_,h,a,b,j⟩:=v
 rw [Plates.glaze, <- Hom.image_comp,(z.focus_comm h a b j).1,Hom.image_comp]
 exact Hom.image_mono _ (w.resY h.low h.has a z.valid_canon)
lemma beam {s t p A B} (v:z.x5 s t p A B) :
  (z.beam s t p A B).image (z.glaze U s t p)<=z.glaze U s t p:=by
 obtain ⟨_,h,a,b,c,d,e⟩:=v
 rw [Plates.glaze, <- Hom.image_comp,(z.beam_comm h a b c d e).1,Hom.image_comp]
 exact Hom.image_mono _ (w.fly h.low h.has z.valid_canon z.valid_canon
  (z.flies_coherent a c le_rfl le_rfl s))
end Sync
open HX.Obj
namespace Span
variable {z:Plates true} [Rooted z] (b:Span z)
open Transfer.Prog in
lemma zmF {I:Probe} {A:I->z.branch} (h:Plot A) :
  Plot (λi=>z.qbA (A i)):=by
 have hn:Plot (λi=>NF.total (A i)) :=
  plot_read _ _ _ (plot_push _ _ (legal_auto _ I) h)
 exact legal_truth.map (Lift.plot_map₂ (λl r:ℝ=>l<=r)
  (Lift.plot_map₂ (λl r:ℝ=>l/r) hn (legal_auto (z.n:Hy ℝ) I)) (legal_auto z.ledge I))
open Transfer.Prog in
lemma zmD {I:Probe} {s:I->Slot} {p:I->HPrime} {m n:I->Mode}
  {A:∀ i,z.localMat (p i)} (hs:Plot s) (hp:Plot p) (hm:Plot m) (hn:Plot n) (ha:Plot A) :
  Plot (λi=>z.Flies (s i) (p i) (m i) (n i) (A i)):=by
 exact plot_readProp _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _
  (plot_push _ _ (legal_auto _ I) hs) hp) hm) hn) ha)
lemma nG {s} (hs:z.Live s) :
  Frames (b.rx s.mu) (z.restrict b.L s.mu) (z.restrict b.U s.mu) :=
 b.fx (show z.Slim s.mu from ⟨s.mu_pos.le,hs.lt.le.trans (znZ z.toParams)⟩)
open Transfer.Prog in
private lemma zmJ {I:Probe} {A:I->z.mat} (h:Plot A) :
  Plot (λi=>z.OK (A i)):=by
 unfold Params.OK NF.OK
 exact plot_readProp _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _
  (plot_push _ _ (legal_auto empty I) (legal_auto z.k I)) (legal_auto z.L I)) (legal_auto z.L I)) h)
private lemma JB {I:Probe} {s:I->Slot} (h:Plot s) :
  Plot (λi=>(s i).mu) :=
 Lift.plot_map₂ (λl r:ℝ=>l*r) (Lift.plot_map Stamp.t h)
  (Lift.plot_map Band.ell (Lift.plot_map Stamp.toBand h))
private lemma G5 {G:Scale} {κ:Sig G} {C:HX G κ} {I:Probe}
  {X Y U V:I->C.Obj} {r:∀ i,Trace (X i) (U i)} {s:∀ i,Trace (Y i) (V i)}
  {f:∀ i,HX.Hom (X i) (Y i)} {P:I->Prop}
  (hx:Plot X) (hy:Plot Y) (hu:Plot U) (hv:Plot V)
  (hr:Plot r) (hs:Plot s) (hf:Plot f) (hp:Plot P)
  (h:∀ i,P i->Preserves (r i) (s i) (f i)) :
  Plot (λi=>etch (r i) (s i) (f i) (P i) (h i)) :=
 (((((((((legal_etch I).app hx).app hy).app hu).app hv).app hr).app hs).app hf).app hp).app (plot_proof h)
def KN (x y:fixed ℝ) (A:z.mat):HX.Hom (b.sheets.V x) (b.sheets.V y) :=
 etch (b.rx x) (b.rx y) (z.vx x y A)
  (z.qbl x y A) (by
   intro hj
   exact Preserves.between
    (b.fx hj.1) (b.fx hj.2.1)
    (b.syncL.vx (z.qGW hj))
    (b.syncU.vx (z.qGW hj)))
set_option maxHeartbeats 550000 in
lemma qOP:Legal b.KN:=by
 unfold KN
 refine legal_fun λJ x a => ?_
 refine plot_fun λJ_1 r x_1 a_1 => ?_
 refine plot_fun λJ_2 r_1 x_2 a_2 => ?_
 have v0:=(Plot.app (Sheets.legal_V z.toSheets J_2) (((a).reindex r).reindex r_1))
 have v1:=(Plot.app (Sheets.legal_V z.toSheets J_2) ((a_1).reindex r_1))
 have v2:=(Plot.app (Sheets.legal_V (sheets b) J_2) (((a).reindex r).reindex r_1))
 have v3:=(Plot.app (Sheets.legal_V (sheets b) J_2) ((a_1).reindex r_1))
 have v4:=(Plot.app (qP8 b J_2) (((a).reindex r).reindex r_1))
 have v5:=(Plot.app (qP8 b J_2) ((a_1).reindex r_1))
 have v6:=(Plot.app (Plot.app (Plot.app (Plates.legal_vx z J_2) (((a).reindex r).reindex r_1)) ((a_1).reindex r_1)) a_2)
 have v7:=(Plot.app (Plot.app (Plot.app (Params.qO7 z.toParams J_2) (((a).reindex r).reindex r_1)) ((a_1).reindex r_1)) a_2)
 exact G5 v0 v1 v2 v3 v4 v5 v6 v7 _
def LN (p:HPrime) (x y:fixed ℝ) (A:z.mat):HX.Hom (b.sheets.Vy x p) (b.sheets.Vy y p) :=
 etch (b.rf x p) (b.rf y p) (z.vy p x y A)
  (z.Has p/\z.qbl x y A) (by
   rintro ⟨hp,hj⟩
   exact Preserves.between
    (b.ff hj.1 hp) (b.ff hj.2.1 hp)
    (b.syncL.vy hp (z.qGW hj))
    (b.syncU.vy hp (z.qGW hj)))
set_option maxHeartbeats 550000 in
lemma qOQ:Legal b.LN:=by
 unfold LN
 refine legal_fun λJ x a => ?_
 refine plot_fun λJ_1 r x_1 a_1 => ?_
 refine plot_fun λJ_2 r_1 x_2 a_2 => ?_
 refine plot_fun λJ_3 r_2 x_3 a_3 => ?_
 have v0:=(Plot.app (Plot.app (Sheets.legal_Vy z.toSheets J_3) (((a_1).reindex r_1).reindex r_2)) ((((a).reindex r).reindex r_1).reindex r_2))
 have v1:=(Plot.app (Plot.app (Sheets.legal_Vy z.toSheets J_3) ((a_2).reindex r_2)) ((((a).reindex r).reindex r_1).reindex r_2))
 have v2:=(Plot.app (Plot.app (Sheets.legal_Vy (sheets b) J_3) (((a_1).reindex r_1).reindex r_2)) ((((a).reindex r).reindex r_1).reindex r_2))
 have v3:=(Plot.app (Plot.app (Sheets.legal_Vy (sheets b) J_3) ((a_2).reindex r_2)) ((((a).reindex r).reindex r_1).reindex r_2))
 have v4:=(Plot.app (Plot.app (qP1 b J_3) (((a_1).reindex r_1).reindex r_2)) ((((a).reindex r).reindex r_1).reindex r_2))
 have v5:=(Plot.app (Plot.app (qP1 b J_3) ((a_2).reindex r_2)) ((((a).reindex r).reindex r_1).reindex r_2))
 have v6:=(Plot.app (Plot.app (Plot.app (Plot.app (Plates.legal_vy z J_3) ((((a).reindex r).reindex r_1).reindex r_2)) (((a_1).reindex r_1).reindex r_2)) ((a_2).reindex r_2)) a_3)
 have v7:=(((legal_and J_3).app (m7 z.toParams (((a.reindex r).reindex r_1).reindex r_2))).app ((((Params.qO7 z.toParams J_3).app ((a_1.reindex r_1).reindex r_2)).app (a_2.reindex r_2)).app a_3))
 exact G5 v0 v1 v2 v3 v4 v5 v6 v7 _
def etch_vy₂ (p:HPrime) (x y:fixed ℝ) (A:z.mat):HX.Hom (b.sheets.V₂ x p) (b.sheets.V₂ y p) :=
 etch (b.rf₂ x p) (b.rf₂ y p) (z.vy₂ p x y A)
  (z.Has p/\z.qbl x y A) (by
   rintro ⟨hp,hj⟩
   exact Preserves.between
    (b.ff₂ hj.1 hp) (b.ff₂ hj.2.1 hp)
    (b.syncL.vy₂ hp (z.qGW hj))
    (b.syncU.vy₂ hp (z.qGW hj)))
set_option maxHeartbeats 550000 in
lemma legal_etch_vy₂:Legal b.etch_vy₂:=by
 unfold etch_vy₂
 refine legal_fun λJ x a => ?_
 refine plot_fun λJ_1 r x_1 a_1 => ?_
 refine plot_fun λJ_2 r_1 x_2 a_2 => ?_
 refine plot_fun λJ_3 r_2 x_3 a_3 => ?_
 have v0:=(Plot.app (Plot.app (Sheets.legal_V₂ z.toSheets J_3) (((a_1).reindex r_1).reindex r_2)) ((((a).reindex r).reindex r_1).reindex r_2))
 have v1:=(Plot.app (Plot.app (Sheets.legal_V₂ z.toSheets J_3) ((a_2).reindex r_2)) ((((a).reindex r).reindex r_1).reindex r_2))
 have v2:=(Plot.app (Plot.app (Sheets.legal_V₂ (sheets b) J_3) (((a_1).reindex r_1).reindex r_2)) ((((a).reindex r).reindex r_1).reindex r_2))
 have v3:=(Plot.app (Plot.app (Sheets.legal_V₂ (sheets b) J_3) ((a_2).reindex r_2)) ((((a).reindex r).reindex r_1).reindex r_2))
 have v4:=(Plot.app (Plot.app (legal_rf₂ b J_3) (((a_1).reindex r_1).reindex r_2)) ((((a).reindex r).reindex r_1).reindex r_2))
 have v5:=(Plot.app (Plot.app (legal_rf₂ b J_3) ((a_2).reindex r_2)) ((((a).reindex r).reindex r_1).reindex r_2))
 have v6:=(Plot.app (Plot.app (Plot.app (Plot.app (Plates.legal_vy₂ z J_3) ((((a).reindex r).reindex r_1).reindex r_2)) (((a_1).reindex r_1).reindex r_2)) ((a_2).reindex r_2)) a_3)
 have v7:=(((legal_and J_3).app (m7 z.toParams (((a.reindex r).reindex r_1).reindex r_2))).app ((((Params.qO7 z.toParams J_3).app ((a_1.reindex r_1).reindex r_2)).app (a_2.reindex r_2)).app a_3))
 exact G5 v0 v1 v2 v3 v4 v5 v6 v7 _
def yN (s:Slot) (x:fixed ℝ):HX.Hom (b.sheets.V x) (b.sheets.V s.mu) :=
 etch (b.rx x) (b.rx s.mu) (z.ev s x)
  (z.Live s/\z.Slim x) (by
   rintro ⟨hs,hx⟩
   exact Preserves.between
    (b.fx hx) (b.nG hs)
    (b.syncL.ev hs (z.zzS hx))
    (b.syncU.ev hs (z.zzS hx)))
set_option maxHeartbeats 550000 in
lemma qOG:Legal b.yN:=by
 unfold yN
 refine legal_fun λJ x a => ?_
 refine plot_fun λJ_1 r x_1 a_1 => ?_
 have v0:=(Plot.app (Sheets.legal_V z.toSheets J_1) a_1)
 have v1:=(Plot.app (Sheets.legal_X z.toSheets J_1) ((a).reindex r))
 have v2:=(Plot.app (Sheets.legal_V (sheets b) J_1) a_1)
 have v3:=(Plot.app (Sheets.legal_V (sheets b) J_1) (JB (a.reindex r)))
 have v4:=(Plot.app (qP8 b J_1) a_1)
 have v5:=(Plot.app (qP8 b J_1) (JB (a.reindex r)))
 have v6:=(Plot.app (Plot.app (Plates.legal_ev z J_1) ((a).reindex r)) a_1)
 have v7:=(((legal_and J_1).app (n7 z.toParams (a.reindex r))).app ((Params.qQk z.toParams J_1).app a_1))
 exact G5 v0 v1 v2 v3 v4 v5 v6 v7 _
def wN (s:Slot) (A:z.branch):HX.Hom (b.sheets.V s.mu) (b.sheets.V s.mu) :=
 etch (b.rx s.mu) (b.rx s.mu) (z.br s A)
  (z.Live s/\z.qbA A) (by
   rintro ⟨hs,hd⟩
   exact Preserves.between
    (b.nG hs) (b.nG hs)
    (b.syncL.br hs (z.qSK hd))
    (b.syncU.br hs (z.qSK hd)))
set_option maxHeartbeats 450000 in
lemma qOE:Legal b.wN:=by
 unfold wN
 refine legal_fun λJ0 xs hs => ?_
 refine plot_fun λJ1 r1 xA hA => ?_
 have hs:=(hs.reindex r1)
 have hI:=Lift.plot_map Stamp.toBand hs
 have hmu:=Lift.plot_map₂ (λl r:ℝ=>l*r) (Lift.plot_map Stamp.t hs) (Lift.plot_map Band.ell hI)
 have hx:=(Sheets.legal_X z.toSheets J1).app hs
 have hV:=(Sheets.legal_V b.sheets J1).app hmu
 have hr:=(b.qP8 J1).app hmu
 have hb:=((z.legal_br J1).app hs).app hA
 have hp:=((legal_and J1).app (n7 z.toParams hs)).app (zmF (z:=z) hA)
 exact G5 hx hx hV hV hr hr hb hp _
def GN (s t:Slot):HX.Hom (b.sheets.V s.mu) (b.sheets.V t.mu) :=
 etch (b.rx s.mu) (b.rx t.mu) (z.res s t)
  (z.Live s/\t <= s) (by
   rintro ⟨hs,ht⟩
   exact Preserves.between
    (b.nG hs) (b.nG (hs.mono ht))
    ((b.syncL.res hs ht).le)
    ((b.syncU.res hs ht).le))
set_option maxHeartbeats 550000 in
lemma qON:Legal b.GN:=by
 unfold GN
 refine legal_fun λJ x a => ?_
 refine plot_fun λJ_1 r x_1 a_1 => ?_
 have v0:=(Plot.app (Sheets.legal_X z.toSheets J_1) ((a).reindex r))
 have v1:=(Plot.app (Sheets.legal_X z.toSheets J_1) a_1)
 have v2:=(Plot.app (Sheets.legal_V (sheets b) J_1) (JB (a.reindex r)))
 have v3:=(Plot.app (Sheets.legal_V (sheets b) J_1) (JB a_1))
 have v4:=(Plot.app (qP8 b J_1) (JB (a.reindex r)))
 have v5:=(Plot.app (qP8 b J_1) (JB a_1))
 have v6:=(Plot.app (Plot.app (Plates.legal_res z J_1) ((a).reindex r)) a_1)
 have v7:=(((legal_and J_1).app (n7 z.toParams (a.reindex r))).app (legal_truth.map (Lift.plot_map₂ (λl r:Stamp=>l<=r) a_1 (a.reindex r))))
 exact G5 v0 v1 v2 v3 v4 v5 v6 v7 _
def EN (s:Slot) (r:fixed ℝ):HX.Hom (b.sheets.V s.mu) (b.sheets.V s.mu) :=
 etch (b.rx s.mu) (b.rx s.mu) (z.rad s r)
  (z.Live s) (by
   intro hs
   exact Preserves.between
    (b.nG hs) (b.nG hs)
    ((b.syncL.cold hs).stable r)
    ((b.syncU.cold hs).stable r))
set_option maxHeartbeats 550000 in
lemma qOL:Legal b.EN:=by
 unfold EN
 refine legal_fun λJ x a => ?_
 refine plot_fun λJ_1 r x_1 a_1 => ?_
 have v0:=(Plot.app (Sheets.legal_X z.toSheets J_1) ((a).reindex r))
 have v1:=(Plot.app (Sheets.legal_X z.toSheets J_1) ((a).reindex r))
 have v2:=(Plot.app (Sheets.legal_V (sheets b) J_1) (JB (a.reindex r)))
 have v3:=(Plot.app (Sheets.legal_V (sheets b) J_1) (JB (a.reindex r)))
 have v4:=(Plot.app (qP8 b J_1) (JB (a.reindex r)))
 have v5:=(Plot.app (qP8 b J_1) (JB (a.reindex r)))
 have v6:=(Plot.app (Plot.app (Plates.legal_rad z J_1) ((a).reindex r)) a_1)
 have v7:=(n7 z.toParams (a.reindex r))
 exact G5 v0 v1 v2 v3 v4 v5 v6 v7 _
def ET (s:Slot) (p:HPrime) (x:fixed ℝ):HX.Hom (C:=b.sheets.H) (b.sheets.Vy x p) (b.hot s p .canon) :=
 etch (b.rf x p) (b.ry s p .canon) (z.ey s p x)
  (z.Live s/\z.Has p/\z.Slim x) (by
   rintro ⟨hs,hp,hx⟩
   exact Preserves.between
    (b.ff hx hp) (b.fy hs hp .canon)
    (b.syncL.ey hs hp (z.zzS hx))
    (b.syncU.ey hs hp (z.zzS hx)))
def IN (s t p m) :=
 etch (b.ry s p m) (b.ry t p m) (z.resY s t p m)
  (z.Live s/\z.Has p/\t <= s/\z.Board m) (by
   rintro ⟨hs,hp,ht,hm⟩
   exact Preserves.between
    (b.fy hs hp m) (b.fy (hs.mono ht) hp m)
    (b.syncL.resY hs hp ht (z.valid hm))
    (b.syncU.resY hs hp ht (z.valid hm)))
set_option maxHeartbeats 450000 in
lemma qOO:Legal b.IN:=by
 unfold IN
 refine legal_fun λJ0 xs hs => ?_
 refine plot_fun λJ1 r1 xt ht => ?_
 refine plot_fun λJ2 r2 xp hp => ?_
 refine plot_fun λJ3 r3 xm hm => ?_
 have hs:=(((hs.reindex r1).reindex r2).reindex r3)
 have ht:=((ht.reindex r2).reindex r3)
 have hp:=(hp.reindex r3)
 have hy:=(((z.legal_Y J3).app hs).app hp).app hm
 have hV:=(((b.legal_hot J3).app hs).app hp).app hm
 have hR:=(((b.oB J3).app hs).app hp).app hm
 have hy1:=(((z.legal_Y J3).app ht).app hp).app hm
 have hV1:=(((b.legal_hot J3).app ht).app hp).app hm
 have hR1:=(((b.oB J3).app ht).app hp).app hm
 have hcond:=(((legal_and J3).app (n7 z.toParams hs)).app (((legal_and J3).app (m7 z.toParams hp)).app (((legal_and J3).app (legal_truth.map (Lift.plot_map₂ (λv w:Stamp=>v<=w) ht hs))).app (QP z.toParams hm))))
 have hh:=(((((z.legal_resY J3).app hs).app ht).app hp).app hm)
 exact G5 hy hy1 hV hV1 hR hR1 hh hcond _
def FN (s p m r) :=
 etch (b.ry s p m) (b.ry s p m) (z.radY s p m r)
  (z.Live s/\z.Has p/\z.Board m) (by
   rintro ⟨hs,hp,hm⟩
   exact Preserves.between
    (b.fy hs hp m) (b.fy hs hp m)
    ((b.syncL.hot hs hp (z.valid hm)).stable r)
    ((b.syncU.hot hs hp (z.valid hm)).stable r))
set_option maxHeartbeats 450000 in
lemma qOM:Legal b.FN:=by
 unfold FN
 refine legal_fun λJ0 xs hs => ?_
 refine plot_fun λJ1 r1 xp hp => ?_
 refine plot_fun λJ2 r2 xm hm => ?_
 refine plot_fun λJ3 r3 xr hr => ?_
 have hs:=(((hs.reindex r1).reindex r2).reindex r3)
 have hp:=((hp.reindex r2).reindex r3)
 have hm:=(hm.reindex r3)
 have hy:=(((z.legal_Y J3).app hs).app hp).app hm
 have hV:=(((b.legal_hot J3).app hs).app hp).app hm
 have hR:=(((b.oB J3).app hs).app hp).app hm
 have hy1:=(((z.legal_Y J3).app hs).app hp).app hm
 have hV1:=(((b.legal_hot J3).app hs).app hp).app hm
 have hR1:=(((b.oB J3).app hs).app hp).app hm
 have hcond:=(((legal_and J3).app (n7 z.toParams hs)).app (((legal_and J3).app (m7 z.toParams hp)).app (QP z.toParams hm)))
 have hh:=(((((z.legal_radY J3).app hs).app hp).app hm).app hr)
 exact G5 hy hy1 hV hV1 hR hR1 hh hcond _
def zN (s p m n A) :=
 etch (b.ry s p m) (b.ry s p n) (z.fly s p m n A)
  (z.Live s/\z.Has p/\z.Board m/\z.Board n/\z.Flies s p m n A) (by
   rintro ⟨hs,hp,hm,hn,hf⟩
   exact Preserves.between
    (b.fy hs hp m) (b.fy hs hp n)
    (b.syncL.fly hs hp (z.valid hm) (z.valid hn) hf)
    (b.syncU.fly hs hp (z.valid hm) (z.valid hn) hf))
set_option maxHeartbeats 450000 in
lemma qOH:Legal b.zN:=by
 unfold zN
 refine legal_fun λJ0 xs hs => ?_
 refine plot_fun λJ1 r1 xp hp => ?_
 refine plot_fun λJ2 r2 xm hm => ?_
 refine plot_fun λJ3 r3 xn hn => ?_
 refine plot_fun λJ4 r4 xA hA => ?_
 have hs:=((((hs.reindex r1).reindex r2).reindex r3).reindex r4)
 have hp:=(((hp.reindex r2).reindex r3).reindex r4)
 have hm:=((hm.reindex r3).reindex r4)
 have hn:=(hn.reindex r4)
 have hy:=(((z.legal_Y J4).app hs).app hp).app hm
 have hV:=(((b.legal_hot J4).app hs).app hp).app hm
 have hR:=(((b.oB J4).app hs).app hp).app hm
 have hy1:=(((z.legal_Y J4).app hs).app hp).app hn
 have hV1:=(((b.legal_hot J4).app hs).app hp).app hn
 have hR1:=(((b.oB J4).app hs).app hp).app hn
 have hcond:=(((legal_and J4).app (n7 z.toParams hs)).app (((legal_and J4).app (m7 z.toParams hp)).app (((legal_and J4).app (QP z.toParams hm)).app (((legal_and J4).app (QP z.toParams hn)).app (zmD (z:=z) hs hp hm hn hA)))))
 have hh:=((((((z.legal_fly J4).app hs).app hp).app hm).app hn).app hA)
 exact (((((((((legal_etch J4).app hy).app hy1).app hV).app hV1).app hR).app hR1).app hh).app hcond).app (plot_proof _)
def etch_ey₂ (s:Slot) (p:HPrime) (x:fixed ℝ):HX.Hom (C:=b.sheets.H) (b.sheets.V₂ x p) (b.hot₂ s p) :=
 etch (b.rf₂ x p) (b.ry₂ s p) (z.ey₂ s p x)
  (z.Live s/\z.Has p/\z.Slim x) (by
   rintro ⟨hs,hp,hx⟩
   exact Preserves.between
    (b.ff₂ hx hp) (b.fy₂ hs hp)
    (b.syncL.ey₂ hs hp (z.zzS hx))
    (b.syncU.ey₂ hs hp (z.zzS hx)))
def etch_ver₂ (s p A) :=
 etch (b.ry₂ s p) (b.ry₂ s p) (z.ver₂ s p A)
  (z.Live s/\z.Has p/\z.OK A) (by
   rintro ⟨hs,hp,ho⟩
   exact Preserves.between
    (b.fy₂ hs hp) (b.fy₂ hs hp)
    (b.syncL.ver₂ hs hp ho)
    (b.syncU.ver₂ hs hp ho))
set_option maxHeartbeats 550000 in
lemma legal_etch_ver₂:Legal b.etch_ver₂:=by
 unfold etch_ver₂
 refine legal_fun λJ x a => ?_
 refine plot_fun λJ_1 r x_1 a_1 => ?_
 refine plot_fun λJ_2 r_1 x_2 a_2 => ?_
 have v0:=(Plot.app (Plot.app (Plates.legal_Y₂ z J_2) (((a).reindex r).reindex r_1)) ((a_1).reindex r_1))
 have v1:=(Plot.app (Plot.app (Plates.legal_Y₂ z J_2) (((a).reindex r).reindex r_1)) ((a_1).reindex r_1))
 have v2:=(Plot.app (Plot.app (legal_hot₂ b J_2) (((a).reindex r).reindex r_1)) ((a_1).reindex r_1))
 have v3:=(Plot.app (Plot.app (legal_hot₂ b J_2) (((a).reindex r).reindex r_1)) ((a_1).reindex r_1))
 have v4:=(Plot.app (Plot.app (legal_ry₂ b J_2) (((a).reindex r).reindex r_1)) ((a_1).reindex r_1))
 have v5:=(Plot.app (Plot.app (legal_ry₂ b J_2) (((a).reindex r).reindex r_1)) ((a_1).reindex r_1))
 have v6:=(Plot.app (Plot.app (Plot.app (Plates.legal_ver₂ z J_2) (((a).reindex r).reindex r_1)) ((a_1).reindex r_1)) a_2)
 have v7:=(((legal_and J_2).app (n7 z.toParams ((a.reindex r).reindex r_1))).app (((legal_and J_2).app (m7 z.toParams (a_1.reindex r_1))).app (zmJ (z:=z) a_2)))
 exact G5 v0 v1 v2 v3 v4 v5 v6 v7 _
def etch_res₂ (s t p) :=
 etch (b.ry₂ s p) (b.ry₂ t p) (z.res₂ s t p)
  (z.Live s/\z.Has p/\t <= s) (by
   rintro ⟨hs,hp,ht⟩
   exact Preserves.between
    (b.fy₂ hs hp) (b.fy₂ (hs.mono ht) hp)
    ((b.syncL.res₂ hs hp ht).le)
    ((b.syncU.res₂ hs hp ht).le))
set_option maxHeartbeats 550000 in
lemma legal_etch_res₂:Legal b.etch_res₂:=by
 unfold etch_res₂
 refine legal_fun λJ x a => ?_
 refine plot_fun λJ_1 r x_1 a_1 => ?_
 refine plot_fun λJ_2 r_1 x_2 a_2 => ?_
 have v0:=(Plot.app (Plot.app (Plates.legal_Y₂ z J_2) (((a).reindex r).reindex r_1)) a_2)
 have v1:=(Plot.app (Plot.app (Plates.legal_Y₂ z J_2) ((a_1).reindex r_1)) a_2)
 have v2:=(Plot.app (Plot.app (legal_hot₂ b J_2) (((a).reindex r).reindex r_1)) a_2)
 have v3:=(Plot.app (Plot.app (legal_hot₂ b J_2) ((a_1).reindex r_1)) a_2)
 have v4:=(Plot.app (Plot.app (legal_ry₂ b J_2) (((a).reindex r).reindex r_1)) a_2)
 have v5:=(Plot.app (Plot.app (legal_ry₂ b J_2) ((a_1).reindex r_1)) a_2)
 have v6:=(Plot.app (Plot.app (Plot.app (Plates.legal_res₂ z J_2) (((a).reindex r).reindex r_1)) ((a_1).reindex r_1)) a_2)
 have v7:=(((legal_and J_2).app (n7 z.toParams ((a.reindex r).reindex r_1))).app (((legal_and J_2).app (m7 z.toParams a_2)).app (legal_truth.map (Lift.plot_map₂ (λl r:Stamp=>l<=r) (a_1.reindex r_1) ((a.reindex r).reindex r_1)))))
 exact G5 v0 v1 v2 v3 v4 v5 v6 v7 _
def xN (p x y):HX.Hom (b.sheets.Vy x p) (b.sheets.Vy y p) :=
 etch (b.rf x p) (b.rf y p) (z.cut p x y)
  (z.Has p/\z.Slim x/\z.Slim y/\Params.Near y x) (by
   rintro ⟨hp,hx,hy,hk⟩
   exact Preserves.between
    (b.ff hx hp) (b.ff hy hp)
    (b.syncL.cut hp (z.zzS hy) (z.zzS hx) (z.near hk)).le
    (b.syncU.cut hp (z.zzS hy) (z.zzS hx) (z.near hk)).le)
set_option maxHeartbeats 550000 in
lemma qOF:Legal b.xN:=by
 unfold xN
 refine legal_fun λJ x a => ?_
 refine plot_fun λJ_1 r x_1 a_1 => ?_
 refine plot_fun λJ_2 r_1 x_2 a_2 => ?_
 have v0:=(Plot.app (Plot.app (Sheets.legal_Vy z.toSheets J_2) ((a_1).reindex r_1)) (((a).reindex r).reindex r_1))
 have v1:=(Plot.app (Plot.app (Sheets.legal_Vy z.toSheets J_2) a_2) (((a).reindex r).reindex r_1))
 have v2:=(Plot.app (Plot.app (Sheets.legal_Vy (sheets b) J_2) ((a_1).reindex r_1)) (((a).reindex r).reindex r_1))
 have v3:=(Plot.app (Plot.app (Sheets.legal_Vy (sheets b) J_2) a_2) (((a).reindex r).reindex r_1))
 have v4:=(Plot.app (Plot.app (qP1 b J_2) ((a_1).reindex r_1)) (((a).reindex r).reindex r_1))
 have v5:=(Plot.app (Plot.app (qP1 b J_2) a_2) (((a).reindex r).reindex r_1))
 have v6:=(Plot.app (Plot.app (Plot.app (Plates.legal_cut z J_2) (((a).reindex r).reindex r_1)) ((a_1).reindex r_1)) a_2)
 have v7:=(((legal_and J_2).app (m7 z.toParams ((a.reindex r).reindex r_1))).app (((legal_and J_2).app ((Params.qQk z.toParams J_2).app (a_1.reindex r_1))).app (((legal_and J_2).app ((Params.qQk z.toParams J_2).app a_2)).app (legal_truth.map (Lift.plot_map₂ (λl r:ℝ=>l<=r) a_2 (Lift.plot_map₂ (λl r:ℝ=>l+r) (a_1.reindex r_1) (legal_auto ((Ej 30)⁻¹) J_2)))))))
 exact G5 v0 v1 v2 v3 v4 v5 v6 v7 _
def uN (p:HPrime) (x a r:fixed ℝ):HX.Hom (b.sheets.Vy x p) (b.sheets.Vy x p) :=
 etch (b.rf x p) (b.rf x p) (z.arc p x a r)
  (z.Has p/\z.Slim x/\0<(a:(fixed ℝ))) (by
   rintro ⟨hp,hx,ha⟩
   exact Preserves.between
    (b.ff hx hp) (b.ff hx hp)
    (b.syncL.arc hp hx ha r)
    (b.syncU.arc hp hx ha r))
set_option maxHeartbeats 550000 in
lemma qOC:Legal b.uN:=by
 unfold uN
 refine legal_fun λJ x a => ?_
 refine plot_fun λJ_1 r x_1 a_1 => ?_
 refine plot_fun λJ_2 r_1 x_2 a_2 => ?_
 refine plot_fun λJ_3 r_2 x_3 a_3 => ?_
 have v0:=(Plot.app (Plot.app (Sheets.legal_Vy z.toSheets J_3) (((a_1).reindex r_1).reindex r_2)) ((((a).reindex r).reindex r_1).reindex r_2))
 have v1:=(Plot.app (Plot.app (Sheets.legal_Vy z.toSheets J_3) (((a_1).reindex r_1).reindex r_2)) ((((a).reindex r).reindex r_1).reindex r_2))
 have v2:=(Plot.app (Plot.app (Sheets.legal_Vy (sheets b) J_3) (((a_1).reindex r_1).reindex r_2)) ((((a).reindex r).reindex r_1).reindex r_2))
 have v3:=(Plot.app (Plot.app (Sheets.legal_Vy (sheets b) J_3) (((a_1).reindex r_1).reindex r_2)) ((((a).reindex r).reindex r_1).reindex r_2))
 have v4:=(Plot.app (Plot.app (qP1 b J_3) (((a_1).reindex r_1).reindex r_2)) ((((a).reindex r).reindex r_1).reindex r_2))
 have v5:=(Plot.app (Plot.app (qP1 b J_3) (((a_1).reindex r_1).reindex r_2)) ((((a).reindex r).reindex r_1).reindex r_2))
 have v6:=(Plot.app (Plot.app (Plot.app (Plot.app (Plates.legal_arc z J_3) ((((a).reindex r).reindex r_1).reindex r_2)) (((a_1).reindex r_1).reindex r_2)) ((a_2).reindex r_2)) a_3)
 have v7:=(((legal_and J_3).app (m7 z.toParams (((a.reindex r).reindex r_1).reindex r_2))).app (((legal_and J_3).app ((Params.qQk z.toParams J_3).app ((a_1.reindex r_1).reindex r_2))).app (legal_truth.map (Lift.plot_map₂ (λl r:ℝ=>l<r) (legal_auto (0:Hy ℝ) J_3) (a_2.reindex r_2)))))
 exact G5 v0 v1 v2 v3 v4 v5 v6 v7 _
def DN (s t p) :=
 etch (b.ry s p .canon) (b.rl s t p) (z.lo s t p)
  (z.TA s t p) (by
   intro hw
   exact Preserves.between
    (b.fy hw.choose_spec.low hw.choose_spec.has .canon) (b.fl hw.choose_spec)
    (le_rfl)
    (le_rfl))
set_option maxHeartbeats 550000 in
lemma qOK:Legal b.DN:=by
 unfold DN
 refine legal_fun λJ x a => ?_
 refine plot_fun λJ_1 r x_1 a_1 => ?_
 refine plot_fun λJ_2 r_1 x_2 a_2 => ?_
 have v0:=(Plot.app (Plot.app (Plot.app (Plates.legal_Y z J_2) (((a).reindex r).reindex r_1)) a_2) (legal_auto Mode.canon J_2))
 have v1:=(Plot.app (Plot.app (Plot.app (Plates.legal_Lens z J_2) (((a).reindex r).reindex r_1)) ((a_1).reindex r_1)) a_2)
 have v2:=(Plot.app (Plot.app (Plot.app (legal_hot b J_2) (((a).reindex r).reindex r_1)) a_2) (legal_auto Mode.canon J_2))
 have v3:=(Plot.app (Plot.app (Plot.app (xG b J_2) (((a).reindex r).reindex r_1)) ((a_1).reindex r_1)) a_2)
 have v4:=(Plot.app (Plot.app (Plot.app (oB b J_2) (((a).reindex r).reindex r_1)) a_2) (legal_auto Mode.canon J_2))
 have v5:=(Plot.app (Plot.app (Plot.app (SJ b J_2) (((a).reindex r).reindex r_1)) ((a_1).reindex r_1)) a_2)
 have v6:=(Plot.app (Plot.app (Plot.app (Plates.legal_lo z J_2) (((a).reindex r).reindex r_1)) ((a_1).reindex r_1)) a_2)
 have v7:=(Plot.app (Plot.app (Plot.app (Params.Pg z.toParams J_2) (((a).reindex r).reindex r_1)) ((a_1).reindex r_1)) a_2)
 exact G5 v0 v1 v2 v3 v4 v5 v6 v7 _
def CN (s t p) :=
 etch (b.ry t p .canon) (b.rl s t p) (z.hi s t p)
  (z.TA s t p) (by
   intro hw
   exact Preserves.between
    (b.fy hw.choose_spec.high hw.choose_spec.has .canon) (b.fl hw.choose_spec)
    ((b.syncL.hi hw.choose_spec).le)
    ((b.syncU.hi hw.choose_spec).le))
set_option maxHeartbeats 550000 in
lemma qOJ:Legal b.CN:=by
 unfold CN
 refine legal_fun λJ x a => ?_
 refine plot_fun λJ_1 r x_1 a_1 => ?_
 refine plot_fun λJ_2 r_1 x_2 a_2 => ?_
 have v0:=(Plot.app (Plot.app (Plot.app (Plates.legal_Y z J_2) ((a_1).reindex r_1)) a_2) (legal_auto Mode.canon J_2))
 have v1:=(Plot.app (Plot.app (Plot.app (Plates.legal_Lens z J_2) (((a).reindex r).reindex r_1)) ((a_1).reindex r_1)) a_2)
 have v2:=(Plot.app (Plot.app (Plot.app (legal_hot b J_2) ((a_1).reindex r_1)) a_2) (legal_auto Mode.canon J_2))
 have v3:=(Plot.app (Plot.app (Plot.app (xG b J_2) (((a).reindex r).reindex r_1)) ((a_1).reindex r_1)) a_2)
 have v4:=(Plot.app (Plot.app (Plot.app (oB b J_2) ((a_1).reindex r_1)) a_2) (legal_auto Mode.canon J_2))
 have v5:=(Plot.app (Plot.app (Plot.app (SJ b J_2) (((a).reindex r).reindex r_1)) ((a_1).reindex r_1)) a_2)
 have v6:=(Plot.app (Plot.app (Plot.app (Plates.legal_hi z J_2) (((a).reindex r).reindex r_1)) ((a_1).reindex r_1)) a_2)
 have v7:=(Plot.app (Plot.app (Plot.app (Params.Pg z.toParams J_2) (((a).reindex r).reindex r_1)) ((a_1).reindex r_1)) a_2)
 exact G5 v0 v1 v2 v3 v4 v5 v6 v7 _
def AN (s t r u p) :=
 etch (b.rl s t p) (b.rl r u p) (z.focus s t r u p)
  (z.XH s t r u p) (by
   intro hsight
   exact Preserves.between
    (b.fl hsight.choose_spec.1) (b.fl hsight.choose_spec.2.2.2)
    (b.syncL.focus hsight)
    (b.syncU.focus hsight))
set_option maxHeartbeats 550000 in
lemma qOI:Legal b.AN:=by
 unfold AN
 refine legal_fun λJ x a => ?_
 refine plot_fun λJ_1 r x_1 a_1 => ?_
 refine plot_fun λJ_2 r_1 x_2 a_2 => ?_
 refine plot_fun λJ_3 r_2 x_3 a_3 => ?_
 refine plot_fun λJ_4 r_3 x_4 a_4 => ?_
 have v0:=(Plot.app (Plot.app (Plot.app (Plates.legal_Lens z J_4) (((((a).reindex r).reindex r_1).reindex r_2).reindex r_3)) ((((a_1).reindex r_1).reindex r_2).reindex r_3)) a_4)
 have v1:=(Plot.app (Plot.app (Plot.app (Plates.legal_Lens z J_4) (((a_2).reindex r_2).reindex r_3)) ((a_3).reindex r_3)) a_4)
 have v2:=(Plot.app (Plot.app (Plot.app (xG b J_4) (((((a).reindex r).reindex r_1).reindex r_2).reindex r_3)) ((((a_1).reindex r_1).reindex r_2).reindex r_3)) a_4)
 have v3:=(Plot.app (Plot.app (Plot.app (xG b J_4) (((a_2).reindex r_2).reindex r_3)) ((a_3).reindex r_3)) a_4)
 have v4:=(Plot.app (Plot.app (Plot.app (SJ b J_4) (((((a).reindex r).reindex r_1).reindex r_2).reindex r_3)) ((((a_1).reindex r_1).reindex r_2).reindex r_3)) a_4)
 have v5:=(Plot.app (Plot.app (Plot.app (SJ b J_4) (((a_2).reindex r_2).reindex r_3)) ((a_3).reindex r_3)) a_4)
 have v6:=(Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plates.legal_focus z J_4) (((((a).reindex r).reindex r_1).reindex r_2).reindex r_3)) ((((a_1).reindex r_1).reindex r_2).reindex r_3)) (((a_2).reindex r_2).reindex r_3)) ((a_3).reindex r_3)) a_4)
 have v7:=(Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Params.qQh z.toParams J_4) (((((a).reindex r).reindex r_1).reindex r_2).reindex r_3)) ((((a_1).reindex r_1).reindex r_2).reindex r_3)) (((a_2).reindex r_2).reindex r_3)) ((a_3).reindex r_3)) a_4)
 exact G5 v0 v1 v2 v3 v4 v5 v6 v7 _
def vN (s t p A B) :=
 etch (b.rl s t p) (b.rl s t p) (z.beam s t p A B)
  (z.x5 s t p A B) (by
   intro hbeam
   exact Preserves.between
    (b.fl hbeam.choose_spec.1) (b.fl hbeam.choose_spec.1)
    (b.syncL.beam hbeam)
    (b.syncU.beam hbeam))
set_option maxHeartbeats 550000 in
lemma qOD:Legal b.vN:=by
 unfold vN
 refine legal_fun λJ x a => ?_
 refine plot_fun λJ_1 r x_1 a_1 => ?_
 refine plot_fun λJ_2 r_1 x_2 a_2 => ?_
 refine plot_fun λJ_3 r_2 x_3 a_3 => ?_
 refine plot_fun λJ_4 r_3 x_4 a_4 => ?_
 have v0:=(Plot.app (Plot.app (Plot.app (Plates.legal_Lens z J_4) (((((a).reindex r).reindex r_1).reindex r_2).reindex r_3)) ((((a_1).reindex r_1).reindex r_2).reindex r_3)) (((a_2).reindex r_2).reindex r_3))
 have v1:=(Plot.app (Plot.app (Plot.app (Plates.legal_Lens z J_4) (((((a).reindex r).reindex r_1).reindex r_2).reindex r_3)) ((((a_1).reindex r_1).reindex r_2).reindex r_3)) (((a_2).reindex r_2).reindex r_3))
 have v2:=(Plot.app (Plot.app (Plot.app (xG b J_4) (((((a).reindex r).reindex r_1).reindex r_2).reindex r_3)) ((((a_1).reindex r_1).reindex r_2).reindex r_3)) (((a_2).reindex r_2).reindex r_3))
 have v3:=(Plot.app (Plot.app (Plot.app (xG b J_4) (((((a).reindex r).reindex r_1).reindex r_2).reindex r_3)) ((((a_1).reindex r_1).reindex r_2).reindex r_3)) (((a_2).reindex r_2).reindex r_3))
 have v4:=(Plot.app (Plot.app (Plot.app (SJ b J_4) (((((a).reindex r).reindex r_1).reindex r_2).reindex r_3)) ((((a_1).reindex r_1).reindex r_2).reindex r_3)) (((a_2).reindex r_2).reindex r_3))
 have v5:=(Plot.app (Plot.app (Plot.app (SJ b J_4) (((((a).reindex r).reindex r_1).reindex r_2).reindex r_3)) ((((a_1).reindex r_1).reindex r_2).reindex r_3)) (((a_2).reindex r_2).reindex r_3))
 have v6:=(Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plates.legal_beam z J_4) (((((a).reindex r).reindex r_1).reindex r_2).reindex r_3)) ((((a_1).reindex r_1).reindex r_2).reindex r_3)) (((a_2).reindex r_2).reindex r_3)) ((a_3).reindex r_3)) a_4)
 have v7:=(Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Params.qQf z.toParams J_4) (((((a).reindex r).reindex r_1).reindex r_2).reindex r_3)) ((((a_1).reindex r_1).reindex r_2).reindex r_3)) (((a_2).reindex r_2).reindex r_3)) ((a_3).reindex r_3)) a_4)
 exact G5 v0 v1 v2 v3 v4 v5 v6 v7 _
private lemma zmA {G:Scale} {κ:Sig G} {C:HX G κ}
  (U:(fixed ℝ)->HPrime->C.Obj) (V:Slot->HPrime->C.Obj)
  (f:∀ s p x,HX.Hom (U x p) (V s p))
  (h:∀ (I:Probe) (s:I->Slot) (p:I->HPrime) (x:I->(fixed ℝ)),
   Plot s->Plot p->Plot x->Plot (λi=>f (s i) (p i) (x i))):Legal f :=
 legal_fun λ _ _ hs=>plot_fun λ _ r _ hp=>plot_fun λJ q _ hx =>
  h J _ _ _ ((hs.reindex r).reindex q) (hp.reindex q) hx
abbrev printing:Printing b.sheets where
 permit:=z.permit
 Y:=b.hot
 legal_Y:=b.legal_hot
 Y₂:=b.hot₂
 legal_Y₂:=b.legal_hot₂
 Lens:=b.lens
 legal_Lens:=b.xG
 tray:=b.mI
 legal_tray:=b.Fg
 pour:=b.spill
 legal_pour:=b.legal_spill
 cost:=b.flood
 legal_cost:=b.qOY
 vx:=b.KN
 legal_vx:=b.qOP
 vy:=b.LN
 legal_vy:=b.qOQ
 vy₂:=b.etch_vy₂
 legal_vy₂:=b.legal_etch_vy₂
 ev:=b.yN
 legal_ev:=b.qOG
 br:=b.wN
 legal_br:=b.qOE
 res:=b.GN
 legal_res:=b.qON
 rad:=b.EN
 legal_rad:=b.qOL
 ey:=b.ET
 legal_ey:=by
  refine zmA (C:=b.sheets.H) b.sheets.Vy (λs p=>b.hot s p .canon) b.ET ?_
  intro J_2 _ _ _ a a_1 a_2
  have v0:=(Plot.app (Plot.app (Sheets.legal_Vy z.toSheets J_2) a_2) a_1)
  have v1:=(Plot.app (Plot.app (Plot.app (Plates.legal_Y z J_2) a) a_1) (legal_auto Mode.canon J_2))
  have v2:=(Plot.app (Plot.app (Sheets.legal_Vy (sheets b) J_2) a_2) a_1)
  have v3:=(Plot.app (Plot.app (Plot.app (legal_hot b J_2) a) a_1) (legal_auto Mode.canon J_2))
  have v4:=(Plot.app (Plot.app (qP1 b J_2) a_2) a_1)
  have v5:=(Plot.app (Plot.app (Plot.app (oB b J_2) a) a_1) (legal_auto Mode.canon J_2))
  have v6:=(Plot.app (Plot.app (Plot.app (Plates.legal_ey z J_2) a) a_1) a_2)
  have v7:=(((legal_and J_2).app (n7 z.toParams a)).app (((legal_and J_2).app (m7 z.toParams a_1)).app ((Params.qQk z.toParams J_2).app a_2)))
  exact G5 v0 v1 v2 v3 v4 v5 v6 v7 _
 resY:=b.IN
 legal_resY:=b.qOO
 radY:=b.FN
 legal_radY:=b.qOM
 fly:=b.zN
 legal_fly:=b.qOH
 ey₂:=b.etch_ey₂
 legal_ey₂:=by
  refine zmA (C:=b.sheets.H) b.sheets.V₂ b.hot₂ b.etch_ey₂ ?_
  intro J_2 _ _ _ a a_1 a_2
  have v0:=(Plot.app (Plot.app (Sheets.legal_V₂ z.toSheets J_2) a_2) a_1)
  have v1:=(Plot.app (Plot.app (Plates.legal_Y₂ z J_2) a) a_1)
  have v2:=(Plot.app (Plot.app (Sheets.legal_V₂ (sheets b) J_2) a_2) a_1)
  have v3:=(Plot.app (Plot.app (legal_hot₂ b J_2) a) a_1)
  have v4:=(Plot.app (Plot.app (legal_rf₂ b J_2) a_2) a_1)
  have v5:=(Plot.app (Plot.app (legal_ry₂ b J_2) a) a_1)
  have v6:=(Plot.app (Plot.app (Plot.app (Plates.legal_ey₂ z J_2) a) a_1) a_2)
  have v7:=(((legal_and J_2).app (n7 z.toParams a)).app (((legal_and J_2).app (m7 z.toParams a_1)).app ((Params.qQk z.toParams J_2).app a_2)))
  exact G5 v0 v1 v2 v3 v4 v5 v6 v7 _
 ver₂:=b.etch_ver₂
 legal_ver₂:=b.legal_etch_ver₂
 res₂:=b.etch_res₂
 legal_res₂:=b.legal_etch_res₂
 cut:=b.xN
 legal_cut:=b.qOF
 arc:=b.uN
 legal_arc:=b.qOC
 lo:=b.DN
 legal_lo:=b.qOK
 hi:=b.CN
 legal_hi:=b.qOJ
 focus:=b.AN
 legal_focus:=b.qOI
 beam:=b.vN
 legal_beam:=b.qOD
abbrev paper:Plates false:=⟨b.sheets,b.printing⟩
lemma uQ {x y A} (hj:b.paper.Pass x y A) :
  Sends (b.rx x) (b.rx y) (z.vx x y A) (b.paper.vx x y A):=by
 change Sends (b.rx x) (b.rx y) (z.vx x y A) (b.KN x y A)
 unfold KN
 exact etch_spec (b.qGV hj)
lemma wH {p x y A} (hp:z.Has p) (hj:b.paper.Pass x y A) :
  Sends (b.rf x p) (b.rf y p) (z.vy p x y A) (b.paper.vy p x y A):=by
 change Sends (b.rf x p) (b.rf y p) (z.vy p x y A) (b.LN p x y A)
 unfold LN
 exact etch_spec ⟨hp,b.qGV hj⟩
lemma sends_vy₂ {p x y A} (hp:z.Has p) (hj:b.paper.Pass x y A) :
  Sends (b.rf₂ x p) (b.rf₂ y p) (z.vy₂ p x y A) (b.paper.vy₂ p x y A):=by
 change Sends (b.rf₂ x p) (b.rf₂ y p) (z.vy₂ p x y A) (b.etch_vy₂ p x y A)
 unfold etch_vy₂
 exact etch_spec ⟨hp,b.qGV hj⟩
lemma W7 {s x} (hs:z.Live s) (hx:b.paper.Width x) :
  Sends (b.rx x) (b.rx s.mu) (z.ev s x) (b.paper.ev s x):=by
 change Sends (b.rx x) (b.rx s.mu) (z.ev s x) (b.yN s x)
 unfold yN
 exact etch_spec ⟨hs,b.slim hx⟩
lemma O6 {s A} (hs:z.Live s) (hd:b.paper.CheapB A) :
  Sends (b.rx s.mu) (b.rx s.mu) (z.br s A) (b.paper.br s A):=by
 change Sends (b.rx s.mu) (b.rx s.mu) (z.br s A) (b.wN s A)
 unfold wN
 exact etch_spec ⟨hs,b.qSI hd⟩
lemma tQ {s t} (hs:z.Live s) (ht:t <= s) :
  Sends (b.rx s.mu) (b.rx t.mu) (z.res s t) (b.paper.res s t):=by
 change Sends (b.rx s.mu) (b.rx t.mu) (z.res s t) (b.GN s t)
 unfold GN
 exact etch_spec ⟨hs,ht⟩
lemma bL {s} (hs:z.Live s) (r) :
  Sends (b.rx s.mu) (b.rx s.mu) (z.rad s r) (b.paper.rad s r):=by
 change Sends (b.rx s.mu) (b.rx s.mu) (z.rad s r) (b.EN s r)
 unfold EN
 exact etch_spec hs
lemma X7 {s p x} (hs:z.Live s) (hp:z.Has p) (hx:b.paper.Width x) :
  Sends (b.rf x p) (b.ry s p .canon) (z.ey s p x) (b.paper.ey s p x):=by
 change Sends (b.rf x p) (b.ry s p .canon) (z.ey s p x) (b.ET s p x)
 unfold ET
 exact etch_spec ⟨hs,hp,b.slim hx⟩
lemma P6 {s t p m} (hs:z.Live s) (hp:z.Has p) (ht:t <= s) (hm:b.paper.Valid m) :
  Sends (b.ry s p m) (b.ry t p m) (z.resY s t p m) (b.paper.resY s t p m):=by
 change Sends (b.ry s p m) (b.ry t p m) (z.resY s t p m) (b.IN s t p m)
 unfold IN
 exact etch_spec ⟨hs,hp,ht,b.board hm⟩
lemma fL {s p m} (hs:z.Live s) (hp:z.Has p) (hm:b.paper.Valid m) (r) :
  Sends (b.ry s p m) (b.ry s p m) (z.radY s p m r) (b.paper.radY s p m r):=by
 change Sends (b.ry s p m) (b.ry s p m) (z.radY s p m r) (b.FN s p m r)
 unfold FN
 exact etch_spec ⟨hs,hp,b.board hm⟩
lemma U4 {s p m n A} (hs:z.Live s) (hp:z.Has p) (hm:b.paper.Valid m)
  (hn:b.paper.Valid n) (hf:z.Flies s p m n A) :
  Sends (b.ry s p m) (b.ry s p n) (z.fly s p m n A) (b.paper.fly s p m n A):=by
 change Sends (b.ry s p m) (b.ry s p n) (z.fly s p m n A) (b.zN s p m n A)
 unfold zN
 exact etch_spec ⟨hs,hp,b.board hm,b.board hn,hf⟩
lemma sends_ey₂ {s p x} (hs:z.Live s) (hp:z.Has p) (hx:b.paper.Width x) :
  Sends (b.rf₂ x p) (b.ry₂ s p) (z.ey₂ s p x) (b.paper.ey₂ s p x):=by
 change Sends (b.rf₂ x p) (b.ry₂ s p) (z.ey₂ s p x) (b.etch_ey₂ s p x)
 unfold etch_ey₂
 exact etch_spec ⟨hs,hp,b.slim hx⟩
lemma sends_ver₂ {s p A} (hs:z.Live s) (hp:z.Has p) (ho:z.OK A) :
  Sends (b.ry₂ s p) (b.ry₂ s p) (z.ver₂ s p A) (b.paper.ver₂ s p A):=by
 change Sends (b.ry₂ s p) (b.ry₂ s p) (z.ver₂ s p A) (b.etch_ver₂ s p A)
 unfold etch_ver₂
 exact etch_spec ⟨hs,hp,ho⟩
lemma sends_res₂ {s t p} (hs:z.Live s) (hp:z.Has p) (ht:t <= s) :
  Sends (b.ry₂ s p) (b.ry₂ t p) (z.res₂ s t p) (b.paper.res₂ s t p):=by
 change Sends (b.ry₂ s p) (b.ry₂ t p) (z.res₂ s t p) (b.etch_res₂ s t p)
 unfold etch_res₂
 exact etch_spec ⟨hs,hp,ht⟩
lemma SE {p x y} (hp:z.Has p) (hx:b.paper.Width x) (hy:b.paper.Width y)
  (hk:(AlmostLE b.paper.sharp.v y x)) :
  Sends (b.rf x p) (b.rf y p) (z.cut p x y) (b.paper.cut p x y):=by
 change Sends (b.rf x p) (b.rf y p) (z.cut p x y) (b.xN p x y)
 unfold xN
 exact etch_spec ⟨hp,b.slim hx,b.slim hy,b.near hk⟩
lemma N6 {p x a} (hp:z.Has p) (hx:b.paper.Width x) (ha:0<(a:(fixed ℝ))) (r) :
  Sends (b.rf x p) (b.rf x p) (z.arc p x a r) (b.paper.arc p x a r):=by
 change Sends (b.rf x p) (b.rf x p) (z.arc p x a r) (b.uN p x a r)
 unfold uN
 exact etch_spec ⟨hp,b.slim hx,ha⟩
lemma sends_lo {s t p} (hw:z.TA s t p) :
  Sends (b.ry s p .canon) (b.rl s t p) (z.lo s t p) (b.paper.lo s t p):=by
 change Sends (b.ry s p .canon) (b.rl s t p) (z.lo s t p) (b.DN s t p)
 unfold DN
 exact etch_spec hw
lemma TE {s t p} (hw:z.TA s t p) :
  Sends (b.ry t p .canon) (b.rl s t p) (z.hi s t p) (b.paper.hi s t p):=by
 change Sends (b.ry t p .canon) (b.rl s t p) (z.hi s t p) (b.CN s t p)
 unfold CN
 exact etch_spec hw
lemma zwH {s t r u p} (hsight:z.XH s t r u p) :
  Sends (b.rl s t p) (b.rl r u p) (z.focus s t r u p) (b.paper.focus s t r u p):=by
 change Sends (b.rl s t p) (b.rl r u p) (z.focus s t r u p) (b.AN s t r u p)
 unfold AN
 exact etch_spec hsight
lemma zwA {s t p A B} (hbeam:z.x5 s t p A B) :
  Sends (b.rl s t p) (b.rl s t p) (z.beam s t p A B) (b.paper.beam s t p A B):=by
 change Sends (b.rl s t p) (b.rl s t p) (z.beam s t p A B) (b.vN s t p A B)
 unfold vN
 exact etch_spec hbeam
lemma port {s p q m} (hs:z.Live s) (hp:z.Has p)
  (hq:b.paper.Seat q) (hm:b.paper.Valid m) :
  Ported (b.ry₂ s p) (b.ry s p m) (z.pour s p q m) (b.paper.pour s p q m):=by
 have i:=b.ziq hs hp q m
 rw [b.qeU hq hm] at i
 exact i
end Span
end Square
namespace Square
open NSA Growth HX
section
open HX.Obj
variable {G:Scale} {κ:Sig G} {C:HX G κ} {o:Obs G}
variable {X Y Z X' Y' Z':C.Obj}
variable {r:Trace X X'} {s:Trace Y Y'} {t:Trace Z Z'}
variable {L U:X.Sub} {K V:Y.Sub}
variable {f:(HX.Hom X Y)} {f':(HX.Hom X' Y')}
lemma Frames.zlM (h:Frames r L U)
  (zero:∀ {x:X.El ⊤} {x'},Match r x x'→f x=0->f' x'=0) :
  f'.rank<=U.leak f.ker - L.leak f.ker:=by
 have i:r.down f.ker<=f'.ker:=by
  rw [Sub.le_iff]
  intro _ a
  obtain ⟨_,k,m⟩:=mem_down.mp a
  exact Hom.mem_ker.mpr (zero m (Hom.mem_ker.mp k))
 rw [← h.cost]
 unfold Hom.rank
 linarith [Sub.dim_mono i,f'.dim_ker_add_range]
end
open HX.Obj
namespace Span
variable {z:Plates true} [Rooted z] (b:Span z)
set_option maxHeartbeats 650000 in
lemma current {s p} (hs:z.Live s) (hp:z.Has p) {I:NSA.Obj.{0}} [z.G.Small I]
  {t:I->Slot} {A:I->z.localMat p}
  (lt:Legal t) (la:Legal A) (le:∀ i,t i <= s)
  (f:∀ i,z.Flies s p .canon .canon (A i)) :
  @Plates.fluency _ b.paper s p I ‹_› t A ≤
   b.spread (Hom.pi (λi=>z.rayCanon s p (t i) (A i))).ker:=by
 refine (b.fy hs hp .canon).zlM ?_
 intro x x' m k
 apply El.pi_ext;intro i
 have lp:Legal (λi=>b.paper.Y (t i) p .canon) :=
  λ _=>plot_fun λJ _ _ hi =>
   (((b.paper.legal_Y J).app ((lt J).app hi)).app (legal_auto p J)).app (legal_auto Mode.canon J)
 have lf:Legal (λi=>b.paper.rayCanon s p (t i) (A i)) :=
  λ _=>plot_fun λJ _ _ hi =>
   ((((b.paper.legal_rayCanon J).app (legal_auto s J)).app (legal_auto p J)).app
    ((lt J).app hi)).app ((la J).app hi)
 have lz:Legal (λi=>z.Y (t i) p .canon) :=
  λ _=>plot_fun λJ _ _ hi =>
   (((z.legal_Y J).app ((lt J).app hi)).app (legal_auto p J)).app (legal_auto Mode.canon J)
 have lg:Legal (λi=>z.rayCanon s p (t i) (A i)) :=
  λ _=>plot_fun λJ _ _ hi =>
   ((((z.legal_rayCanon J).app (legal_auto s J)).app (legal_auto p J)).app
    ((lt J).app hi)).app ((la J).app hi)
 erw [Hom.eval_pi (x:=x') (i:=i) lp lf,El.eval_zero]
 have d:=b.paper.valid_canon
 have e:=(b.P6 hs hp (le i) d).comp (b.U4 hs hp d d (f i))
 apply e.target.eq (e.sends m)
 erw [← Plates.rayCanon, <- Hom.eval_pi (x:=x) (i:=i) lz lg,k,El.eval_zero]
 exact Match.zero
lemma fill :
   ∃ c d:Span z,z.unit=b.amount+c.amount+d.amount ∧
    ∀ {s p} {Y:z.H.Obj} (f:(HX.Hom (z.Y s p .canon) Y)),
     b.spread f.ker+c.spread f.ker+d.spread f.ker<=f.rank:=by
 obtain ⟨V,v,all⟩:=Rooted.top (z:=z)
 refine ⟨⟨⊥,b.L,bot_le,z.qxn,b.syncL⟩,⟨b.U,V,all _,b.syncU,v⟩,?_,?_⟩
 · have t:z.restrict V 1 = ⊤ := by
    apply top_unique
    rw [← Sub.zone_le,z.zPo]
    exact le_inf (all _) le_rfl
   have w:z.mass V=z.unit:=by
    rw [Sheets.mass,t,Sub.dim_top,z.dim_V_mass (show z.Width 1 from ⟨zero_le_one,z.d.mod_one⟩),Scale.res_one,mul_one]
   simp only [amount,z.qU1,w]
   ring
 intro s p Y f
 have i:=Sub.leak_mono_left (show z.knot V s p .canon <= ⊤ from le_top) f.ker
 rw [Sub.top_leak] at i
 simp only [spread,Hom.rank]
 linarith [Sub.leak_nonneg (z.knot ⊥ s p .canon) f.ker,f.dim_ker_add_range]
end Span
end OAI.NumberTheory.RankCircuits.Square
end
end
