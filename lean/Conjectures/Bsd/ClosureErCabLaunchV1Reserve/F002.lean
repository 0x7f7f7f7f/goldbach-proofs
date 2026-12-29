import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.F001
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
-- Local arithmetic from ClosureApexGateW28Reserve.AGHinge and AGTiles
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate.Dial
section
variable (d:Dial)
lemma b14:(1:ℝ)≤d.N:=le_trans (by norm_num) d.N_large
private lemma b11:(1:ℝ)≤d.I.G:=by
 have hl:(1:ℝ)≤d.I.l:=by
  exact_mod_cast (le_trans (by decide:1≤ (10:ℕ)^6) (d.I.large.trans d.I.J_le))
 have hL:1≤d.I.L:=(one_le_pow₀ hl).trans d.I.l_le
 exact (one_le_pow₀ hL).trans d.I.L_le
lemma b13:1≤d.I.H:=le_trans (by norm_num) d.H_large
private lemma b28:d.s≤1:=d.s_small.trans (by norm_num)
lemma b35{j k:ℕ}(h:j≤k):d.s^k≤d.s^j:= pow_le_pow_of_le_one d.s_pos.le d.b28 h
lemma b36{k:ℕ}(h:1≤k):d.s^k≤d.s:=by
 simpa only [pow_one] using d.b35 h
lemma b21:d.eps≤d.s:=d.eps_s.trans (d.b36 (by decide))
lemma b12{k:ℕ}(h:k≤10000):(d.I.G:ℝ)^k≤d.N:= (pow_le_pow_right₀ d.b11 h).trans d.G_N
lemma b17{i j:ℕ}(h:i<j){c:ℝ}(hc:c≤1000000):c*(d.N:ℝ)^i≤ (d.N:ℝ)^j:=by
 apply (mul_le_mul_of_nonneg_right (hc.trans d.N_large) (by positivity:(0:ℝ)≤ (d.N:ℝ)^i)).trans
 rw[←pow_succ']
 exact pow_le_pow_right₀ d.b14 h
private lemma b16{k:ℕ}(h:k≤10000):(d.N:ℝ)^k≤d.n:= (pow_le_pow_right₀ d.b14 h).trans d.N_n
lemma b15{k:ℕ}(h:k≤10000):(d.N:ℝ)^k≤d.I.H:= (d.b16 h).trans d.n_H
lemma b18{k:ℕ}(h:k≤10000):(d.N:ℝ)^k*d.s≤1:=by
 have a:=(d.b15 h).trans ((le_self_pow₀ d.b13 (by decide:(10000:ℕ)≠0)).trans d.H_s)
 rw[←one_div] at a
 exact (le_div_iff₀ d.s_pos).mp a
private lemma b27{x:ℝ}(hx:0<x)(hx' :x≤1/1000000)
  {j k:ℕ}(h:j<k){c:ℝ}(hc:c≤1000000):
  c*x^k≤x^j:=by
 have h1:=hx'.trans (by norm_num:(1:ℝ)/1000000≤1)
 have c1:1000000*x≤1:=by linarith only [hx']
 have v:=pow_le_pow_of_le_one hx.le h1 h
 rw[pow_succ] at v
 exact (mul_le_mul hc v (pow_nonneg hx.le _) (by norm_num)).trans
  (by linarith only [mul_le_mul_of_nonneg_right c1 (pow_nonneg hx.le j)])
lemma b34{i j:ℕ}(h:i<j){c:ℝ}(hc:c≤1000000):c*d.s^j≤d.s^i:=b27 d.s_pos d.s_small h hc
lemma b19{i j:ℕ}(h:i<j){c:ℝ}(hc:c≤1000000):c*d.eps^j≤d.eps^i:=b27 d.eps_pos (d.b21.trans d.s_small) h hc
lemma b20{i:ℕ}(h:i≤1000000):d.eps≤d.s^i:=d.eps_s.trans (d.b35 h)
private lemma b23:1000000≤d.s⁻¹:=d.H_large.trans ((le_self_pow₀ d.b13 (by decide:(10000:ℕ)≠0)).trans d.H_s)
private lemma b24:1≤d.s⁻¹:=le_trans (by norm_num) d.b23
lemma b29:d.s⁻¹^2≤d.eps⁻¹:=by
 rw[inv_pow]
 exact inv_anti₀ d.eps_pos (d.b20 (by decide))
end
section
variable (e:Dial)
lemma b32{i j k:ℕ}(h:i+j≤k):e.s^k*e.s⁻¹^i≤e.s^j:=by
 rw[inv_pow,←div_eq_mul_inv,div_le_iff₀ (pow_pos e.s_pos _),mul_comm,←pow_add]
 exact e.b35 h
lemma b38{i j:ℕ}(h:i<j){c:ℝ}(hc:c≤1000000):c*e.s⁻¹^i≤e.s⁻¹^j:=by
 apply (mul_le_mul_of_nonneg_right (hc.trans e.b23) (pow_nonneg (inv_nonneg.mpr e.s_pos.le) i)).trans
 rw[←pow_succ']
 exact pow_le_pow_right₀ e.b24 h
private lemma b25:1000000≤e.eps⁻¹:=e.b23.trans (inv_anti₀ e.eps_pos e.b21)
lemma b26:1≤e.eps⁻¹:=le_trans (by norm_num) e.b25
lemma b31{k:ℕ}(h:1≤k):e.s^k<1:=(e.b36 h).trans_lt (e.s_small.trans_lt (by norm_num))
lemma b30{k:ℕ}(h:1≤k):e.s^k≤1/2:=(e.b36 h).trans (e.s_small.trans (by norm_num))
lemma b37{i:ℕ}(h:i<1000000){c:ℝ}(hc:c≤1000000):c*e.eps≤e.s^i:=
 (mul_le_mul_of_nonneg_right hc e.eps_pos.le).trans
  ((mul_le_mul_of_nonneg_left (e.b20 (i:=i+1) (by omega)) (by norm_num:(0:ℝ)≤1000000)).trans
   (e.b34 (by omega) le_rfl))
end
end OAI.NumberTheory.EllipticRank.Gate.Dial
namespace OAI.NumberTheory.EllipticRank.ANG.Mask.Flight
lemma b22{x y m:ℝ}(hx:0<x)(xy:x≤y)(hy:y≤1)
   {a:ℕ}(hm:m≤x⁻¹^a)(b k:ℕ)(h:a+k≤b):m*x^b≤y^k:=by
 calc
   _≤x⁻¹^a*x^b:=mul_le_mul_of_nonneg_right hm (pow_nonneg hx.le _)
   _≤x⁻¹^a*x^(a+k):=
     mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hx.le (xy.trans hy) h)
       (pow_nonneg (inv_nonneg.mpr hx.le) _)
   _=x^k:=by rw[pow_add,←mul_assoc,inv_pow,inv_mul_cancel₀ (pow_ne_zero _ hx.ne'),one_mul]
   _≤y^k:=pow_le_pow_left₀ hx.le xy _
lemma b33{a b c d e v:ℝ}(h:b*d≤e)
  (ha:0≤a)(hc:0≤c)(hev:e*(a*c)≤v):a*b*(c*d)≤v:=by
 rw[mul_mul_mul_comm,mul_comm (a*c)]
 exact (mul_le_mul_of_nonneg_right h (mul_nonneg ha hc)).trans hev
end OAI.NumberTheory.EllipticRank.ANG.Mask.Flight
end
namespace WdB119
open OAI.NumberTheory.RankCircuits.NSA
open ShelfModel
noncomputable section
universe u v w
variable {A:Type u}{B:Type v}{C:Type w}
def mapH(s:Hy A)(f:A→B):Hy B:=(germEquiv _).symm (GermKit.G.map f (germEquiv _ s))
lemma mHR{j:ShelfModel.Stage}{s:Hy A}{a:Sample→A}
  (h:Rep j s a)(f:A→B):Rep j (mapH s f) (fun i=>f (a i)):=by
 apply rep_hy.mpr
 rw[mapH,Equiv.apply_symm_apply,rep_hy.mp h]
 rfl
private lemma mk9(s:Hy A)(f:A→B)(g:B→C):mapH (mapH s f) g=mapH s (fun i=>g (f i)):=by
 obtain⟨j,a,h⟩:=exists_rep_hy s
 have hs:=h
 exact payload_inj ((mHR (mHR hs f) g).trans (mHR hs (fun i=>g (f i))).symm)
lemma px9(s:Hy A)(F:A→Type v){I:Obj.{v}}(x:I)
  (e:I=mapH s F): ∃z:Hy (Sigma F),mapH z Sigma.fst=s∧
   ∃(j:ShelfModel.Stage)(a:Sample→Sigma F),
    Rep j z a∧Rep j x (fun i=>(a i).2):=by
 obtain⟨j,a,h⟩:=exists_rep_hy s
 have h₀:=h
 have h₁:Rep j I (fun i=>F (a i)):=e.symm ▸ mHR h₀ F
 obtain⟨r,y,hy⟩:=h₁.exists_rep x
 let p:Sample→Sigma F:=fun i=>⟨a (r i),y i⟩
 exact⟨germ r.stage p,payload_inj ((mHR (rep_germ r.stage p) Sigma.fst).trans (h₀.reidx r).symm),
  r.stage,p,rep_germ _ _,hy⟩
def pairH(s:Hy A)(F:A→Type v){I:Obj.{v}}(x:I)
  (e:I=mapH s F):Hy (Sigma F):=
 (px9 s F x e).choose
lemma mp9(s:Hy A)(F:A→Type v){I:Obj.{v}}(x:I)
  (e:I=mapH s F)(g:A→C):
  mapH (pairH s F x e) (fun p=>g p.1)=mapH s g:=by
 rw[←mk9 _ Sigma.fst g]
 exact congrArg (fun q=>mapH q g) (px9 s F x e).choose_spec.1
def rh9(s:Hy A)(F:A→Type v)(f: ∀a,F a)
  {I:Obj.{v}}(e:I=mapH s F):I:=by
 have h: ∃x:I,∃(j:ShelfModel.Stage) (a:Sample→A),Rep j s a∧Rep j x (fun i=>f (a i)):=by
  obtain⟨j,a,h⟩:=GermKit.g_surj _ (germEquiv _ s)
  have h₀:Rep j s a:=rep_hy.mpr h.symm
  have h₁:Rep j I (fun i=>F (a i)):=e.symm ▸ mHR h₀ F
  obtain⟨x,hx⟩:=h₁.exists_represented (fun i=>f (a i))
  exact⟨x,j,a,h₀,hx⟩
 exact h.choose
def zh9(x:Hy A)(y:Hy B):Hy (A × B):=(germEquiv _).symm (GermKit.G.map₂ Prod.mk (germEquiv _ x) (germEquiv _ y))
lemma mf9(x:Hy A)(y:Hy B)(f:A→C):mapH (zh9 x y) (fun p=>f p.1)=mapH x f:=by
 obtain⟨j,a,b,h,k⟩:=GermKit.pair_surj (germEquiv _ x) (germEquiv _ y)
 unfold mapH zh9
 rw[Equiv.apply_symm_apply,←h,←k]
 rfl
def tyH(s:Hy A)(F:A→Type v):Obj.{v}:=mapH s F
lemma rHR{s:Hy A}(F:A→Type v)(f: ∀a,F a)
  {I:Obj.{v}}(e:I=mapH s F)
  {j:ShelfModel.Stage}{a:Sample→A}(h:Rep j s a):
  Rep j (rh9 s F f e) (fun i=>f (a i)):=by
 have d: ∃k,∃b:Sample→A,Rep k s b∧ Rep k (rh9 s F f e) (fun i=>f (b i)):=by
  have hex: ∃x:I,∃k,∃b:Sample→A,Rep k s b∧ Rep k x (fun i=>f (b i)):=by
   have hi:Rep j I (fun i=>F (a i)):=e.symm ▸ mHR h F
   obtain⟨x,hx⟩:=hi.exists_represented (fun i=>f (a i))
   exact⟨x,j,a,h,hx⟩
  exact hex.choose_spec
 obtain⟨k,b,hb,hf⟩:=d
 refine Eq.trans hf ?_
 change GermKit.G.map (fun z=>GermKit.D.mk (F z) (f z)) (GermKit.g k b)= GermKit.G.map (fun z=>GermKit.D.mk (F z) (f z)) (GermKit.g j a)
 rw[←rep_hy.mp hb,←rep_hy.mp h]
open Filter ShelfModel
private lemma some_inj{q r:GermKit.G A}
  (h:GermKit.G.map some q=GermKit.G.map some r):q=r:=by
 obtain⟨j,x,y,ex,ey⟩:=GermKit.pair_surj q r
 rw[←ex,←ey] at h ⊢
 have ht:GermKit.g j (fun i=>some (x i))=GermKit.g j (fun i=>some (y i)):=h
 exact GermKit.geq.mpr ((GermKit.geq.mp ht).mono fun _ e=>Option.some.inj e)
lemma pHR{s:Hy A}(F:A→Type v){I:Obj.{v}}{x:I}
  (e:I=mapH s F){j:Stage}{a:Sample→A}
  {b: ∀i,F (a i)}(hs:Rep j s a)(hx:Rep j x b):
  Rep j (pairH s F x e) (fun i=>(⟨a i,b i⟩:Sigma F)):=by
 obtain⟨he,k,c,hc,hx'⟩:=(px9 s F x e).choose_spec
 have hs' :Rep k s (fun i=>(c i).1):=he ▸ mHR hc Sigma.fst
 have hk:=Transfer.Prog.models_push A F I (mapH s some) x _ _
  (rep_hy.mp (mHR hs' some)) hx'
 have hj:=Transfer.Prog.models_push A F I (mapH s some) x _ _
  (rep_hy.mp (mHR hs some)) hx
 unfold Transfer.Prog.Models at hk hj
 refine rep_hy.mpr ((rep_hy.mp hc).trans ?_)
 exact some_inj (hk.symm.trans hj)
private lemma cutH_exists(s:Hy A)(P:A→Prop)
  (h:mapH s P=std True): ∃z:Hy (Subtype P),mapH z Subtype.val=s:=by
 obtain⟨j,a,ha⟩:=exists_rep_hy s
 have hs:=ha
 have ht:Rep j (std True) (fun i=>P (a i)):=h ▸ mHR hs P
 have he:=GermKit.geq.mp ((rep_hy.mp ht).symm.trans (rep_hy.mp (rep_std j True)))
 obtain⟨r,_,hr⟩:=reindex_of_eventually (p:=fun i=>P (a i)) (he.mono fun _ e=>of_eq_true e)
 let b:Sample→Subtype P:=fun i=>⟨a (r i),hr i⟩
 exact⟨germ r.stage b,payload_inj ((mHR (rep_germ r.stage b) Subtype.val).trans (hs.reidx r).symm)⟩
def cutH(s:Hy A)(P:A→Prop)(h:mapH s P=std True):Hy (Subtype P):=(cutH_exists s P h).choose
lemma mc9(s:Hy A)(P:A→Prop)(h:mapH s P=std True)(f:A→C):mapH (cutH s P h) (fun a=>f a.val)=mapH s f:=by
 rw[←mk9 _ Subtype.val f]
 exact congrArg (fun q=>mapH q f) (cutH_exists s P h).choose_spec
lemma pr9{J:Probe}{s:J→Hy A}{F:A→Type v}
  {f: ∀z,F z}{I:Obj.{v}}{e: ∀i,I=mapH (s i) F}
  (hs:Plot s):Plot (fun i=>rh9 (s i) F f (e i)):=by
 change IsInternal (fun i=>ibox (rh9 (s i) F f (e i)))
 have eq:(fun i=>ibox (rh9 (s i) F f (e i)))= fun i=>Lift.map (fun a=>GermKit.D.mk (F a) (f a)) (s i):=by
  funext i
  apply (germEquiv _).injective
  obtain⟨j,a,h⟩:=exists_rep_hy (s i)
  rw[germEquiv_ibox,rHR F f (e i) h,Lift.map,Equiv.apply_symm_apply,rep_hy.mp h]
  rfl
 rw[eq]
 exact (Lift.plot_map _ hs).internal
lemma pp9{J:Probe}{s:J→Hy A}{F:A→Type v}
   {I:Obj.{v}}{x:J→I}{e: ∀i,I=mapH (s i) F}
   (hs:Plot s)(hx:Plot x):Plot (fun i=>pairH (s i) F (x i) (e i)):=by
 classical
 by_cases nh:Nonempty J
 · obtain⟨j,a,h⟩:=exists_rep_hy (pairH (s nh.some) F (x nh.some) (e nh.some))
   obtain⟨i₀,_⟩:=(Filter.Eventually.of_forall (f:=base j) fun _=>trivial).exists
   let g:=fun a' (b:GermKit.D.{v})=>
     if h:b.type=F a' then (⟨a',h ▸ b.val⟩:Sigma F) else a i₀
   have eq:(fun i=>pairH (s i) F (x i) (e i))= fun i=>Lift.map₂ g (s i) (ibox (x i)):=by
     funext i
     obtain⟨k,b,hb⟩:=exists_rep_hy (s i)
     have hu:Rep k I (fun m=>F (b m)):=(e i).symm ▸ mHR hb F
     obtain⟨r,y,hy⟩:=hu.exists_rep (x i)
     have hp:=hb.reidx r
     have he:Rep r.stage (ibox (x i)) (fun m=>GermKit.D.mk _ (y m)):=rep_hy.mpr ((germEquiv_ibox _).trans hy)
     apply payload_inj
     refine (pHR F (e i) hp hy).trans ?_
     have hv:=Lift.rep_map₂ g hp he
     simpa only [g,dif_pos rfl] using hv.symm
   rw[eq]
   exact Lift.plot_map₂ _ hs (plot_ibox hx)
 · exact (internalSpace _).empty nh _
lemma pz9{J:Probe}{x:J→Hy A}{y:J→Hy B}
  (hx:Plot x)(hy:Plot y):Plot (fun i=>zh9 (x i) (y i)):=
 Lift.plot_map₂ Prod.mk hx hy
end
end WdB119
open WdB119
namespace OAI.NumberTheory.RankCircuits
open NSA NSA.Pin21
noncomputable section
namespace Pas
variable {S A:NSA.Obj.{0}}
lemma portBool:Nonempty (HP (HFin 2) (fixed Bool)):=by
 refine (ask start _).use ?_
 rintro _
 exact Port.exists_port (by simp)
end Pas
end
end OAI.NumberTheory.RankCircuits
end
section
namespace WdB120
open OAI.NumberTheory.RankCircuits.NSA
open ShelfModel renaming Stage→J9
noncomputable section
universe u v w
variable {A:Type u}{B:Type v}{C:Type w}
def mapH(s:Hy A)(f:A→B):Hy B:= (germEquiv _).symm (GermKit.G.map f (germEquiv _ s))
lemma mHR{j:J9}{s:Hy A}{a:ShelfModel.Sample→A}
  (h:Rep j s a)(f:A→B):Rep j (mapH s f) (fun i=>f (a i)):=by
 apply rep_hy.mpr
 rw[mapH,Equiv.apply_symm_apply,rep_hy.mp h]
 rfl
lemma q9(s:Hy A)(f:A→B)(g:B→C):mapH (mapH s f) g=mapH s (fun i=>g (f i)):=by
 obtain⟨j,a,h⟩:=exists_rep_hy s
 have hs:=h
 exact payload_inj ((mHR (mHR hs f) g).trans (mHR hs (fun i=>g (f i))).symm)
lemma q11(s:Hy A):mapH s id=s:=by
 obtain⟨j,a,h⟩:=exists_rep_hy s
 have hs:=h
 exact payload_inj ((mHR hs id).trans hs.symm)
lemma q10(s:Hy A)(b:B):mapH s (fun _=>b)=std b:=by
 obtain⟨j,a,h⟩:=GermKit.g_surj _ (germEquiv _ s)
 exact payload_inj ((mHR (rep_hy.mpr h.symm) (fun _=>b)).trans (rep_std j b).symm)
lemma w86(s:Hy A)(F:A→Type v){I:Obj.{v}}(x:I)
  (e:I=mapH s F): ∃z:Hy (Sigma F),mapH z Sigma.fst=s∧
   ∃(j:J9)(a:ShelfModel.Sample→Sigma F),
    Rep j z a∧Rep j x (fun i=>(a i).2):=by
 obtain⟨j,a,h⟩:=exists_rep_hy s
 have h₀:=h
 have h₁:Rep j I (fun i=>F (a i)):=e.symm ▸ mHR h₀ F
 obtain⟨r,y,hy⟩:=h₁.exists_rep x
 let p:ShelfModel.Sample→Sigma F:=fun i=>⟨a (r i),y i⟩
 exact⟨germ r.stage p,payload_inj ((mHR (rep_germ r.stage p) Sigma.fst).trans (h₀.reidx r).symm),
  r.stage,p,rep_germ _ _,hy⟩
def pairH(s:Hy A)(F:A→Type v){I:Obj.{v}}(x:I)
  (e:I=mapH s F):Hy (Sigma F):=
 (w86 s F x e).choose
lemma mHp(s:Hy A)(F:A→Type v){I:Obj.{v}}(x:I)
  (e:I=mapH s F)(g:A→C):
  mapH (pairH s F x e) (fun p=>g p.1)=mapH s g:=by
 rw[←q9 _ Sigma.fst g]
 exact congrArg (fun q=>mapH q g) (w86 s F x e).choose_spec.1
def readH(s:Hy A)(F:A→Type v)(f:∀a,F a)
  {I:Obj.{v}}(e:I=mapH s F):I:=by
 have h: ∃x:I,∃(j:J9) (a:ShelfModel.Sample→A),Rep j s a∧Rep j x (fun i=>f (a i)):=by
  obtain⟨j,a,h⟩:=GermKit.g_surj _ (germEquiv _ s)
  have h₀:Rep j s a:=rep_hy.mpr h.symm
  have h₁:Rep j I (fun i=>F (a i)):=e.symm ▸ mHR h₀ F
  obtain⟨x,hx⟩:=h₁.exists_represented (fun i=>f (a i))
  exact⟨x,j,a,h₀,hx⟩
 exact h.choose
def zipH(x:Hy A)(y:Hy B):Hy (A × B):= (germEquiv _).symm (GermKit.G.map₂ Prod.mk (germEquiv _ x) (germEquiv _ y))
lemma mFt(x:Hy A)(y:Hy B)(f:A→C):mapH (zipH x y) (fun p=>f p.1)=mapH x f:=by
 obtain⟨j,a,b,h,k⟩:=GermKit.pair_surj (germEquiv _ x) (germEquiv _ y)
 unfold mapH zipH
 rw[Equiv.apply_symm_apply,←h,←k]
 rfl
def valH(s:Hy A)(f:A→GermKit.D.{v}){I:Obj.{v}}
  (e:I=mapH s (fun i=>(f i).type)):I:=
 readH s (fun i=>(f i).type) (fun i=>(f i).val) e
def tyH(s:Hy A)(F:A→Type v):Obj.{v}:=mapH s F
lemma rHR{s:Hy A}(F:A→Type v)(f:∀a,F a)
  {I:Obj.{v}}(e:I=mapH s F)
  {j:J9}{a:ShelfModel.Sample→A}(h:Rep j s a):
  Rep j (readH s F f e) (fun i=>f (a i)):=by
 have d: ∃k,∃b:ShelfModel.Sample→A,Rep k s b∧ Rep k (readH s F f e) (fun i=>f (b i)):=by
  have hex: ∃x:I,∃k,∃b:ShelfModel.Sample→A,Rep k s b∧ Rep k x (fun i=>f (b i)):=by
   have hi:Rep j I (fun i=>F (a i)):=e.symm ▸ mHR h F
   obtain⟨x,hx⟩:=hi.exists_represented (fun i=>f (a i))
   exact⟨x,j,a,h,hx⟩
  exact hex.choose_spec
 obtain⟨k,b,hb,hf⟩:=d
 refine Eq.trans hf ?_
 change GermKit.G.map (fun z=>GermKit.D.mk (F z) (f z)) (GermKit.g k b)= GermKit.G.map (fun z=>GermKit.D.mk (F z) (f z)) (GermKit.g j a)
 rw[←rep_hy.mp hb,←rep_hy.mp h]
open Filter ShelfModel
private lemma w8{q r:GermKit.G A}
  (h:GermKit.G.map some q=GermKit.G.map some r):q=r:=by
 obtain⟨j,x,y,ex,ey⟩:=GermKit.pair_surj q r
 rw[←ex,←ey] at h ⊢
 have ht:GermKit.g j (fun i=>some (x i))=GermKit.g j (fun i=>some (y i)):=h
 exact GermKit.geq.mpr ((GermKit.geq.mp ht).mono fun _ e=>Option.some.inj e)
lemma pHR{s:Hy A}(F:A→Type v){I:Obj.{v}}{x:I}
  (e:I=mapH s F){j:Stage}{a:Sample→A}
  {b:∀i,F (a i)}(hs:Rep j s a)(hx:Rep j x b):
  Rep j (pairH s F x e) (fun i=>(⟨a i,b i⟩:Sigma F)):=by
 obtain⟨he,k,c,hc,hx'⟩:=(w86 s F x e).choose_spec
 have hs' :Rep k s (fun i=>(c i).1):=he ▸ mHR hc Sigma.fst
 have hk:=Transfer.Prog.models_push A F I (mapH s some) x _ _
  (rep_hy.mp (mHR hs' some)) hx'
 have hj:=Transfer.Prog.models_push A F I (mapH s some) x _ _
  (rep_hy.mp (mHR hs some)) hx
 unfold Transfer.Prog.Models at hk hj
 refine rep_hy.mpr ((rep_hy.mp hc).trans ?_)
 exact w8 (hk.symm.trans hj)
lemma w14{J:Probe}{s:J→Hy A}{F:A→Type v}
  {f:∀z,F z}{I:Obj.{v}}{e:∀i,I=mapH (s i) F}
  (hs:Plot s):Plot (fun i=>readH (s i) F f (e i)):=by
 change IsInternal (fun i=>ibox (readH (s i) F f (e i)))
 have eq:(fun i=>ibox (readH (s i) F f (e i)))= fun i=>Lift.map (fun a=>GermKit.D.mk (F a) (f a)) (s i):=by
  funext i
  apply(germEquiv _).injective
  obtain⟨j,a,h⟩:=exists_rep_hy (s i)
  rw[germEquiv_ibox,rHR F f (e i) h,Lift.map,Equiv.apply_symm_apply,rep_hy.mp h]
  rfl
 rw[eq]
 exact (Lift.plot_map _ hs).internal
lemma w27{J:Probe}{s:J→Hy A}{F:A→Type v}
   {I:Obj.{v}}{x:J→I}{e:∀i,I=mapH (s i) F}
   (hs:Plot s)(hx:Plot x):Plot (fun i=>pairH (s i) F (x i) (e i)):=by
 classical
 by_cases nh:Nonempty J
 · obtain⟨j,a,h⟩:=exists_rep_hy (pairH (s nh.some) F (x nh.some) (e nh.some))
   obtain⟨i₀,_⟩:=(Filter.Eventually.of_forall (f:=base j) fun _=>trivial).exists
   let g:=fun a' (b:GermKit.D.{v})=>
     if h:b.type=F a' then (⟨a',h ▸ b.val⟩:Sigma F) else a i₀
   have eq:(fun i=>pairH (s i) F (x i) (e i))= fun i=>Lift.map₂ g (s i) (ibox (x i)):=by
     funext i
     obtain⟨k,b,hb⟩:=exists_rep_hy (s i)
     have hu:Rep k I (fun m=>F (b m)):=(e i).symm ▸ mHR hb F
     obtain⟨r,y,hy⟩:=hu.exists_rep (x i)
     have hp:=hb.reidx r
     have he:Rep r.stage (ibox (x i)) (fun m=>GermKit.D.mk _ (y m)):= rep_hy.mpr ((germEquiv_ibox _).trans hy)
     apply payload_inj
     refine (pHR F (e i) hp hy).trans ?_
     have hv:=Lift.rep_map₂ g hp he
     simpa only [g,dif_pos rfl] using hv.symm
   rw[eq]
   exact Lift.plot_map₂ _ hs (plot_ibox hx)
 · exact (internalSpace _).empty nh _
lemma cutH_exists(s:Hy A)(P:A→Prop)
  (h:mapH s P=std True): ∃z:Hy (Subtype P),mapH z Subtype.val=s:=by
 obtain⟨j,a,ha⟩:=exists_rep_hy s
 have hs:=ha
 have ht:Rep j (std True) (fun i=>P (a i)):=h ▸ mHR hs P
 have he:=GermKit.geq.mp ((rep_hy.mp ht).symm.trans (rep_hy.mp (rep_std j True)))
 obtain⟨r,_,hr⟩:=reindex_of_eventually (p:=fun i=>P (a i)) (he.mono fun _ e=>of_eq_true e)
 let b:Sample→Subtype P:=fun i=>⟨a (r i),hr i⟩
 exact⟨germ r.stage b,payload_inj ((mHR (rep_germ r.stage b) Subtype.val).trans (hs.reidx r).symm)⟩
def cutH(s:Hy A)(P:A→Prop)(h:mapH s P=std True):Hy (Subtype P):=(cutH_exists s P h).choose
end
end WdB120
open WdB120
noncomputable section
namespace OAI.NumberTheory
open RankCircuits NSA HX Growth ScaleSeq Square
open ShelfModel renaming Stage→J9
open NSA renaming exists_rep_hy→er9,payload_inj→pi9
section
open NSA.ShelfModel NSA.Transfer.Prog
lemma pu9.{u,v} {j:J9}{Γ:Type u}{α:Γ→Type v}{I:NSA.Obj.{v}}{e:Env Γ}{x:I}
 {s:Sample→Γ}{y:∀i,α (s i)}(t:Models j e s)(h:Rep j x y):Models j (push Γ α I e x) (fun i=>⟨s i,y i⟩):=models_push _ _ _ _ _ _ _ t h
end
end OAI.NumberTheory
end
end
section
open OAI.NumberTheory.RankCircuits.NSA
abbrev StJ121:=ShelfModel.Stage
lemma pM121.{u,v}{j:StJ121}{Γ:Type u}{A:Γ→Type v}{I:Obj.{v}}
 {e:Transfer.Prog.Env Γ}{x:I}{s:ShelfModel.Sample→Γ}{y:∀ i,A (s i)}
 (t:Transfer.Prog.Models j e s)(h:Rep j x y):
 Transfer.Prog.Models j (Transfer.Prog.push Γ A I e x) (fun i=>⟨s i,y i⟩):=
 Transfer.Prog.models_push _ _ _ _ _ _ _ t h
namespace WdB121
open OAI.NumberTheory.RankCircuits.NSA
noncomputable section
universe u v w
variable {A:Type u}{B:Type v}{C:Type w}
def mapH (s:Hy A)(f:A→B):Hy B:=
 (germEquiv _).symm (GermKit.G.map f (germEquiv _ s))
lemma mHr {j:StJ121}{s:Hy A}{a:ShelfModel.Sample→A}
  (h:Rep j s a)(f:A→B):Rep j (mapH s f) (fun i=>f (a i)):=by
 apply rep_hy.mpr
 rw [mapH,Equiv.apply_symm_apply,rep_hy.mp h]
 rfl
lemma mHc (s:Hy A)(f:A→B)(g:B→C):
  mapH (mapH s f) g=mapH s (fun i=>g (f i)):=by
 obtain ⟨j,a,h⟩:=GermKit.g_surj _ (germEquiv _ s)
 have hs:Rep j s a:=rep_hy.mpr h.symm
 exact payload_inj ((mHr (mHr hs f) g).trans (mHr hs (fun i=>g (f i))).symm)
lemma mapH_id (s:Hy A):mapH s id=s:=by
 obtain ⟨j,a,h⟩:=GermKit.g_surj _ (germEquiv _ s)
 have hs:Rep j s a:=rep_hy.mpr h.symm
 exact payload_inj ((mHr hs id).trans hs.symm)
lemma pHx (s:Hy A)(F:A→Type v){I:Obj.{v}}(x:I)
  (e:I=mapH s F):∃z:Hy (Sigma F),mapH z Sigma.fst=s∧
   ∃(j:StJ121)(a:ShelfModel.Sample→Sigma F),
    Rep j z a∧Rep j x (fun i=>(a i).2):=by
 obtain ⟨j,a,h⟩:=GermKit.g_surj _ (germEquiv _ s)
 have h₀:Rep j s a:=rep_hy.mpr h.symm
 have h₁:Rep j I (fun i=>F (a i)):=e.symm ▸ mHr h₀ F
 obtain ⟨r,y,hy⟩:=h₁.exists_rep x
 let p:ShelfModel.Sample→Sigma F:=fun i=> ⟨a (r i),y i⟩
 exact ⟨germ r.stage p,payload_inj ((mHr (rep_germ r.stage p) Sigma.fst).trans (h₀.reidx r).symm),
  r.stage,p,rep_germ _ _,hy⟩
def pairH (s:Hy A)(F:A→Type v){I:Obj.{v}}(x:I)
  (e:I=mapH s F):Hy (Sigma F):=
 (pHx s F x e).choose
lemma mHp (s:Hy A)(F:A→Type v){I:Obj.{v}}(x:I)
  (e:I=mapH s F)(g:A→C):
  mapH (pairH s F x e) (fun p=>g p.1)=mapH s g:=by
 rw [← mHc _ Sigma.fst g]
 exact congrArg (fun q=>mapH q g) (pHx s F x e).choose_spec.1
def readH (s:Hy A)(F:A→Type v)(f:∀ a,F a)
  {I:Obj.{v}}(e:I=mapH s F):I:=by
 have h:∃x:I,∃(j:StJ121) (a:ShelfModel.Sample→A),
   Rep j s a∧Rep j x (fun i=>f (a i)):=by
  obtain ⟨j,a,h⟩:=GermKit.g_surj _ (germEquiv _ s)
  have h₀:Rep j s a:=rep_hy.mpr h.symm
  have h₁:Rep j I (fun i=>F (a i)):=e.symm ▸ mHr h₀ F
  obtain ⟨x,hx⟩:=h₁.exists_represented (fun i=>f (a i))
  exact ⟨x,j,a,h₀,hx⟩
 exact h.choose
def zipH (x:Hy A)(y:Hy B):Hy (A × B):=
 (germEquiv _).symm (GermKit.G.map₂ Prod.mk (germEquiv _ x) (germEquiv _ y))
private lemma mapH_fst (x:Hy A)(y:Hy B)(f:A→C):
  mapH (zipH x y) (fun p=>f p.1)=mapH x f:=by
 obtain ⟨j,a,b,h,k⟩:=GermKit.pair_surj (germEquiv _ x) (germEquiv _ y)
 unfold mapH zipH
 rw [Equiv.apply_symm_apply,← h,← k]
 rfl
lemma cutH_exists (s:Hy A)(P:A→Prop)
  (h:mapH s P=std True):∃z:Hy (Subtype P),mapH z Subtype.val=s:=by
 obtain ⟨j,a,ha⟩:=GermKit.g_surj _ (germEquiv _ s)
 have hs:Rep j s a:=rep_hy.mpr ha.symm
 have ht:Rep j (std True) (fun i=>P (a i)):=h ▸ mHr hs P
 have he:=GermKit.geq.mp ((rep_hy.mp ht).symm.trans (rep_hy.mp (rep_std j True)))
 obtain ⟨r,_,hr⟩:=reindex_of_eventually (p:=fun i=>P (a i)) (he.mono fun _ e=>of_eq_true e)
 let b:ShelfModel.Sample→Subtype P:=fun i=> ⟨a (r i),hr i⟩
 exact ⟨germ r.stage b,payload_inj ((mHr (rep_germ r.stage b) Subtype.val).trans (hs.reidx r).symm)⟩
def cutH (s:Hy A)(P:A→Prop)(h:mapH s P=std True):Hy (Subtype P):=
 (cutH_exists s P h).choose
lemma rHr {s:Hy A}(F:A→Type v)(f:∀ a,F a)
  {I:Obj.{v}}(e:I=mapH s F)
  {j:StJ121}{a:ShelfModel.Sample→A}(h:Rep j s a):
  Rep j (readH s F f e) (fun i=>f (a i)):=by
 have d:∃k,∃b:ShelfModel.Sample→A,Rep k s b∧
   Rep k (readH s F f e) (fun i=>f (b i)):=by
  have hex:∃x:I,∃k,∃b:ShelfModel.Sample→A,Rep k s b∧
    Rep k x (fun i=>f (b i)):=by
   have hi:Rep j I (fun i=>F (a i)):=e.symm ▸ mHr h F
   obtain ⟨x,hx⟩:=hi.exists_represented (fun i=>f (a i))
   exact ⟨x,j,a,h,hx⟩
  exact hex.choose_spec
 obtain ⟨k,b,hb,hf⟩:=d
 refine Eq.trans hf ?_
 change GermKit.G.map (fun z=>GermKit.D.mk (F z) (f z)) (GermKit.g k b)=
  GermKit.G.map (fun z=>GermKit.D.mk (F z) (f z)) (GermKit.g j a)
 rw [← rep_hy.mp hb, ← rep_hy.mp h]
open Filter ShelfModel
private lemma some_inj {q r:GermKit.G A}
  (h:GermKit.G.map some q=GermKit.G.map some r):q=r:=by
 obtain ⟨j,x,y,ex,ey⟩:=GermKit.pair_surj q r
 rw [← ex, ← ey] at h ⊢
 have ht:GermKit.g j (fun i=>some (x i))=GermKit.g j (fun i=>some (y i)):=h
 exact GermKit.geq.mpr ((GermKit.geq.mp ht).mono fun _ e=>Option.some.inj e)
lemma pHr {s:Hy A}(F:A→Type v){I:Obj.{v}}{x:I}
  (e:I=mapH s F){j:Stage}{a:Sample→A}
  {b:∀ i,F (a i)}(hs:Rep j s a)(hx:Rep j x b):
  Rep j (pairH s F x e) (fun i=>(⟨a i,b i⟩:Sigma F)):=by
 obtain ⟨he,k,c,hc,hx'⟩:=(pHx s F x e).choose_spec
 have hs' :Rep k s (fun i=>(c i).1):=he ▸ mHr hc Sigma.fst
 have hk:=Transfer.Prog.models_push A F I (mapH s some) x _ _
  (rep_hy.mp (mHr hs' some)) hx'
 have hj:=Transfer.Prog.models_push A F I (mapH s some) x _ _
  (rep_hy.mp (mHr hs some)) hx
 unfold Transfer.Prog.Models at hk hj
 refine rep_hy.mpr ((rep_hy.mp hc).trans ?_)
 exact some_inj (hk.symm.trans hj)
end
end WdB121
open WdB121
namespace WdB121
open OAI.NumberTheory.RankCircuits
open NSA HX
noncomputable section
lemma maskRow {G:Scale}{K:HX.Sig G}{I J:NSA.Obj.{0}} [G.Small J]
  {R S T:K.Wire}(ticket:NSA.Arr I J)(row:K.Arr S (Knobs.pi (fun _:J=>T)))
  (g:K.Arr R S)(i:I):
  ∃f:I→K.Arr R T,Legal f∧f i=0∧
   ∀ j,j≠i→f j=((Knobs.eval (fun _:J=>T) (ticket j)).comp row).comp g:=by
 classical
 let h (j:I):=((Knobs.eval (fun _:J=>T) (ticket j)).comp row).comp g
 have he:Legal (fun j=>Knobs.eval (fun _:J=>T) (ticket j)):=
  legal_fun fun W _ hj=>
   Plot.app (Plot.app (Plot.app (Plot.app (Knobs.Coherent.legal_eval (K:=K.toKnobs) W)
    (legal_auto J W)) (plot_proof fun _=>K.arity))
     (plot_fun fun V _ _ _=>legal_auto T V)) ((legal_ieval_const ticket).map hj)
 have comp {A B D:K.Wire} (v:I→K.Arr B D) (w:K.Arr A B) (hv:Legal v):
   Legal (fun j=>(v j).comp w):=
  legal_fun fun W _ hj=>
   Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Knobs.Coherent.legal_comp (K:=K.toKnobs) W)
    (legal_auto A W)) (legal_auto B W)) (legal_auto D W)) (hv.map hj)) (legal_auto w W)
 have lh:Legal h:=comp _ g (comp _ row he)
 refine ⟨fun j=>if j=i then 0 else h j, ?_,if_pos rfl,fun j ne=>if_neg ne⟩
 exact legal_fun fun W _ hj=>plot_ite
  (((legal_internal_eq.map (legal_auto I W)).app hj).app (legal_auto i W))
  (legal_auto (0:K.Arr R T) W) (lh.map hj)
end
end WdB121
namespace OAI.NumberTheory
open RankCircuits
noncomputable section
namespace EllipticRank.Casting
open Square Gate Gems FQ NSA HX Growth ScaleSeq
open scoped Performance
section
open NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog
lemma aR.{u,v}{A:Type u}{s:Hy A}(F:A→Type v)
  {I:NSA.Obj.{v}}{x:I}{j:StJ121}{a:Sample→A}{b:∀ i,F (a i)}
  (h:Rep j s a)(k:Rep j x b):
  Rep j (pairH s F x (payload_inj (k.type.trans (mHr h F).symm)))
   (fun i=>(⟨a i,b i⟩:Sigma F)):=
 pHr _ _ h k
lemma rBy.{u,v}{A:Type u}{s:Hy A}{j:StJ121}
  {a:Sample→A}(h:Rep j s a)(F:A→Type v)(f:∀ a,F a)
  {I:NSA.Obj.{v}}(k:Rep j I (fun i=>F (a i))):
  Rep j (readH s F f (payload_inj (k.trans (mHr h F).symm))) (fun i=>f (a i)):=
 rHr F f _ h
lemma dT.{u,v}{J:StJ121}{Γ:Type u}{A:Γ→Type v}{f:∀ t,A t}
  {e:NSA.Transfer.Prog.Env Γ}{I:NSA.Obj.{v}}{h:NSA.Transfer.Prog.Fits Γ A f e I}
  {s:Sample→Γ}{T:Sample→Type v}{y:∀ i,T i}
  (t:Models J e s)(eq:GermKit.pay J (fun i=>f (s i))=GermKit.pay J y):
  Rep J (NSA.Transfer.Prog.read Γ A f e I h) y:=
 (rep_read _ _ _ _ _ h _ t).trans eq
lemma tTL.{u,v}{J:StJ121}{Γ:Type u}{A:Γ→Type v}{e:NSA.Transfer.Prog.Env Γ}
  {s:Sample→Γ}{T:Sample→Type v}
  (t:Models J e s)(eq:(fun i=>A (s i))=T):Rep J (readType Γ A e) T:=by
 subst T
 exact rep_readType _ _ _ _ t
end
end EllipticRank.Casting
end
end OAI.NumberTheory
end
section
namespace WdB122
open OAI.NumberTheory.RankCircuits.NSA
noncomputable section
universe u v w
variable {A : Type u} {B : Type v} {C : Type w}
def mapH (s : Hy A) (f : A → B) : Hy B :=
  (germEquiv _).symm (GermKit.G.map f (germEquiv _ s))
theorem mapH_rep {j : ShelfModel.Stage} {s : Hy A} {a : ShelfModel.Sample → A}
    (h : Rep j s a) (f : A → B) : Rep j (mapH s f) (fun i => f (a i)) := by
  apply rep_hy.mpr
  rw [mapH,Equiv.apply_symm_apply,rep_hy.mp h]
  rfl
private theorem mapH_comp (s : Hy A) (f : A → B) (g : B → C) :
    mapH (mapH s f) g = mapH s (fun i => g (f i)) := by
  obtain ⟨j,a,h⟩ := GermKit.g_surj _ (germEquiv _ s)
  have hs : Rep j s a := rep_hy.mpr h.symm
  exact payload_inj ((mapH_rep (mapH_rep hs f) g).trans (mapH_rep hs (fun i => g (f i))).symm)
theorem mapH_id (s : Hy A) : mapH s id = s := by
  obtain ⟨j,a,h⟩ := GermKit.g_surj _ (germEquiv _ s)
  have hs : Rep j s a := rep_hy.mpr h.symm
  exact payload_inj ((mapH_rep hs id).trans hs.symm)
private theorem mapH_const (s : Hy A) (b : B) : mapH s (fun _ => b) = std b := by
  obtain ⟨j,a,h⟩ := GermKit.g_surj _ (germEquiv _ s)
  exact payload_inj ((mapH_rep (rep_hy.mpr h.symm) (fun _ => b)).trans (rep_std j b).symm)
theorem pairH_exists (s : Hy A) (F : A → Type v) {I : Obj.{v}} (x : I)
    (e : I = mapH s F) : ∃ z : Hy (Sigma F), mapH z Sigma.fst = s ∧
      ∃ (j : ShelfModel.Stage) (a : ShelfModel.Sample → Sigma F),
        Rep j z a ∧ Rep j x (fun i => (a i).2) := by
  obtain ⟨j,a,h⟩ := GermKit.g_surj _ (germEquiv _ s)
  have h₀ : Rep j s a := rep_hy.mpr h.symm
  have h₁ : Rep j I (fun i => F (a i)) := e.symm ▸ mapH_rep h₀ F
  obtain ⟨r,y,hy⟩ := h₁.exists_rep x
  let p : ShelfModel.Sample → Sigma F := fun i => ⟨a (r i),y i⟩
  exact ⟨germ r.stage p,payload_inj ((mapH_rep (rep_germ r.stage p) Sigma.fst).trans (h₀.reidx r).symm),
    r.stage,p,rep_germ _ _,hy⟩
def pairH (s : Hy A) (F : A → Type v) {I : Obj.{v}} (x : I)
    (e : I = mapH s F) : Hy (Sigma F) :=
  (pairH_exists s F x e).choose
theorem mapH_pair (s : Hy A) (F : A → Type v) {I : Obj.{v}} (x : I)
    (e : I = mapH s F) (g : A → C) :
    mapH (pairH s F x e) (fun p => g p.1) = mapH s g := by
  rw [← mapH_comp _ Sigma.fst g]
  exact congrArg (fun q => mapH q g) (pairH_exists s F x e).choose_spec.1
def readH (s : Hy A) (F : A → Type v) (f : ∀ a, F a)
    {I : Obj.{v}} (e : I = mapH s F) : I := by
  have h : ∃ x : I, ∃ (j : ShelfModel.Stage) (a : ShelfModel.Sample → A),
      Rep j s a ∧ Rep j x (fun i => f (a i)) := by
    obtain ⟨j,a,h⟩ := GermKit.g_surj _ (germEquiv _ s)
    have h₀ : Rep j s a := rep_hy.mpr h.symm
    have h₁ : Rep j I (fun i => F (a i)) := e.symm ▸ mapH_rep h₀ F
    obtain ⟨x,hx⟩ := h₁.exists_represented (fun i => f (a i))
    exact ⟨x,j,a,h₀,hx⟩
  exact h.choose
theorem readH_rep {s : Hy A} (F : A → Type v) (f : ∀ a, F a)
    {I : Obj.{v}} (e : I = mapH s F)
    {j : ShelfModel.Stage} {a : ShelfModel.Sample → A} (h : Rep j s a) :
    Rep j (readH s F f e) (fun i => f (a i)) := by
  have d : ∃ k, ∃ b : ShelfModel.Sample → A, Rep k s b ∧
      Rep k (readH s F f e) (fun i => f (b i)) := by
    have hex : ∃ x : I, ∃ k, ∃ b : ShelfModel.Sample → A, Rep k s b ∧
        Rep k x (fun i => f (b i)) := by
      have hi : Rep j I (fun i => F (a i)) := e.symm ▸ mapH_rep h F
      obtain ⟨x,hx⟩ := hi.exists_represented (fun i => f (a i))
      exact ⟨x,j,a,h,hx⟩
    exact hex.choose_spec
  obtain ⟨k,b,hb,hf⟩ := d
  refine Eq.trans hf ?_
  change GermKit.G.map (fun z => GermKit.D.mk (F z) (f z)) (GermKit.g k b) =
    GermKit.G.map (fun z => GermKit.D.mk (F z) (f z)) (GermKit.g j a)
  rw [← rep_hy.mp hb, ← rep_hy.mp h]
def zipH (x : Hy A) (y : Hy B) : Hy (A × B) :=
  (germEquiv _).symm (GermKit.G.map₂ Prod.mk (germEquiv _ x) (germEquiv _ y))
theorem mapH_fst (x : Hy A) (y : Hy B) (f : A → C) :
    mapH (zipH x y) (fun p => f p.1) = mapH x f := by
  obtain ⟨j,a,b,h,k⟩ := GermKit.pair_surj (germEquiv _ x) (germEquiv _ y)
  unfold mapH zipH
  rw [Equiv.apply_symm_apply,← h,← k]
  rfl
private def valH (s : Hy A) (f : A → GermKit.D.{v}) {I : Obj.{v}}
    (e : I = mapH s (fun i => (f i).type)) : I :=
  readH s (fun i => (f i).type) (fun i => (f i).val) e
private def tyH (s : Hy A) (F : A → Type v) : Obj.{v} := mapH s F
open Filter ShelfModel

private theorem some_inj {q r : GermKit.G A}
    (h : GermKit.G.map some q = GermKit.G.map some r) : q = r := by
  obtain ⟨j,x,y,ex,ey⟩ := GermKit.pair_surj q r
  rw [← ex, ← ey] at h ⊢
  have ht : GermKit.g j (fun i => some (x i)) = GermKit.g j (fun i => some (y i)) := h
  exact GermKit.geq.mpr ((GermKit.geq.mp ht).mono fun _ e => Option.some.inj e)

theorem pairH_rep {s : Hy A} (F : A → Type v) {I : Obj.{v}} {x : I}
    (e : I = mapH s F) {j : Stage} {a : Sample → A}
    {b : ∀ i, F (a i)} (hs : Rep j s a) (hx : Rep j x b) :
    Rep j (pairH s F x e) (fun i => (⟨a i,b i⟩ : Sigma F)) := by
  obtain ⟨he,k,c,hc,hx'⟩ := (pairH_exists s F x e).choose_spec
  have hs' : Rep k s (fun i => (c i).1) := he ▸ mapH_rep hc Sigma.fst
  have hk := Transfer.Prog.models_push A F I (mapH s some) x _ _
    (rep_hy.mp (mapH_rep hs' some)) hx'
  have hj := Transfer.Prog.models_push A F I (mapH s some) x _ _
    (rep_hy.mp (mapH_rep hs some)) hx
  unfold Transfer.Prog.Models at hk hj
  refine rep_hy.mpr ((rep_hy.mp hc).trans ?_)
  exact some_inj (hk.symm.trans hj)
end
end WdB122
open WdB122

namespace WdB122
open OAI.NumberTheory.RankCircuits
open NSA NSA.HMeasure NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog Square
noncomputable section

theorem muLegal {I : NSA.Obj.{0}} {u : I → Slot} (lu : Legal u) :
    Legal (fun i => (u i).mu) :=
  legal_fun fun _ _ h => Lift.plot_map₂ (fun x y : ℝ => x * y)
    (Lift.plot_map Stamp.t (lu.map h))
    (Lift.plot_map Band.ell (Lift.plot_map Stamp.toBand (lu.map h)))

theorem muNonneg {I : NSA.Obj.{0}} [HFinite I] [Testable I] {u : I → Slot}
    (lu : Legal u) : 0 ≤ hsum (fun i => (u i).mu) := by
  have h := heval_mono (count (HFinset.univ I)) (legalK (0 : fixed ℝ))
    (muLegal lu) (fun i => (u i).mu_pos.le)
  rw [heval_zero] at h
  exact h

private theorem boolCases (i : fixed Bool) : i = std true ∨ i = std false := by
  obtain ⟨j,a,h⟩ := exists_rep_hy i
  apply (tr_or _ _ _ _ (h.eq_iff (rep_std j true)) (h.eq_iff (rep_std j false))).mpr
  exact Filter.Eventually.of_forall fun k => by cases a k <;> simp

private theorem boolSum (f : fixed Bool → fixed ℝ) :
    hsum f = f (std true) + f (std false) := by
  classical
  obtain ⟨j,a,b,ha,hb⟩ := pair_rep_hy (f (std true)) (f (std false))
  have hi := rep_std j Bool
  have hu := HFinset.rep_allS hi (inferInstance : HFinite (fixed Bool)).out
    (fun _ => inferInstanceAs (Finite Bool))
  have hc := rep_count hi hu
  have e : ∀ i, f i = if std true = i then f (std true) else f (std false) := by
    intro i
    rcases boolCases i with rfl | rfl <;> simp only [std_inj] <;> simp
  have h := rep_heval hi hc f (fun k l => @ite ℝ (true = l) (Classical.propDecidable _) (a k) (b k)) (by
    intro i r x hx
    rw [e i,ite_internal]
    exact rep_icond (rep_std _ ℝ) (rep_truthData _ _ ((rep_std _ true).eq_iff hx))
      (ha.reidx r) (hb.reidx r))
  apply (h.eq_iff (pa ha hb)).mpr
  apply Filter.Eventually.of_forall
  intro i
  have he : ∀ t : Fintype Bool, @Finset.univ _ t = {true,false} := by
    intro t
    ext k
    cases k <;> simp
  rw [FMeasure.eval_count,he]
  simp

set_option synthInstance.maxSize 2048 in
theorem slotPair {s t : Slot} (apart : s.Apart t) :
    ∃ u : fixed Bool → Slot, Legal u ∧ (∀ i, u i = s ∨ u i = t) ∧
      (∀ i j, i ≠ j → (u i).Apart (u j)) ∧ hsum (fun i => (u i).mu) = s.mu + t.mu := by
  classical
  let u (i : fixed Bool) := if std true = i then s else t
  have a : u (std true) = s := if_pos rfl
  have b : u (std false) = t := if_neg (by simp only [std_inj]; decide)
  refine ⟨u, ?_, ?_, ?_, ?_⟩
  · exact legal_fun fun W _ hj => plot_ite
      (((legal_internal_eq.map (legal_auto (fixed Bool) W)).app
        (legal_auto (std true) W)).app hj) (legal_auto s W) (legal_auto t W)
  · intro i
    rcases boolCases i with rfl|rfl
    · exact Or.inl a
    · exact Or.inr b
  · intro i j ne
    rcases boolCases i with rfl|rfl <;> rcases boolCases j with rfl|rfl
    · exact (ne rfl).elim
    · rw [a,b]
      exact apart
    · rw [b,a]
      exact Or.symm apart
    · exact (ne rfl).elim
  · rw [boolSum,a,b]

end
end WdB122
end
section
namespace WdB123
open OAI.NumberTheory.RankCircuits
open NSA HX HX.Obj Square
noncomputable section

variable {plain : Bool} (z : Plates plain) {I : NSA.Obj.{0}} [z.G.Small I]
variable (s : Slot) (x y : fixed Real) (f : I → z.branch) (hf : Legal f)
include hf

set_option synthInstance.maxSize 2048 in
theorem maskLane (i : I) (a : (z.V x).El ⊤) (b : (z.V y).El ⊤) :
    (z.maskCols s x y f ⊥).contains ((Hom.single (fun _ : I => z.V x) i a).pair b) ↔
    z.br s (f i) (z.ev s x a) = z.ev s y b := by
  have hA : Legal (fun _ : I => z.V x) := legal_fun fun J _ _ => legal_auto (z.V x) J
  have hb : Legal (z.br s) := z.legal_br.app (legal_auto s)
  have hk : Legal (fun i : I => (z.br s (f i)).comp (z.ev s x)) :=
    legal_fun fun J _ ht => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app
      (Hom.legal_comp J) (legal_auto (z.V x) J)) (legal_auto (z.X s) J)) (legal_auto (z.X s) J))
        (hb.map (hf.map ht))) (legal_auto (z.ev s x) J)
  rw [Plates.maskCols, Hom.mem_preimage, Sub.mem_bot, Plates.emitCols,
    Hom.copair_apply,El.fst_pair,El.snd_pair,
    Hom.neg_apply,Hom.copi_single hA hk,Hom.comp_apply,neg_add_eq_zero]

set_option synthInstance.maxSize 2048 in
theorem maskVert (i : I) :
    (z.maskCols s x y f ⊥).vert = (z.ev s y).ker := by
  apply Sub.ext
  intro b
  have e := maskLane z s x y f hf i 0 b
  rw [Hom.apply_zero, Hom.apply_zero, Hom.apply_zero] at e
  rw [Sub.mem_vert,e,Hom.mem_ker,eq_comm]

end
end WdB123
end
end
