import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D078
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth
namespace Compass
open Square Igneous Freeze VF ScaleSeq Por Assembly Window SQ Eng
variable [PlaceAPI]
variable {z:Archive} {F:Cab z} {ξ ε:(fixed Real)} (R:Compass F ξ ε)
set_option synthInstance.maxSize 2048 in
theorem rich [Passage] (u:Por.Span F ξ ε):Rich R:=by
 intro I E L j χ leg hc hr
 have q i:Bandpass L.d (L.slot i):=fun h=>(leg.rank h).2 i
 constructor
 · intro _
   exact ⟨_,R.takes L leg j χ (fun e=>
    R.ticketed _ u _ _ j (q (L.step e).low) (q (L.step e).high) hc hr)⟩
 · intro i
   let T (i):Phrase:=⟨L.d,L.slot i,j,q i⟩
   exact R.demonstrated u (T (i,true)) (T (i,false)) L.ret leg.prime (leg.pairs i) rfl hc
end Compass
end OAI.NumberTheory.RankCircuits.Collision
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
open Encoder
theorem gates [PrismAPI] (layers:Local) (digits:DigitSupply)
  (layouts:Layouts):GateStep:=by
 have games:ConsoleSupply:=by
  intro F _ _ S T P _ K _ _ _
  exact Console.supply K T P
 obtain ⟨C,hC,h⟩:=transmission layers digits layouts games
 exact ⟨C,hC,fun F _ _ _=>h F⟩
end OAI.NumberTheory.RankCircuits.Sharp
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open DeskTheory
open scoped NumberField
variable {F:Type} [Field F] [NumberField F] {S:Scene} {P:Setup F S}
open Real Module
open Flow (Test)
namespace Sharp.Protocols
variable {α β γ A B:Type}
variable {K:Type} [Field K] [NumberField K] {N:Type}
def Safe (P:Setup F S) (ι:K →+* F) (m:ℕ) (ε w:ℝ):=
 ∀w'≥w,∀t:Wing,t.m= m→ ∀h∈ t.lot P ι w',-ε≤h.d
open Filter Analytic
theorem safe (P:Setup F S) [IsGalois ℚ K] [Destruction P]
  (ι:K →+* F) (m:ℕ) (ε:ℝ) (p:0< ε):
  ∀ᶠ w in atTop,Safe P ι m ε w:=by
 obtain ⟨w,h⟩:=eventually_atTop.mp (Wing.floor P ι m p)
 filter_upwards [eventually_ge_atTop w] with z b v c t e l s
 obtain ⟨x,f,rfl⟩:=s
 exact h _ (b.trans c) t e x f
namespace Plan
variable [Spectrum.WAPI] [IsGalois ℚ K] [Laws P] {ι:K →+* F}
variable {p:Plan K} {u A extra w:ℝ} (t:p.Tune u A)
variable (floor:Safe P ι p.t.m p.eps w)
include t floor
theorem hard (r:p.Ready P ι extra) (hmode:p.soft= false)
  (v:p.v∈ Set.Icc (w+p.g) (w+p.g+1))
  (h) (hh:h∈ p.t.lot P ι w):
  ∃w',w≤w'∧ ∃h'∈ p.t.lot P ι w',h'.d≤exp (-u)∧
   h'.x≤h.x+(A*u^4)*(max 0 h.d+exp (-u)+(p.t.L:ℝ)⁻¹)+extra:=by
 let w':=p.outer+p.t.L*p.eps
 have o:p.outer= p.v+p.t.L*p.eps:=by rw [outer,ite_eq_right (by simp [hmode])]
 have fit:exp w+exp p.outer≤exp w':=by
  rw [add_comm]
  exact p.shift (by linarith only [v.1,o,mul_nonneg (Nat.cast_nonneg p.t.L:(0:ℝ)≤ p.t.L) p.eps_pos.1.le])
 have le:w≤w':=by
  unfold w'
  linarith only [v.1,o,p.abs,p.large,mul_nonneg (Nat.cast_nonneg p.t.L:(0:ℝ)≤ p.t.L) p.eps_pos.1.le]
 have d:(w'-p.v)/p.t.L=2*p.eps:=by
  have:w'-p.v= p.t.L*(2*p.eps):=by nlinarith [o]
  rw [this,mul_div_cancel_left₀ _ (Nat.cast_pos.mpr (p.t.scale.pos.trans_le p.t.scale.lower)).ne']
 obtain ⟨Δ,nn,k,m,x,e,b,_⟩:=advance r fit h hh
 have i:(p.v-w)/p.t.L≤3*u/p.t.L:=
  div_le_div_of_nonneg_right (by nlinarith [v.2,t.bounds]) (by positivity)
 have cap:Δ≤h.d+3*p.eps+3*u/p.t.L:=by
  rw [show w'-w=(w'-p.v)+(p.v-w) by ring,add_div,d] at e
  linarith only [e,i,floor _ le _ rfl k m]
 exact ⟨w',le,k,m,by linarith only [b,d,t.tiny,p.eps_pos.1],
  by nlinarith [x,t.hard_fee hmode nn cap]⟩
theorem soft_step (r:p.Ready P ι 0) (hmode:p.soft= true)
   (v:p.v∈ Set.Icc (w-p.t.L*(8*p.C*u)) (w-p.t.L*(8*p.C*u)+1))
   {W price:ℝ} (q:p.t.q≤2*price)
   (width:W≤ p.v-p.g)
   (big:4*HR.rad K/exp (p.v-p.g)≤ p.eps)
   (h) (hh:h∈ p.t.lot P ι w):
   ∃w',W≤w'∧ ∃h'∈ p.t.lot P ι w',
   ∃w'',W≤w''∧ ∃h''∈ p.t.lot P ι w'',
   ∃Δ:ℝ,0≤ Δ∧
     Δ≤h.d+exp (-u)∧
     h'.d≤h.d- Δ+exp (-u)∧
     h'.d≤A*u∧
     h'.x≤h.x+exp (-u)*(1+ Δ)∧
     h''.d≤ Δ+exp (-u)∧
     h''.x≤h.x+A*price*u:=by
 let w':=w+p.t.L*p.eps
 have up:=zero_le_one.trans t.bounds.1
 have c:u≤ p.C*u:=le_mul_of_one_le_left up p.abs
 have L:1≤(p.t.L:ℝ):=by exact_mod_cast (show 1≤ p.t.L from p.t.scale.pos.trans_le p.t.scale.lower)
 have lp:=zero_lt_one.trans_le L
 have t0:=up.trans c
 have E:=p.eps_pos.1
 have a0:=mul_le_mul_of_nonneg_right t.constant up
 have le:w≤w':=le_add_of_nonneg_right (mul_nonneg lp.le E.le)
 have o:p.outer= p.v+p.t.L*(2*p.C*u):=by
   rw [outer,ite_eq_left hmode,t.double];ring
 have gap:p.outer≤w-p.g:=by
   linarith only [o,v.2,t.double,t.bounds.1,c,le_mul_of_one_le_left t0 L]
 have lo:W≤w:=by linarith only [gap,width,o,t.double,up,mul_nonneg lp.le t0]
 have fit:exp w+exp p.outer≤exp w':=p.shift gap
 obtain ⟨Δ,n,k,m,x,e,b,hclip⟩:=advance r fit h hh
 have d:(w'-w)/p.t.L= p.eps:=by
   unfold w';rw [add_sub_cancel_left,mul_div_cancel_left₀ _ lp.ne']
 have i:(w-p.v)/p.t.L≤8*p.C*u:=
   (div_le_iff₀' lp).mpr (by linarith only [v.1])
 have j:p.g/p.t.L≤2*u:=by rw [t.double];exact div_le_self (by positivity) L
 rw [d] at e
 have cap:Δ≤h.d+2*p.eps:=by nlinarith [e,floor _ le _ rfl k m]
 obtain ⟨z,a,f,cost⟩:=hclip big
 refine ⟨_,lo.trans le,k,m,_,width,z,a,Δ,n,by linarith only [cap,t.tiny,E],
   by linarith only [e,t.tiny,E],?_,by linarith only [x,t.soft_fee hmode n],
   by linarith only [f,t.tiny,E],cost.trans (add_le_add le_rfl ?_)⟩
 · rw [show w'-p.v=(w'-w)+(w-p.v) by ring,add_div,d] at b
   linarith only [t.bounds.1,c,b,i,a0,p.eps_pos.2]
 · have rent:(w-(p.v-p.g))/p.t.L+z.d-h.d≤30*p.C*u:=by
     rw [show w-(p.v-p.g)=(w-p.v)+p.g by ring,add_div]
     linarith only [t.bounds.1,c,i,j,f,cap,p.eps_pos.2]
   have hq:=(Protocols.rate p.t).1.le
   apply (mul_le_mul_of_nonneg_left rent hq).trans
   have hp:0≤ price:=by linarith only [q,hq]
   linarith only [mul_le_mul_of_nonneg_right q t0,mul_le_mul_of_nonneg_right a0 hp,
     mul_nonneg hp t0]
end Plan
end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
end
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square
open Gate
structure Program extends Scenery where
 U:Type
 [finiteItem:Finite U]
 item:U→toScenery.theater.Item
 bits:ℕ
instance cabLaunchInst0368x1:(fun {t:Sort _} (_:t)=>t) (@Program.finiteItem):=@Program.finiteItem
namespace Program
variable (s:Program)
abbrev roll:=Inv.Roll.dyadic s.bits
def script:Script where
 toTheater:=s.theater
 U:=s.U
 item:=s.item
 roll:=s.roll
 J:=s.stage.Line s.U s.roll
 demand:=Gate.Stage.Line.demand
 side _:={
  Aux:=Empty
  alphabet a:=a.elim
  finite a:=a.elim
  inh a:=a.elim
  packet a:=a.elim
  rate_le a:=a.elim
  cost_le a:=a.elim
 }
theorem broad:s.script.Broad:=fun l=>⟨l,rfl⟩
end Program
theorem countable_key (t:Script):Countable t.Key:=by
 let p:Option t.U⊕t.stock.Table⊕t.J⊕t.Stub→t.Key
  | .inl u=>.mark (.mask u)
  | .inr (.inl g)=>.mark (.gate g)
  | .inr (.inr (.inl j))=>.win j
  | .inr (.inr (.inr a))=>.nil a
 have:Function.Surjective p:=by
  rintro ((u | g) | j | a)
  · exact ⟨.inl u,rfl⟩
  · exact ⟨.inr (.inl g),rfl⟩
  · exact ⟨.inr (.inr (.inl j)),rfl⟩
  · exact ⟨.inr (.inr (.inr a)),rfl⟩
 have:Finite t.Stub:=inferInstanceAs (Finite t.toStage.SmallCode)
 exact Function.Surjective.countable ‹Function.Surjective p›
structure Production extends Program where
 cast:Show toProgram.script
 book:FQ.Book toProgram.theater.clock
 reader:FQ.Reader (cast.x.palette cast.meets) (cast.x.extra cast.meets) book
namespace Production
variable (s:Production)
abbrev shard:=s.cast.r
def frame:FQ.Frame where
 toPalette:=s.cast.x.palette s.cast.meets
 extra:=s.cast.x.extra s.cast.meets
 key_small:=countable_key _
 book:=s.book
 reader:=s.reader
 depth:=2*s.bar
 depth_nn:=mul_nonneg (by norm_num) s.depth_fit.1
 depth_le:=s.depth_fit.2
 Label:=Nat.Primes
 labels:=s.primes
 group:=s.group
 grouped _:=s.group_mass
 disjoint _ _:=s.group_disjoint
abbrev eligible:s.frame.C.Key→Prop:=s.script.Eligible
theorem rich:s.frame.Rich s.frame.extra s.eligible:=
 s.cast.x.rich s.broad s.cast.meets
end Production
end OAI.NumberTheory.EllipticRank.Casting
end
end
section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Apex
open MvPolynomial
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor ScoreSector Chip Bose Bose.Device
variable {S σ K I:Type} [Fintype σ] [Field K]
variable {W:Finset S→ℝ} {v:AbsoluteValue K ℝ}
namespace Gas
variable (g:Gas S σ) (P:Price W v)
variable [Fintype I] {D:σ→ℕ}
abbrev Letter:=g.Index (σ→₀ ℕ)
abbrev Page (I:Type) [Fintype I] (D:σ→ℕ):=(g.batch I).Index (Reg I D)
def piece (m:Reg I D) (i:I):σ→₀ ℕ:=
 Finsupp.equivFunOnFinite.symm (m.copy i)
def word (x:g.Page I D) (i:I):g.Letter:=
 (Finsupp.equivFunOnFinite.symm (fun s=>x.1 (i,s)),fun s=>x.2.1 (i,s),
  piece x.2.2 i)
lemma page (y:I→ g.Letter) (h: ∀s,(∑i,(y i).2.2 s)=D s):
   ∃x:g.Page I D,g.word x=y:=
 ⟨(Finsupp.equivFunOnFinite.symm (fun j=>(y j.1).1 j.2),
   fun j=>(y j.1).2.1 j.2,
   fun s=>⟨fun i=>(y i).2.2 s,h s⟩),by ext<;>rfl⟩
variable (K) (p:Reg I D→ℝ) (b:(σ→₀ ℕ)→ℝ)
lemma word_rel (s:S) (x y:g.Page I D):
   (g.reg K p).loc.rel s x y↔
    ∀i,(g.steam K id b).loc.rel s (g.word x i) (g.word y i):=by
 constructor
 · intro h i
   exact ⟨fun e=>Finsupp.ext (fun t=>DFunLike.congr_fun (h.1 e) (i,t)),
    fun t=>h.2.1 (i,t),fun e=>congrArg (fun m=>piece m i) (h.2.2 e)⟩
 · intro h
   refine ⟨fun e=>Finsupp.ext (fun ⟨i,t⟩=>DFunLike.congr_fun ((h i).1 e) t),
    fun ⟨i,t⟩=>(h i).2.1 t,fun e=>?_⟩
   funext t;apply Parts.ext;funext i
   exact DFunLike.congr_fun ((h i).2.2 e) t
lemma word_val (x:g.Page I D):
   (g.reg K p).val x= ∏i,(g.steam K id b).val (g.word x i):=by
 unfold reg
 rw [steam_val]
 conv=>rhs;arg 2;ext;rw [steam_val,id_eq]
 split
 · rename_i h
   exact (Finset.prod_eq_one fun i _=>ite_eq_left
    (Finsupp.ext fun s=>DFunLike.congr_fun h (i,s))).symm
 · rename_i h
   obtain ⟨i,ne⟩: ∃i,g.flow (g.word x i).2.1+(g.word x i).2.2≠(g.word x i).1:=by
    by_contra! e
    exact h (Finsupp.ext fun ⟨i,s⟩=>DFunLike.congr_fun (e i) s)
   exact (Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right ne)).symm
def total (m:Reg I D):=∑ i,b (piece m i)
lemma word_score (x:g.Page I D) (c:ℝ) (h:p x.2.2= total b x.2.2+c):
  (g.reg K p).w x=(∑i,(g.steam K id b).w (g.word x i))+c:=by
 simp [out,facet,batch,linear,h,total,word,
  Finset.sum_add_distrib,Fintype.sum_prod_type,add_assoc]
 rfl
variable {K}
lemma reg_upper {x:ℝ} (paid:(g.steam K id b).price P≤x):
   (g.reg K (total (I:=I) (D:=D) b)).price P≤(Fintype.card I*x:ℝ):=by
 have power:=P.sector_tpi (fun _:I=>(g.steam K id b).isScore)
   (fun _=>(g.steam K id b).val)
 unfold Device.price
 refine le_trans (le_trans ?_ power.le) ?_
 · refine P.sector_le_of_pull (f:=g.word)
    (fun _ _ _ h=>(g.word_rel K _ b _ _ _).mp h)
    (fun y=>g.word_val K _ b y) ?_
   intro y
   exact (g.word_score K _ b y 0 (by simp)).trans (add_zero _)
 · simp only [Finset.sum_const,Finset.card_univ]
   rw [←nsmul_eq_mul,EReal.coe_nsmul]
   exact nsmul_le_nsmul_right paid _
lemma total_linear (c:σ→ℝ) (m:Reg I D):
  total (linear c) m= ∑s,c s*D s:=by
 simp only [total,linear,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
 rw [Finset.sum_comm]
 refine Finset.sum_congr rfl fun s _=>?_
 rw [←Finset.mul_sum,←Nat.cast_sum]
 exact congrArg (fun n:ℕ=>c s*n) (m s).total
lemma reg_lower (t:Trial (g.steam K id b).loc) (ht:t.Hist)
   (j:t.A) (nz:t.read (g.steam K id b).val j≠0)
   (vec:σ→ℕ) (hv: ∀s,∑i,(t.word j i).2.2 s=vec s)
   (c:ℝ) (p:Reg t.I vec→ℝ) (h: ∀m,p m= total b m+c):
   (t.payoff P (g.steam K id b).w (g.steam K id b).val j*t.len+c:ℝ)
    ≤(g.reg K p).price P:=by
 have sheets (a:t.A): ∃x:g.Page t.I vec,g.word x= t.word a:=by
   apply g.page
   obtain ⟨e,he⟩:=ht a j g.core
   intro s
   rw [←hv s,←Equiv.sum_comp e (fun i=>(t.word j i).2.2 s)]
   exact Finset.sum_congr rfl fun i _=>DFunLike.congr_fun ((he i).2.2 rfl) s
 choose f hf using sheets
 rw [Trial.payoff,div_mul_cancel₀ _ t.cast_len_pos.ne',add_assoc,
   ←P.sector_const_score t.M _ (fun e=>nz (congrFun e j))]
 refine P.sector_le_of_pull (f:=f) ?_ ?_ ?_
 · intro s a a' e
   apply (g.word_rel K p b _ _ _).mpr
   rw [hf,hf]
   exact fun i=>t.loc i s e
 · intro a
   rw [g.word_val K p b,hf];rfl
 · intro a
   rw [g.word_score K p b _ c (h _),hf,
    ht.flat (g.steam K id b).isScore j a]
   rfl
end Gas
end OAI.NumberTheory.EllipticRank.Apex
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open DeskTheory
open scoped NumberField
variable {F:Type} [Field F] [NumberField F] {S:Scene} {P:Setup F S}
open Real Module
open Flow (Test)
namespace Sharp.Protocols
variable {α β γ A B:Type}
variable {K:Type} [Field K] [NumberField K] {N:Type}
open Analytic Filter Encoder
namespace Kite
variable [IsGalois ℚ K] [Laws P] [Harvest P] [Gaussian P] [Destruction P]
variable (k:Kite) {ι:K →+* F} {C D A:ℝ} (gate:Gates P ι C D)
variable (c:1≤C) (d:1≤D)
include gate c d
theorem plans (soft:Bool) (g:ℝ) (hg:C≤ g) (extra:ℝ)
   (license:Calibrated P ι∧extra=0∨
     soft= false∧Plan.premium K C D*(g+log k.base.L)≤extra):
   ∀ᶠ v in atTop,∀u:ℝ,∃p:Plan K,p.t=k.wing u∧p.C=C∧
     p.g= g∧p.soft= soft∧p.v∈ Set.Icc v (v+1)∧p.Ready P ι extra:=by
 obtain ⟨B,b,works⟩:=gate.perturb soft _ _ _ k.base.scale g hg
 obtain ⟨V,av⟩:=Plan.available P ι
 obtain ⟨W,com⟩:=Plan.eventually_comfortable P ι B
 have sharp: ∃X:ℝ,Calibrated P ι→ ∀p:Plan K,
     p.C=C→p.g= g→p.B=B→p.t.a=k.base.a→
     (∀i,X≤ p.w i)→Nonempty (p.Margin P ι 0):=by
   by_cases h:Calibrated P ι
   · obtain ⟨X,x⟩:=Plan.sharp h C g B k.base.a c b k.base.scale.freq
     exact ⟨X,fun _=>x⟩
   · exact ⟨0,fun e=>(h e).elim⟩
 obtain ⟨X,x⟩:=sharp
 filter_upwards [works (max (max B (V+B)) (max W X))] with v h u
 obtain ⟨q,good,run,lo,hi,w⟩:=h _ (k.wing u).fit
 let p:Plan K:=
   ⟨q,k.wing u,C,D,B,g,soft,c,d,b,hg,good,fun i=>(le_max_left _ _).trans ((le_max_left _ _).trans (w i))⟩
 refine ⟨p,rfl,rfl,rfl,rfl,⟨lo,hi⟩,av p (fun i=>?_),run,com p rfl (fun i=>?_),?_⟩
 · exact (le_max_right _ _).trans ((le_max_left _ _).trans (w i))
 · exact (le_max_left _ _).trans ((le_max_right _ _).trans (w i))
 rcases license with ⟨cal,rfl⟩ | ⟨hard,fee⟩
 · exact x cal p rfl rfl rfl rfl (fun i=>(le_max_right _ _).trans ((le_max_right _ _).trans (w i)))
 · exact Plan.coarse hard fee
variable [Spectrum.WAPI] (high:10000*C≤A)
include high
theorem hard (extra:ℝ→ℝ)
  (license: ∀g,A≤ g→Calibrated P ι∧extra g=0∨
   Plan.premium K C D*(2*g+log k.base.L)≤extra g):
  LP.Hard (k.region P ι) k.base.L A extra:=by
 intro g hg
 have b:=k.plans gate c d false (2*g) (by nlinarith) (extra g)
  ((license g hg).imp_right (fun h=>⟨rfl,h⟩))
 have v:Tendsto (fun w=>w+2*g) atTop atTop:=
  tendsto_atTop_add_const_right _ _ tendsto_id
 filter_upwards [v.eventually b,safe P ι k.base.m _ (exp_pos (-(2*g)))] with w plans floor u _
 obtain ⟨p,t,pc,pg,s,width,r⟩:=plans u
 have tune:p.Tune g A:=⟨by rwa [pc],hg,pg⟩
 have f:Safe P ι p.t.m p.eps w:=by rw [t,Plan.eps,pg];exact floor
 rw [←pg] at width
 simpa only [t] using! Plan.hard tune f r s width
theorem soft (cal:Calibrated P ι):
  LP.Soft (k.region P ι) k.base.p A:=by
 intro g hg W
 have b:=k.plans gate c d true (2*g) (by nlinarith) 0 (.inl ⟨cal,rfl⟩)
 have v:Tendsto (fun w=>w-k.base.L*(8*C*g)) atTop atTop:=
  tendsto_atTop_add_const_right _ _ tendsto_id
 obtain ⟨X,x⟩:=eventually_atTop.mp
  ((eventually_ge_atTop W).and (debit K (exp_pos (-(2*g)))))
 filter_upwards [v.eventually b,safe P ι k.base.m _ (exp_pos (-(2*g))),
  v.eventually (eventually_ge_atTop (X+2*g))] with w plans floor big u hu
 obtain ⟨p,t,pc,pg,s,width,r⟩:=plans u
 have tune:p.Tune g A:=⟨by rwa [pc],hg,pg⟩
 have f:Safe P ι p.t.m p.eps w:=by rw [t,Plan.eps,pg];exact floor
 have q:p.t.q≤2*k.base.p:=by
  rw [t]
  exact (Protocols.rate _).2.trans (by
   linarith only [(k.bounds (u:=u) ⟨hu.1,hu.2.trans (by norm_num)⟩).2,k.small.2,(Protocols.price k.base).1])
 obtain ⟨ww,l⟩:=x (p.v-p.g) (le_sub_iff_add_le.mpr (by rw [pg];exact big.trans width.1))
 simpa only [t] using! Plan.soft_step tune f r s (by rw [t,pc];exact width) q ww
  (by rw [←pg] at l;exact l)
end Kite
end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG
open OAI.NumberTheory.RankCircuits Config DeskTheory DeskTheory.Proof Wind
open Filter MeasureTheory
open scoped Topology Classical
variable {S:Scene} {K:Type} [Field K] [NumberField K] {C:Costs S K}
variable {α A B:Type} {ι:Type} [Fintype ι]
variable {a:Chart S ι} {p q:Face ι} {f:α→A} {g:α→B}
variable {x:Station C α} {b:Booth C α} {u:Config S K α} {k l:Sector ι}
private lemma offer_copy (x:Station C α) {P Q:Finset (Space ι)}
  (ne:P.Nonempty) (sub:P⊆Q)
  (h: ∀y∈P,u.Holds (a.site y) f):
  Offer (cold x) u (∑y∈Q,record (a.site y) f)
   ((gwidth Q-gwidth P)*rangeLog f):=by
 have G:(∑y∈Q,record (K:=K) (a.site y) f).Good:=
  (good_sum ..).mpr fun _ _=>good_record
 refine ⟨G,fun {z} gz=> ?_⟩
 rw [cold_q _ (gz.add G),cold_q _ gz]
 apply le_of_tendsto_of_tendsto (x.ready.roll.tendsto _ (gz.add G))
  ((x.ready.roll.tendsto _ gz).add_const _)
 filter_upwards [Clock.eventually_ge 0] with t ht
 have cp:=C.copy .cold (x.ready.trial_valid gz ht) a ne sub
  (f:=f∘x.reel.port) (fun y m=>by
   rw [Reel.trial_cfg]
   exact ((h y m).add.pull _).add_left)
 rw [rangeLog_comp _ x.ready.onto] at cp
 simp only [Shot.bill,Reel.trial_q,sub_add_eq_add_sub]
 apply sub_le_sub_right
 simpa only [Reel.trial_cfg,map_add,map_sum,pull_record,add_assoc] using cp
lemma Offer.close {v:Config S K α} {c:ℝ} {I:Type*} {L:Filter I} [L.NeBot]
  {g:I→ℝ} (t:Tendsto g L (𝓝 c)) (h: ∀ᶠ i in L,Offer b u v (g i)):
  Offer b u v c:=by
 refine .of_le_all fun d hd=> ?_
 obtain ⟨_,o,e⟩:=(h.and (t.eventually (gt_mem_nhds hd))).exists
 exact o.weaken e.le
lemma offer_sharp {U V:Finset (Face ι)}
  (h: ∀r∈k.faces,solo x a f r=0)
  (ne:U.Nonempty) (sub:U⊆V) (mem:p∈V)
  (paid: ∀q∈U,Knows (cold x) u a f q):
  Offer (cold x) u (tap a f p)
    ((∫s in k.carrier,faceTop V (dir s)-faceTop U (dir s) ∂angular ι)*
     rangeLog f):=by
 apply Offer.close ((width_limit k ne sub).mul_const _)
 filter_upwards [eventually_ge_atTop 0] with t ht
 have e:Offer (cold x) u (∑y∈camp k t U,record (a.site y) f) 0:=by
  refine (Offer.sum _ _ (fun _=>0) ?_).weaken (by simp)
  intro y m
  simp only [camp,Sector.normals,Finset.mem_union,Finset.mem_image] at m
  rcases m with ⟨_,⟨q,m,rfl⟩,rfl⟩ | ⟨q,m,rfl⟩
  · rw [←map_smul]
    refine (Offer.base.copy (a:=a) (t•q)).weaken ?_
    change 0+solo x _ _ _≤_
    rw [zero_add,sub_zero,solo_smul _ _ _ ht,h _ m,mul_zero]
  · exact paid _ m
 have m:dual ι p∈camp k t V:=
  Finset.mem_union_right _ (Finset.mem_image_of_mem _ mem)
 have j:=e.then_offer (offer_copy x (a:=a) (f:=f) (camp_nonempty ..)
  (show camp k t U⊆camp k t V by unfold camp;gcongr)
  (fun _ m=>(holds_sum m holds_record).add_left))
 exact (j.fetch (holds_sum m holds_record)).weaken (by simp)
def rise (k:Sector ι) (p:Face ι):=
 ∫s in k.carrier,max (p (dir s)) 0 ∂angular ι
lemma solo_le_rise (h: ∀r∈k.faces,solo x a f r=0) (p):
  solo x a f p≤rise k p*rangeLog f:=by
 have e:=(offer_sharp h (Finset.singleton_nonempty 0)
  (Finset.subset_insert p _) (Finset.mem_insert_self ..)
  (u:=0) (by simpa using Offer.base)).cold
 simp only [faceTop_sup (Finset.singleton_nonempty _),
  faceTop_sup (Finset.insert_nonempty ..),
  Finset.sup'_insert (Finset.singleton_nonempty _),
  Finset.sup'_singleton,zero_apply,sub_zero] at e
 exact e
lemma Hue.faces (h:Hue a x k f): ∀r∈k.faces,solo x a f r=0:=
 fun r m=>h _ (fun _ s=>Sector.mem_iff_faces.mp s r m)
lemma Hue.solo_le_rise (h:Hue a x k f) (p):
  solo x a f p≤rise k p*rangeLog f:=
 ANG.solo_le_rise h.faces p
lemma Hue.of_faces (h: ∀r∈k.faces,solo x a f r=0):Hue a x k f:=by
 intro p hp
 have e:rise k p=0:=by
  rw [rise,setIntegral_congr_fun k.compact.measurableSet
   (g:=fun _=>0) (fun s m=>max_eq_right (hp s m)),integral_zero]
 exact le_antisymm ((ANG.solo_le_rise h p).trans (by rw [e,zero_mul])) (solo_nonneg ..)
lemma rise_vert (k:Sector ι):rise k (coord none)=k.mass:=by
 simp [rise,Sector.mass]
 rfl
lemma vert_solo (a:Chart S ι) (x:Station C α) (f:α→A):
  solo x a f (coord none)=x.reel.H f:=by
 rw [solo,tap,←one_smul ℝ (coord none),here_vertical]
 rfl
lemma Hue.capacity (h:Hue a x k f):
  x.reel.H f≤k.mass*rangeLog f:=by
 simpa [vert_solo,rise_vert] using h.solo_le_rise (coord none)
end OAI.NumberTheory.EllipticRank.ANG
end
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square
open DeskTheory NumberField Rect
namespace Flyer
variable {z:Scenery} (f:Flyer z)
def u (j):=z.raw (f.x j)
def v:=z.raw f.y
theorem short_place {p:z.Letter} (h:bound z.kit f.u f.v p) (d):
   (f.sku d).Short 0 (z.place p):=by
 intro a
 obtain ⟨l,i,rfl⟩:=z.lane a
 change _≤Real.exp (f.widths _+_)
 rw [Scenery.place_walk,widths_walk,add_zero]
 rcases l with j|j
 · exact h.1 j i
 · simp only [span,Scenery.format]
   split
   · exact h.2 i
   · simp;positivity
def Backed (rate price:ℝ):Prop:=
 ∃d,Usher.Coherent f.A d∧(f.sku d).Supply z.theater.P price rate
variable [PrismAPI]
abbrev Parcel (d:𝓞 z.K):=
 Batch z.theater.P z.kit z.n f.s f.A d f.u f.v
theorem parcel [Grading z.theater.P] {d} (hd:Usher.Coherent f.A d)
   {B:f.Parcel d} {e h:ℝ} (l:e≤B.floor) (p:B.price≤h):
   f.Backed e h:=by
 obtain ⟨y,s⟩:=Grading.image B.x B.f
 refine ⟨d,hd,B.I,_,inferInstance,inferInstance,y,fun a i=>z.place (a.val i),
   ?_,?_,?_,?_⟩
 · exact s.ht.trans ((div_le_iff₀ (Nat.cast_pos.mpr Nat.card_pos)).mp p)
 · exact ((le_div_iff₀ (Nat.cast_pos.mpr Nat.card_pos)).mp l).trans_eq s.e.symm
 · exact fun _ _ e=>Subtype.ext (funext fun i=>z.place_injective (congrFun e i))
 intro i
 constructor
 · rintro ⟨_,a,rfl⟩
   exact f.short_place (B.bound i a) d
 apply (ANG.SKU.trueOn_zero (f.sku d) y _).mpr
 rintro _ ⟨σ,j,rfl⟩
 change Sharp.PowerTag _ _ _ y (fun a=>
   Usher.form f.A d σ (z.read (z.place (a.val i))) j)
 have eq:(fun a:Set.range B.f=>Usher.form f.A d σ (z.read (z.place (a.val i))) j)=
     (fun a=>Usher.form f.A d σ (a.val i) j):=
   funext fun a=>congrArg (fun v=>Usher.form f.A d σ v j) (z.read_place (a.val i))
 erw [eq]
 exact (mark ..).carry (B.tag i) (s.carry.comp (fun a=>a i)) σ j
end Flyer
end OAI.NumberTheory.EllipticRank.Casting
end
end
section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Apex
open OAI.NumberTheory.RankCircuits Spectrum Virtual Chip Set Filter Topology
variable {S:Scene} {F:Fleet} {C:Frame S}
variable {D:F.Slot→Set C.M} {K L α:Type} [Field K] [NormedField L]
variable [Finite α] [Nonempty α] {v:K →+* L} {I:Type}
open Real (exp)
structure Theater (S:Scene) (v:K →+* L) (α:Type) where
 c:Config S K α
 good:c.Good
 E:Eng S v
abbrev Log (S:Scene) (L α:Type) [NormedField L]:=
 {t:Tape S L α // Physical t}
namespace Theater
variable (T:Theater S v α)
def showAt (t:Log S L α):World S v α:=
 ⟨⟨T.c,T.good,t.1,t.2⟩,T.E⟩
def cost (u:Tape S L α):=T.E.cost T.c u
def Keeps (base t:Log S L α):=
 ∀q:Tape S L α,Physical q→
  Disjoint (used t.1 \ used base.1) (used q)→
  T.cost (base.1+q)≤T.cost (t.1+q)
def Reach (base:Log S L α) (b:ℝ) (P:Log S L α→Prop):Prop:=
 ∃t:Log S L α,base≤ t∧T.Keeps base t∧T.cost t.1≤b∧ ∀u,t≤u→P u
variable {T}
variable {base:Log S L α} {b b' :ℝ} {P Q:Log S L α→Prop}
lemma Reach.map (h:T.Reach base b P) (g: ∀u,base≤u→P u→Q u)
   (le:b≤b'):T.Reach base b' Q:=
 let ⟨t,hb,k,hc,i⟩:=h
 ⟨t,hb,k,hc.trans (EReal.coe_le_coe le),fun u l=>g u (hb.trans l) (i u l)⟩
omit [Finite α] [Nonempty α] in
lemma used_mono {t u:Tape S L α} (h:t≤u):used t⊆used u:=by
 obtain ⟨s,rfl⟩:=exists_add_of_le h
 rw [used_add];exact subset_union_left
variable {t:Log S L α}
lemma Keeps.plus (h:T.Keeps base t)
  {q:Tape S L α} (p:Physical q) (mono: ∀u,T.cost u≤T.cost (u+q)):
  T.Keeps base ⟨_,t.2.add p⟩:=by
 intro u pu d
 rw [add_right_comm _ q]
 exact (h u pu (d.mono_left (sdiff_subset_sdiff_left (used_mono le_self_add)))).trans
  (mono _)
variable (T base)
structure Cmd (P:Log S L α→Prop) (q:Tape S L α):Prop where
 footprint:used q⊆used base.1
 mono (u):T.cost u≤T.cost (u+q)
 achieve (u:Log S L α):base≤u→q≤u.1→P u
 install (t:Log S L α):base≤ t→(∀u,t≤u→P u)→
  T.cost (t.1+q)≤T.cost t.1
variable {T base} {q r:Tape S L α}
lemma Cmd.physical (h:T.Cmd base P q):Physical q:=
 h.footprint.trans base.2
lemma Cmd.zero:T.Cmd base (fun _=>True) 0:=
 ⟨by simp [used_zero],by simp,by simp,by simp⟩
lemma Cmd.add (h:T.Cmd base P q) (g:T.Cmd base Q r):
  T.Cmd base (fun u=>P u∧Q u) (q+r) where
 footprint:=by rw [used_add];exact union_subset h.footprint g.footprint
 mono u:=by rw [←add_assoc];exact (h.mono _).trans (g.mono _)
 achieve u hu hqr:=
  ⟨h.achieve u hu (le_self_add.trans hqr),g.achieve u hu (le_add_self.trans hqr)⟩
 install t ht a:=by
  let l:Log S L α:=⟨_,t.2.add h.physical⟩
  have e:t≤l:=(le_self_add:t.1≤l.1)
  rw [←add_assoc]
  exact (g.install l (ht.trans e) (fun u hu=>(a u (e.trans hu)).2)).trans
    (h.install t ht (fun u hu=>(a u hu).1))
lemma Cmd.sum {P:I→Log S L α→Prop} {q:I→Tape S L α}
  (h: ∀i,T.Cmd base (P i) (q i)) (s:Finset I):
  T.Cmd base (fun u=> ∀i∈ s,P i u) (∑i∈ s,q i):=by
 induction s using Finset.cons_induction with
 | empty=>simpa using (zero (T:=T) (base:=base))
 | cons i _ _ ih=>rw [Finset.sum_cons];simpa using (h i).add ih
lemma Cmd.iff (h:T.Cmd base P q):
   T.Reach base b P↔T.cost (base.1+q)≤b:=by
 constructor
 · rintro ⟨t,l,k,paid,done⟩
   exact (k q h.physical (disjoint_left.mpr fun _ hx hy=>hx.2 (h.footprint hy))).trans
    ((h.install t l done).trans paid)
 · intro paid
   let t:Log S L α:=⟨_,base.2.add h.physical⟩
   have l:base≤ t:=(le_self_add:base.1≤ t.1)
   have k:T.Keeps base base:=fun _ _ _=>le_rfl
   exact ⟨t,l,k.plus h.physical h.mono,paid,fun u hu=>
    h.achieve u (l.trans hu) (le_add_self.trans hu)⟩
variable (T base) in
def Trio (P Q R:Log S L α→Prop):=
 ∃p q r,T.Cmd base P p∧T.Cmd base Q q∧T.Cmd base R r∧Mix (1/2) p q r
variable {R:Log S L α→Prop}
lemma Trio.and (h:T.Trio base P Q R)
   {P' Q' R' :Log S L α→Prop}
   (g:T.Trio base P' Q' R'):
   T.Trio base (fun u=>P u∧P' u) (fun u=>Q u∧Q' u) (fun u=>R u∧R' u):=
 let ⟨_,_,_,p,q,r,m⟩:=h
 let ⟨_,_,_,p',q',r',m'⟩:=g
 ⟨_,_,_,p.add p',q.add q',r.add r',m.add m'⟩
lemma Trio.all [Finite I] {P Q R:I→Log S L α→Prop}
  (h: ∀i,T.Trio base (P i) (Q i) (R i)):
  T.Trio base (fun u=> ∀i,P i u) (fun u=> ∀i,Q i u) (fun u=> ∀i,R i u):=by
 cases nonempty_fintype I
 suffices ∀s:Finset I,
   T.Trio base (fun u=> ∀i∈ s,P i u) (fun u=> ∀i∈ s,Q i u)
    (fun u=> ∀i∈ s,R i u) by simpa using this Finset.univ
 intro s
 induction s using Finset.cons_induction with
 | empty=>
  simp
  exact ⟨_,_,_,.zero,.zero,.zero,.refl _⟩
 | cons i _ _ ih=>simpa using (h i).and ih
lemma Reach.mid (ha:T.Reach base b P) (hb:T.Reach base b' Q)
  (h:T.Trio base P Q R) (finite: ⊥ <T.cost base.1):
  T.Reach base ((b+b')/2) R:=by
 obtain ⟨p,q,r,cp,cq,cr,m⟩:=h
 have est (f:ℝ) (u) (P) (h:T.Reach base f P) (cu:T.Cmd base P u):
   ∃x:ℝ,T.cost (base.1+u)=x∧x≤ f:=by
  have le:=cu.iff.mp h
  have eq:=(EReal.coe_toReal (le.trans_lt (EReal.coe_lt_top _)).ne
   (finite.trans_le (cu.mono _)).ne').symm
  exact ⟨_,eq,EReal.coe_le_coe_iff.mp (eq ▸ le)⟩
 obtain ⟨x,e,l⟩:=est _ _ _ ha cp
 obtain ⟨y,f,k⟩:=est _ _ _ hb cq
 apply cr.iff.mpr
 exact (T.E.convex T.good T.good T.good (by constructor<;>norm_num)
  (.refl _) (.add (.refl _) m) _ _ e f).trans (EReal.coe_le_coe (by linarith only [l,k]))
end Theater
end OAI.NumberTheory.EllipticRank.Apex
end
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.LEX
open OAI.NumberTheory.RankCircuits
open DeskTheory DeskTheory.Proof
open OAI.NumberTheory.RankCircuits.Flow (Test Read Ctx)
open Filter
open scoped Topology NumberField
namespace Env
variable {E:Env}
def Perm (E:Env):=E.Color→Equiv.Perm ℕ
namespace Perm
instance:Group E.Perm:=inferInstanceAs (Group (E.Color→Equiv.Perm ℕ))
def of (p:E.Color→Equiv.Perm ℕ):E.Perm:=p
def index (π:E.Perm):E.Color→Equiv.Perm ℕ:=π
variable (π ρ:E.Perm)
abbrev root:Equiv.Perm E.Root where
 toFun r:=⟨r.color,π.index r.color r.index⟩
 invFun r:=⟨r.color,(π.index r.color).symm r.index⟩
 left_inv _:=Root.ext rfl (Equiv.symm_apply_apply ..)
 right_inv _:=Root.ext rfl (Equiv.apply_symm_apply ..)
@[simp] lemma color (r):(π.root r).color=r.color:=rfl
@[simp] lemma root_mk (c n):π.root ⟨c,n⟩=⟨c,π.index c n⟩:=rfl
@[simp] lemma e (r):(π.root r).e=r.e:=rfl
@[simp] lemma ht (r):(π.root r).ht=r.ht:=rfl
@[simp] lemma root_mul (r):(π* ρ).root r= π.root (ρ.root r):=rfl
@[simp] lemma root_one (r):(1:E.Perm).root r=r:=rfl
lemma root_inv:π⁻¹.root= π.root.symm:=rfl
def name (π:E.Perm) (n:ℕ) (k:E.Kind) (a:E.Name n k):E.Name n k:=
 (Name.equiv _ _).symm fun x=>
  Name.equiv _ _ a ⟨fun r=>x.1 (π.root r),fun i j b=>x.2 i j (π.name i j b)⟩
termination_by n
decreasing_by exact Fin.isLt i
lemma name_eval (n k a x):
  Name.equiv _ _ (π.name n k a) x=
   Name.equiv _ _ a ⟨fun r=>x.1 (π.root r),fun i j b=>x.2 i j (π.name i j b)⟩:=by
 rw [name,Equiv.apply_symm_apply]
@[simp]
lemma name_one (n k a):(1:E.Perm).name n k a=a:=by
 induction n using Nat.strong_induction_on generalizing k with
 | _ n ih=>
  apply (Name.equiv _ _).injective
  funext x
  rw [name_eval]
  simp only [fun (i:Fin n) j b=>ih i i.isLt j b]
  rfl
@[simp]
lemma name_mul (n k a):(π* ρ).name n k a= π.name n k (ρ.name n k a):=by
 induction n using Nat.strong_induction_on generalizing k with
 | _ n ih=>
  apply (Name.equiv _ _).injective
  funext x
  rw [name_eval,name_eval,name_eval]
  simp only [fun (i:Fin n) j b=>ih i i.isLt j b]
  rfl
abbrev key (a:E.Key):E.Key:=
 ⟨a.n,a.kind,π.name _ _ a.name⟩
def mapSpot:E.Spot→E.Spot
 | .root r=> .root (π.root r)
 | .key a=> .key (π.key a)
@[simp] lemma key_mul (a):(π* ρ).key a= π.key (ρ.key a):=by simp [key]
@[simp] lemma key_one (a):(1:E.Perm).key a=a:=by simp [key]
lemma mapSpot_mul (p):(π* ρ).mapSpot p= π.mapSpot (ρ.mapSpot p):=by
 cases p<;> simp [mapSpot]
lemma mapSpot_one (p):(1:E.Perm).mapSpot p= p:=by
 cases p<;> simp [mapSpot]
def spot:Equiv.Perm E.Spot where
 toFun:=π.mapSpot
 invFun:=(π⁻¹).mapSpot
 left_inv p:=by rw [←mapSpot_mul,inv_mul_cancel,mapSpot_one]
 right_inv p:=by rw [←mapSpot_mul,mul_inv_cancel,mapSpot_one]
lemma spot_mul (p):(π* ρ).spot p= π.spot (ρ.spot p):=mapSpot_mul ..
lemma spot_inv:(π⁻¹).spot= π.spot.symm:=Equiv.ext fun _=>rfl
@[simp] lemma spot_root (r):π.spot (.root r)= .root (π.root r):=rfl
@[simp] lemma spot_key (a):π.spot (.key a)= .key (π.key a):=rfl
lemma spot_one (p):(1:E.Perm).spot p= p:=mapSpot_one ..
@[simp] lemma spot_bundle (p):(π.spot p).bundle= p.bundle:=by cases p<;>rfl
lemma spot_sym (p):(π.spot p).Sym= p.Sym:=by cases p<;>rfl
def act (ω:E.Ω):E.Ω
 | .root r=>(π.root r).sym ω
 | .key a=>(π.key a).pad ω
lemma act_at (ω:E.Ω) (p:E.Spot):
 p.sym (π.act ω)=cast (π.spot_sym p) ((π.spot p).sym ω):=by cases p<;>rfl
@[simp] lemma root_sym (r:E.Root):r.sym∘ π.act=(π.root r).sym:=rfl
@[simp] lemma pad (a:E.Key):a.pad∘ π.act=(π.key a).pad:=rfl
@[simp] lemma arg (a:E.Key):a.arg∘ π.act=(π.key a).arg:=by
 funext ω
 exact (name_eval π a.n a.kind a.name (levels _ ω)).symm
@[simp] lemma res (a:E.Key):a.res∘ π.act=(π.key a).res:=
 congrArg (fun (f:E.Ω→E.Arg a.kind) ω=>E.residual a.kind (f ω) ((π.key a).pad ω)) (π.arg a)
lemma act_mul:(π* ρ).act= ρ.act∘ π.act:=by
 funext ω p
 cases p with
 | root=>rfl
 | key a=>
  change ω (.key ⟨_,_,(π* ρ).name _ _ a.name⟩)=_
  rw [name_mul]
  rfl
@[simp] lemma act_one:(1:E.Perm).act= id:=by
 funext ω p
 cases p with
 | root=>rfl
 | key a=>
  change ω (.key ⟨_,_,(1:E.Perm).name _ _ a.name⟩)=_
  rw [name_one]
  rfl
@[simp] lemma act_inv_act:π.act∘(π⁻¹).act= id:=by rw [←act_mul,inv_mul_cancel,act_one]
@[simp] lemma inv_act_act:(π⁻¹).act∘ π.act= id:=by rw [←act_mul,mul_inv_cancel,act_one]
lemma act_surjective:Function.Surjective π.act:=Function.RightInverse.surjective
 (show Function.RightInverse (π⁻¹).act π.act from congrFun π.act_inv_act)
variable {k:E.Kind} {f:E.Ω→E.Arg k}
lemma first {n name} (h:First f n name):First (f∘ π.act) n (π.name n k name):=by
 obtain ⟨⟨x,y,l⟩,eq,j⟩:=h
 obtain ⟨x,rfl⟩:=π.act_surjective x
 obtain ⟨y,rfl⟩:=π.act_surjective y
 refine ⟨⟨x,y,l⟩, ?_,fun m b t=>j m ((π⁻¹).name _ _ b) ?_⟩
 · exact (π.arg ⟨_,_,name⟩).symm.trans (congrArg (· ∘_) eq)
 · refine ((π⁻¹).arg ⟨_,_,b⟩).symm.trans ?_
   rw [t,Function.comp_assoc,act_inv_act,Function.comp_id]
@[simp] lemma split (k:E.Kind) (f:E.Ω→E.Arg k):
   E.split k f∘ π.act=E.split k (f∘ π.act):=by
 by_cases h: ∃n a,First f n a
 · obtain ⟨n,a,h⟩:=h
   rw [h.split_eq,(π.first h).split_eq]
   rfl
 have h' : ¬∃n a,First (f∘ π.act) n a:=by
   rintro ⟨n,a,t⟩
   have j:=(π⁻¹).first t
   rw [Function.comp_assoc,act_inv_act,Function.comp_id] at j
   exact h ⟨_,_,j⟩
 rw [Env.split,dite_eq_right h,Env.split,dite_eq_right h']
 rfl
lemma act_congr {c:E.Chart} (hc:c.Sound)
  (agree: ∀r,Spot.root r∈c→π.root r= ρ.root r) (p) (hp:p∈c):
  ∀ω,p.sym (π.act ω)= p.sym (ρ.act ω):=by
 induction p using (measure Spot.level).wf.induction with
 | h p ih=>
  cases p with
  | root r=>
   have he:π.index r.color r.index= ρ.index r.color r.index:=
    congrArg Root.index (agree _ hp)
   intro ω
   change ω (.root ⟨_,π.index _ _⟩)=_
   rw [he];rfl
  | key a=>
   have ea:a.arg∘ π.act=a.arg∘ ρ.act:=by
    funext ω
    exact ((hc a hp).2.inter (Uses.arg a))
     (fun _ m=>ih _ (Nat.lt_succ_of_le m.2) m.1 ω)
   have en:π.name _ _ a.name= ρ.name _ _ a.name:=
    Name.arg_inj ((π.arg a).symm.trans (ea.trans (ρ.arg a)))
   intro ω
   change ω (.key ⟨_,_,π.name _ _ a.name⟩)=_
   rw [en];rfl
end Perm
variable {A:Type} {f:E.Ω→A} {s:Set E.Root} {π ρ:E.Perm}
 {P:Flow.Ports} {T:Test P E.Ω}
lemma On.congr (h:On s f) (agree:Set.EqOn π.root ρ.root s):
  f∘ π.act= f∘ ρ.act:=by
 obtain ⟨c,hc,w,u⟩:=h
 funext ω
 exact u fun _ m=>Perm.act_congr _ _ hc (fun r t=>agree (w r t)) _ m ω
lemma On.fixed (h:On s f) (fix:Set.EqOn π.root id s):f∘ π.act= f:=
 (h.congr (ρ:=1) fix).trans (by simp)
lemma Based.congr (h:Based s T) (agree:Set.EqOn π.root ρ.root s):
  T.pull π.act=T.pull ρ.act:=by
 unfold Test.pull
 apply Multiset.map_congr rfl
 intro r m
 exact congrArg (fun f=>(⟨r.depth,r.band,f⟩:Read P E.Ω)) ((h _ m).congr agree)
lemma Based.fixed (h:Based s T) (fix:Set.EqOn π.root id s):T.pull π.act=T:=
 (h.congr (ρ:=1) fix).trans (by simp)
end Env
end OAI.NumberTheory.EllipticRank.LEX
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical
open scoped Pointwise
variable {S K α:Type} [Field K] {P:Market S K} {s:Finset S} {x y:Ledger P α}
def Here (s:Finset S) (x:Ledger P α):Prop:=
 ∃D,mint P D=x∧D.loc.supp⊆ s
lemma Here.add (h:Here s x) (g:Here s y):Here s (x+y):=by
 obtain ⟨D,rfl,h⟩:=h
 obtain ⟨E,rfl,g⟩:=g
 exact ⟨_,mint_prod ..,(Layout.supp_prod ..).trans (Set.union_subset h g)⟩
lemma here_zero:Here s (0:Ledger P α):=
 ⟨_,mint_zero _,by simp [Layout.supp]⟩
lemma here_coin (c:ℝ):Here s (coin c:Ledger P α):=
 ⟨_,rfl,by simp [Layout.supp]⟩
lemma here_stamp {i} (hi:i∈ s) {B:Type} (f:α→B):
   Here s (stamp P i f):=
 ⟨_,rfl,(Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr hi)⟩
variable [Finite α] {c d:ℝ} {X Y:Set (Ledger P α)}
structure Hunt (s:Finset S) (x:Ledger P α) (X:Set (Ledger P α)) (c:ℝ):Prop where
 here:Here s x
 offer {z:Ledger P α} (hz:Here s z) {r:ℝ} (e:cost (z+x)=r):
  ∃y∈X,Here s y∧ ∃b:ℝ,cost (z+y)=b∧r≤b+c
lemma hunt_refl (hx:Here s x) (hm:x∈X) (hc:0≤c):Hunt s x X c:=
 ⟨hx,by intro _ _ _ e;exact ⟨_,hm,hx,_,e,le_add_of_nonneg_right hc⟩⟩
lemma Hunt.add (h:Hunt s x X c) (g:Hunt s y Y d):
  Hunt s (x+y) (X+Y) (c+d):=by
 refine ⟨h.here.add g.here,?_⟩
 intro z hz r e
 rw [←add_assoc] at e
 obtain ⟨y',hy,sy,a,ea,hra⟩:=g.offer (hz.add h.here) e
 rw [add_right_comm] at ea
 obtain ⟨x',hx,sx,b,eb,hab⟩:=h.offer (hz.add sy) ea
 exact ⟨_,Set.add_mem_add hx hy,sx.add sy,b,by rw [←add_assoc,add_right_comm,eb],by linarith⟩
lemma Hunt.mono (h:Hunt s x X c) (hd:c≤d):Hunt s x X d:=by
 refine ⟨h.here,?_⟩
 intro z hz r e
 obtain ⟨y,hy,sy,a,ea,hra⟩:=h.offer hz e
 exact ⟨_,hy,sy,_,ea,hra.trans (add_le_add le_rfl hd)⟩
omit [Finite α] in
abbrev replace (D:Device S (α→K)) (f:D.X→α→K):=
 { D with val:=f }
variable {W:Finset S→ℝ} {v:AbsoluteValue K ℝ} (p:Price W v)
 {I:Type} [Fintype I]
lemma fragment (hs:s.Nonempty)
  (D:Device S (α→K)) (hD:D.loc.supp⊆ s)
  (f:I→D.X→α→K) (hf: ∀a,D.val a= ∑i,f i a)
  {z:Ledger (sectorMarket p) α} (hz:Here s z) {r b:ℝ}
  (e:cost (z+mint _ D)=r) (h:b+W s*Real.log (Fintype.card I)<r):
  ∃i,b<cost (z+mint _ (replace D (f i))):=by
 by_contra! hc
 obtain ⟨Z,rfl,hZ⟩:=hz
 let A (d:Device S (α→K)):=(Z.prod d).map (readAll α)
 have eq (d):cost (mint (sectorMarket p) Z+mint _ d)=
    p.sector (A d).loc (A d).w (A d).val:=by rw [←mint_prod,cost_mint];rfl
 have ha:(A D).val= ∑i,(A (replace D (f i))).val:=by
  ext
  simp [A,replace,hf,Finset.sum_apply,Finset.mul_sum]
 refine not_le.mpr (EReal.coe_lt_coe_iff.mpr h) ?_
 rw [←e,eq,ha]
 exact p.sector_sum_le hs ((Layout.supp_prod ..).trans (Set.union_subset hZ hD))
  (A D).isScore (fun i=>(eq _).ge.trans (hc i))
lemma hunt_fragments (hs:s.Nonempty)
   (D:Device S (α→K)) (hD:D.loc.supp⊆ s)
   (f:I→D.X→α→K) (hf: ∀a,D.val a= ∑i,f i a)
   (hd:W s*Real.log (Fintype.card I)<d)
   (X:Set (Ledger (sectorMarket p) α))
   (hx: ∀i,
    (∃y∈X,Here s y∧
     mint _ (replace D (f i))≤y+coin (c-d)∧
     (∃fee,y≤ mint _ D+coin fee))∨
    mint (sectorMarket p) (replace D (f i))≤ mint _ D+coin (-d)):
   Hunt s (mint _ D) X c:=by
 refine ⟨⟨_,rfl,hD⟩,?_⟩
 intro z hz r e
 obtain ⟨i,hi⟩:=fragment p hs D hD f hf hz e (b:=r-d) (by linarith)
 rcases hx i with ⟨y,hy,sy,lo,fee,hfee⟩|tail
 swap
 · have t:=hi.trans_le (cost_mono (add_le_add le_rfl tail))
   rw [←add_assoc,cost_coin,e, ←EReal.coe_add,←sub_eq_add_neg] at t
   exact lt_irrefl _ t |>.elim
 have upper:=cost_mono (add_le_add (le_refl z) hfee)
 rw [←add_assoc,cost_coin,e,←EReal.coe_add] at upper
 have lower:=hi.trans_le (cost_mono (add_le_add le_rfl lo))
 rw [←add_assoc,cost_coin] at lower
 refine ⟨_,hy,sy,?_⟩
 generalize cost (z+y)=u at*
 induction u
 · simp at lower
 swap; · exact (EReal.coe_ne_top _ (top_unique upper)).elim
 refine ⟨_,rfl,?_⟩
 rw [←EReal.coe_add,EReal.coe_lt_coe_iff] at lower
 linarith
end Aero
end RankCircuits
end NumberTheory
end OAI
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Virtual
open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)
variable {S:Scene} {L:Type} [NormedField L]
open Chip
variable {K α β:Type} [Field K] {v:K →+* L}
 {t:Test S L α} {z:Sig S L α} {p q:Tape S L α} {f:β→α}
 {ts us:Multiset (Test S L α)} {c:Config S K α}
abbrev blend (x a b:ℝ):=(1-x)*a+x*b
lemma mix_final {x a b c d:ℝ}:
  Mix x (finalTape (retarget t a b) z) (finalTape (retarget t c d) z)
   (finalTape (retarget t (blend x a c) (blend x b d)) z):=by
 unfold finalTape target
 simp only
 rw [show t.center+blend x b d=(1-x)*(t.center+b)+x*(t.center+d) by unfold blend;ring]
 exact .tap
variable [Finite α] [Nonempty α] {x:ℝ} {ws:Multiset (Test S L α)}
lemma mix_impl (v:K →+* L) (h:ATest.Mix x ts us ws) {D} (d:Set.Finite D):
  ∃p q r,Impl v ts p∧Impl v us q∧Impl v ws r∧Mix x p q r∧
   Disjoint D (used p)∧used p=used q∧used p=used r:=by
 induction h generalizing D with
 | refl ts=>
  obtain ⟨p,i,g⟩:=implement_fresh v ts d
  exact ⟨p,p,p,i,i,i,.refl _,g,rfl,rfl⟩
 | add _ _ l r=>
  obtain ⟨p,q,s,i,j,k,m,g,a,b⟩:=l d
  obtain ⟨p',q',s',i',j',k',m',g',a',b'⟩:=r (d.union (used_fin p))
  obtain ⟨g',dd⟩:=disjoint_union_left.mp g'
  exact ⟨_,_,_,i.add i' dd,j.add j' (by rwa [Apart,←a,←a']),k.add k' (by rwa [Apart,←b,←b']),
   m.add m',by rw [used_add,disjoint_union_right];exact ⟨g,g'⟩,
   by rw [used_add,used_add,a,a'],by rw [used_add,used_add,b,b']⟩
 | @test F U u c w h h' e e'=>
  let t:Test S L α:=⟨F,U,u,c,w,h,e⟩
  obtain ⟨p,z,P,g⟩:=prepare v t d
  have Q:=P.retarget h' e'
  have R:=P.retarget (blend x h h') (blend x e e')
  exact ⟨_,_,_,.single P,.single Q,.single R,
   .add (.refl _) (mix_final (t:=t) (a:=h) (b:=e)),by rwa [P.footprint],
   P.footprint.trans Q.footprint.symm,P.footprint.trans R.footprint.symm⟩
end OAI.NumberTheory.RankCircuits.Virtual
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Virtual
open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)
variable {S:Scene} {L:Type} [NormedField L]
open Chip
variable {K α β:Type} [Field K] {v:K →+* L}
 {t:Test S L α} {z:Sig S L α} {p q:Tape S L α} {f:β→α}
 {ts us:Multiset (Test S L α)} {c:Config S K α}
variable [Finite α] [Nonempty α]
omit [Nonempty α] in
lemma can_pay (v:K →+* L) (c:Config S K α) (ts) (t:Test S L α):
   ∃a,Accept t a t.d∧Near (worst v c ts) t a t.d:=by
 obtain ⟨i,h⟩:=t.window.bounded
 obtain ⟨M,x,n⟩:=(worst_theory v c ts).model t.center
 obtain ⟨u,bound⟩:=exp_bound ‖x.eval t.word‖
 refine ⟨max (t.h-u) (|t.d| *i.b), ?_, ?_⟩
 · intro k g
   have kp:=i.pos.trans (h g).1
   have upper:=mul_le_mul (neg_le_abs t.d) (h g).2.le kp.le (abs_nonneg _)
   linarith only [upper,le_max_right (t.h-u) (|t.d| *i.b)]
 intro V _ v r hr
 rw [←n,Model.Symbol.eval]
 rcases V.eq_empty_or_nonempty with rfl|⟨k,hk⟩
 · rw [M.act.empty,norm_zero];exact Real.exp_nonneg _
 · exact (M.contraction _ v _).trans
    (bound.trans (Real.exp_le_exp.mpr (by have hh:=hr k hk;unfold depth at hh;linarith only [hh,le_max_left (t.h-u) (|t.d| *i.b)])))
variable (E:Eng S v)
def quote (c:Config S K α) (ts:Multiset (Test S L α)):EReal:=
 E.cost c (implement v ts).choose
lemma Impl.quote (i:Impl v ts p) (hc:Valid c ts):
 quote E c ts=E.cost c p:=(implement v ts).choose_spec.uniq E i hc
omit [Finite α] [Nonempty α] [NormedField L] in
lemma valid_test (hc:Valid c ts) (ht:t.Held c):Valid c (ts+{t}):=
 ⟨hc.config,by simpa [or_imp,forall_and] using And.intro (fun t=>hc.held t) ht⟩
lemma quote_test (I:Integral v) (hc:Valid c ts) (ht:t.Held c)
  {a b} (ok:Accept t a b) (near:Near (worst v c ts) t a b):
  quote E c (ts+{t})≤quote E c ts+ ↑(fee t.F t.U a b):=by
 obtain ⟨p,i⟩:=implement v ts
 obtain ⟨q,z,P,d⟩:=prepare v t (used_fin p)
 have apart:Apart p (q+finalTape t z):=by rwa [Apart,P.footprint]
 rw [(i.add (.single P) apart).quote E (valid_test hc ht),i.quote E hc]
 apply P.buy (W:=i.site E hc) d ht ok
 have model:=i.theory (W:=(i.site E hc).after P.physical) I le_self_add hc
 exact fun V sub u b h=>(model.le _ _).trans (near V sub u b h)
lemma quote_lower (hc:Valid c ts):E.cost c 0≤quote E c ts:=by
 obtain ⟨p,i⟩:=implement v ts
 rw [i.quote E hc]
 let W:World S v α:=⟨⟨c,hc.config.good,0,physical_zero⟩,E⟩
 have:E.cost c 0≤E.cost c (0+p):=i.mono (W:=W) (apart_zero _).symm hc.held
 simpa using this
lemma quote_upper (I:Integral v) (hc:Valid c ts):
  ∃b:ℝ, ∀E:Eng S v,quote E c ts≤E.cost c 0+b:=by
 induction ts using Multiset.induction_on with
 | empty=>
  refine ⟨0,fun E=> ?_⟩
  rw [Impl.zero.quote E hc,EReal.coe_zero,add_zero]
 | cons t ts ih=>
  have ht:=hc.held t (by simp)
  have g:Valid c ts:=⟨hc.config,fun r m=>hc.held r (Multiset.mem_cons_of_mem m)⟩
  obtain ⟨a,ok,near⟩:=can_pay v c ts t
  obtain ⟨b,u⟩:=ih g
  refine ⟨b+fee t.F t.U a t.d,fun E=> ?_⟩
  rw [←Multiset.singleton_add,add_comm _ ts,EReal.coe_add,←add_assoc]
  exact (quote_test E I g ht ok near).trans (add_le_add (u E) le_rfl)
end OAI.NumberTheory.RankCircuits.Virtual
end
end
end
section
-- SPDX-License-Identifier:Apache-2.0
-- openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
namespace WdB105
open OAI.NumberTheory.RankCircuits NSA Growth Square
variable (z:Params)
theorem dockScale:z.d≤z.G:=by
 apply le_trans _ z.rG.le
 exact le_of_not_ge fun h=>z.gaps_d.2 (z.on_r.2.mono h)
theorem dockTick:z.G.Tiny (1/(z.n:fixed Real)):=by
 have k:Grow z.sharp.v 1 ((z.T:fixed Real)^4):=by
  simpa only [one_pow] using z.bounds.1.grow.pow 4
 apply Scale.Tiny.mono (G:=z.sharp) _ z.sharp_ge
 intro w
 apply Grow.trans_much k z.on_n.2
 simpa only [one_mul,div_mul_cancel₀ _ z.on_n.1.ne'] using
  Grow.mul w (Grow.refl (z.n:fixed Real))
theorem dockLoad (s:Slot):
  AlmostEq z.G.v (((z.ratioBill s:fixed Int):fixed Real)/z.n) s.t:=by
 obtain ⟨l,r⟩:=z.ratioBill_load s
 apply Grow.trans_much _ (dockTick z)
 apply Grow.of_abs_le
 rw [abs_of_nonneg (sub_nonneg.mpr l)]
 exact (sub_le_iff_le_add'.mpr r).trans (le_abs_self _)
theorem dockLog {p:HPrime} (hp:z.Has p):z.G.Mod p.log:=
 (z.on_p p hp).mono (z.ur.le.trans z.rG.le)
theorem dockNu {s:Slot} (l:z.Live s):z.G.Mod s.nu:=by
 apply Scale.Mod.mono _ (dockScale z)
 apply Scale.Mod.of_between _ s.nu_pos.le s.nu_bounds.2
 rw [div_eq_mul_inv]
 exact l.mu.2.mul l.mod.2.1
end WdB105
section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Apex
open MvPolynomial
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor ScoreSector Chip Bose Bose.Device
variable {S σ K I:Type} [Fintype σ] [Field K]
variable {W:Finset S→ℝ} {v:AbsoluteValue K ℝ}
namespace Gas
variable (g:Gas S σ) (P:Price W v)
def shift (base:ℝ) (s:σ) (d:ℝ) (s' :σ):=
 base+if s= s' then d else 0
def baseline (c:σ→ℝ):=(g.steam K id (linear c)).price P
lemma shift_total (base:ℝ) (s:σ) (d:ℝ) [Fintype I] {D:σ→ℕ}
  (m:Reg I D):
  total (linear (shift base s d)) m=
   total (linear (fun _=>base)) m+d*D s:=by
 simp [total_linear,shift,add_mul,Finset.sum_add_distrib]
structure Round (base x:ℝ) where
 I:Type
 [fin:Fintype I]
 [nz:Nonempty I]
 D:σ→ℕ
 high (r:ℝ) (p:Reg I D→ℝ):
  (∀m,p m= total (linear (fun _=>base)) m+r)→
  (Fintype.card I*x+r:ℝ)<(g.reg K p).price P
instance cabLaunchInst1182x1:(fun {t:Sort _} (_:t)=>t) (@Round.fin):= @Round.fin
instance cabLaunchInst1182x2:(fun {t:Sort _} (_:t)=>t) (@Round.nz):= @Round.nz
lemma round {base x:ℝ} (hx:(x:EReal)< g.baseline P (fun _=>base)) (N:ℕ):
  ∃r:g.Round P base x,N≤ Fintype.card r.I:=by
 obtain ⟨t,len,ht,a,nz,gap⟩:=long P
  (g.steam K id (linear (fun _=>base))).isScore hx N
 refine ⟨{ I:=t.I
           D s:= ∑i,(t.word a i).2.2 s
           high:= ?_ },len⟩
 intro c p h
 refine lt_of_lt_of_le ?_ (g.reg_lower P _ t ht a nz _ (fun _=>rfl) c p h)
 rw [EReal.coe_lt_coe_iff,add_lt_add_iff_right,mul_comm _ x]
 exact mul_lt_mul_of_pos_right gap t.cast_len_pos
variable {g P}
variable {base x:ℝ}
lemma Round.slope (r:g.Round P base x) (s:σ) (d z:ℝ)
  (h:g.baseline P (shift base s d)≤(x+d*z:ℝ)):
  d*r.D s<d*(Fintype.card r.I*z):=by
 have gap:=(r.high _ _ (shift_total base s d)).trans_le (g.reg_upper P _ h)
 rwa [EReal.coe_lt_coe_iff,mul_add,add_lt_add_iff_left,mul_left_comm] at gap
def boosted (base:ℝ) (bonus:(σ→₀ ℕ)→ℝ) (a:σ→₀ ℕ):=
 linear (fun _=>base) a+bonus a
lemma Round.boost (r:g.Round P base x)
  (bonus:(σ→₀ ℕ)→ℝ) (b e:ℝ)
  (loss: ∀m:Reg r.I r.D,Real.exp (-(e*Fintype.card r.I))≤v (m.mult:K))
  (avg: ∀i,b≤(∑m:Reg r.I r.D,bonus (piece m i))/
   Fintype.card (Reg r.I r.D)):
  (x+(b-e):ℝ)<(g.steam K id (boosted base bonus)).price P:=by
 let gain:=Fintype.card r.I*(b-e)
 let linearPart:= ∑s,base*r.D s
 by_contra! le
 refine (r.high gain (fun _=>linearPart+gain) (fun m=>by rw [total_linear])).not_ge ?_
 rw [show Fintype.card r.I*x+gain= Fintype.card r.I*(x+(b-e)) from (mul_add ..).symm]
 refine g.flash P _ _ (g.reg_upper P _ le) loss ?_
 have split (m:Reg r.I r.D):total (boosted base bonus) m=
   linearPart+ ∑i,bonus (piece m i):=by
  rw [←show total (linear (fun _=>base)) m=linearPart from total_linear _ _]
  simp [total,boosted,Finset.sum_add_distrib]
 have count:(Fintype.card (Reg r.I r.D):ℝ)≠0:=by positivity
 simp_rw [split]
 rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
  (add_div),nsmul_eq_mul,mul_div_cancel_left₀ _ count,add_assoc,add_le_add_iff_left,
  Finset.sum_comm,Finset.sum_div]
 exact le_trans (show _≤ ∑_:r.I,b by
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  unfold gain
  exact le_of_eq (by ring)) (Finset.sum_le_sum fun i _=>avg i)
variable {F:Fleet}
variable (G:Gas S F.Slot) (P)
open Aero
def pot (base:ℝ) (h:F.I→ℝ):
  Asset (sectorMarket P) (MvPolynomial F.Slot K):=
 (∑s,port P ⟨G.core,base⟩ (X s))+
  ∑j,port P ⟨G.core,2*base+h j.1⟩ (F.quad K j)
def gross (base:ℝ) (h:F.I→ℝ):=
 run (G.out K) (G.walls P+G.pot P base h)
lemma gross_lower (base:ℝ) (h:F.I→ℝ):
  (G.steam K id (boosted base (fun a=>F.income h a))).price P≤ G.gross P base h:=by
 have sx:=stock_sum (s:=Finset.univ)
  (fun s:F.Slot=>fun _=>stock_port P ⟨G.core,base⟩ (X s:MvPolynomial F.Slot K))
 have sz:=stock_sum (s:=Finset.univ)
  (fun j:F.Entry=>fun _=>stock_port P ⟨G.core,2*base+h j.1⟩ (F.quad K j))
 let fuel:=furnace G.core (sx.add sz)
 have var s:fuel.ok base (X s):=by
  refine le_trans ?_ (le_add_of_nonneg_right sz.pos)
  exact Finset.single_le_sum (fun s _=>
   (stock_port P ⟨G.core,base⟩ (X s:MvPolynomial F.Slot K)).pos) (Finset.mem_univ s)
 have out j:fuel.ok (2*base+h j.1) (F.quad K j):=by
  refine le_trans ?_ (le_add_of_nonneg_left sx.pos)
  exact Finset.single_le_sum (fun j _=>
   (stock_port P ⟨G.core,2*base+h j.1⟩ (F.quad K j)).pos) (Finset.mem_univ j)
 choose p lead fireable using F.witness fuel base h var out
 refine le_trans (G.lead P id p _ F.weight lead) ?_
 rw [scene_price]
 exact run_le_run _ (add_le_add le_rfl (fire (sx.add sz) _ _ fireable))
local instance (priority:=high) (a b:F.Slot):Decidable (a=b):=Classical.propDecidable _
theorem yield_est (R:F.Slot→ℝ) (q:ℝ) (wet:F.Wet R q)
  (T:ℝ) (pos:0<T) (high: ∀s,1/q≤T*R s)
  (h:F.I→ℝ) (hn: ∀i,0≤h i)
  (base x:ℝ)
  (hx:(x:EReal)< G.baseline P (fun _=>base))
  (M:F.Slot→ℝ) (d:ℝ) (dp:0<d)
  (upper: ∀s,G.baseline P (shift base s d)≤(x+d*M s:ℝ))
  (lower: ∀s,G.baseline P (shift base s (-d))≤
   (x+(-d)*(T*R s+1):ℝ))
  (e:ℝ)
  (loss: ∀(J:Type) [Fintype J] (D:F.Slot→ℕ),
   (∀s,(D s:ℝ)≤M s*Fintype.card J)→
   ∀m:Reg J D,Real.exp (-(e*Fintype.card J))≤v (m.mult:K)):
  (x+(T*F.payoff R q h-e):ℝ)≤ G.gross P base h:=by
 by_contra! short
 obtain ⟨z,lo,hi⟩:=EReal.exists_between_coe_real short
 rw [EReal.coe_lt_coe_iff] at hi
 let b:=z-x+e
 obtain ⟨N,survey⟩:=wet.survey pos high hn (show b<_ by unfold b;linarith)
 obtain ⟨r,len⟩:=G.round P hx N
 have small s:(r.D s:ℝ)≤M s*Fintype.card r.I:=by
  rw [mul_comm]
  exact ((mul_lt_mul_iff_right₀ dp).mp (r.slope _ _ _ (upper s))).le
 have big s:Fintype.card r.I*(T*R s)+N≤(r.D s:ℝ):=by
  have gt:=r.slope _ _ _ (lower s)
  rw [neg_mul,neg_mul,neg_lt_neg_iff,mul_lt_mul_iff_right₀ dp,mul_add,mul_one] at gt
  exact le_trans (add_le_add le_rfl (Nat.cast_le.mpr len)) gt.le
 have earn:=(r.boost (fun a=>F.income h a) b e (loss r.I r.D small)
  (fun i=>survey r.I i r.D big)).trans_le (G.gross_lower P base h)
 rw [show x+(b-e)=z by unfold b;ring] at earn
 exact lo.not_ge earn.le
end Gas
end OAI.NumberTheory.EllipticRank.Apex
end
end
noncomputable section
section
namespace OAI.NumberTheory.RankCircuits.Assembly
open NSA Growth HX HX.Obj Square Igneous Freeze VF
variable [PlaceAPI] {z:Archive}
omit [PlaceAPI]
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {V:C.Obj} {k:(fixed Real)}
set_option synthInstance.maxSize 2048 in
def clasp (m:G.Mod k) (A B:V.Flag):=
 A.shift (-k) m.neg⊔B⊓A.shift k m
set_option synthInstance.maxSize 2048 in
lemma clasp_unit (m:G.Mod k) (A B:V.Flag):
  (clasp m A B).unitPt=A.unitPt.grab B.unitPt (G.res k):=by
 rw [clasp,Flag.unitPt_sup,Flag.unitPt_inf,Flag.unitPt_shift,Flag.unitPt_shift,Scale.res_neg]
 rfl
set_option synthInstance.maxSize 2048 in
lemma move_clasp (m:G.Mod k) (A B:V.Flag) (u:V.Aut):
 u.move (clasp m A B)=clasp m (u.move A) (u.move B):=by simp [clasp]
set_option synthInstance.maxSize 2048 in
lemma clasp_nudge (p:0≤k) (m:G.Mod k) (A B:V.Flag):
  (clasp m A B).Nudged A k:=by
 refine .of_shift (mk:=m) (sup_le (Flag.shift_mono le_rfl (by grind)) inf_le_right) ?_
 have h:A.shift (-k) m.neg≤clasp m A B:=le_sup_left
 simpa using Flag.shift_mono (ma:=m) (mb:=m) h le_rfl
set_option synthInstance.maxSize 2048 in
lemma clasp_reserve (q:Strip) (d:Recipe) (u j:V.Aut) {K:ℝ} {ε:G.R}
   (m:G.Mod k) (hK:1≤K) (he:0< ε) (hp:0< G.res k)
   (ks:Capped (G.res k/ ε) q.store)
   (X Y T B R:V.Flag)
   (y:Capped ((u.move Y).nd₁ (j.move Y)/ε) (K*d.η/Real.sqrt q.s))
   (t:Capped ((u.move T).nd₁ (j.move T)/ε) (K*d.η/Real.sqrt q.s))
   (step:Capped (X.nd T/ε) (2/Real.sqrt q.s))
   (f:B.Nudged R k) (near:OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (R.nd (j.move Y)) (ε)):
   Capped ((((clasp m Y (u.symm.move B)).nd T^2-Y.nd X^2)-
    (B.nd (j.move T)^2-(clasp m B (u.move Y)).nd (j.move X)^2))/ε^2)
    (10*K*q.loss d):=by
 rw [←u.nd_move, ←u.nd_move Y X,move_clasp,Iso.move_symm_move]
 simp only [Flag.nd_def,clasp_unit]
 refine q.reserve d hK he hp.le ks _ _ _ _ (j.move Y).unitPt _ _ R.unitPt y t ?_ ?_ ?_ near ?_ ?_
 · rw [←Flag.nd_def,Iso.nd_move]
   exact step
 · rw [←Flag.unitPt_shift _ m]
   exact Flag.unitPt_mono (f.le_shift m)
 · rw [←Flag.unitPt_shift _ m]
   exact Flag.unitPt_mono (f.symm.le_shift m)
 · exact (u.nd_move Y X).trans (j.nd_move Y X).symm
 · exact (u.nd_move Y T).trans (j.nd_move Y T).symm
end OAI.NumberTheory.RankCircuits.Assembly
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.PF
open OAI.NumberTheory.Transcendence.Tensor
open Real (log exp)
open Filter Topology
variable {S:Scene} {K:Type} [Field K]
 [NumberField K] [OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Geometry]
namespace Atlas
variable (M:Atlas S) (x y z:Bag S K)
abbrev F (x:Bag S K):=M.V (cold K) 0 x
def germ (x:Bag S K):= ⨅ r:Factor,M.F (x.scale r)
lemma F_diff (r:Factor):
  ∃p:(cold K).Rep S 0,M.F (x.scale r)-M.F (y.scale r)≤
   (cold K).profile p x-(cold K).profile p y:=by
 obtain ⟨p,hp⟩:=M.diff .base (x.scale r) (y.scale r)
 have h:0=(0:ℝ)/r.val:=by simp
 rw [Air.zoom_eq _ .base _ _ h,Air.zoom_eq _ .base _ _ h] at hp
 exact ⟨_,hp⟩
lemma germ_le (r):M.germ x≤M.F (x.scale r):=by
 apply ciInf_le _ r
 obtain ⟨b,hb⟩:=Air.bounded x .base
 refine ⟨-b,?_⟩
 rintro _ ⟨t,rfl⟩
 obtain ⟨p,hp⟩:=M.F_diff 0 x t
 change M.V _ _ 0-_≤_ at hp
 rw [M.V_zero .base,map_zero] at hp
 linarith only [hp,(abs_le.mp (hb p)).1,(abs_le.mp (hb p)).2]
lemma germ_diff {b:ℝ} (h: ∀p:(cold K).Rep S 0,
  (cold K).profile p x-(cold K).profile p y≤b):
  M.germ x-M.germ y≤b:=by
 rw [sub_le_comm]
 apply le_ciInf
 intro r
 obtain ⟨p,hp⟩:=M.F_diff x y r
 linarith only [hp,M.germ_le x r,h p]
lemma F_mono {r r' s s' :Factor} (hr:r≤r') (hs:s≤ s'):
  M.F (x.scale r+y.scale s)≤M.F (x.scale r'+y.scale s'):=by
 obtain ⟨p,hp⟩:=M.diff .base (x.scale r+y.scale s) (x.scale r'+y.scale s')
 rw [map_add,map_add] at hp
 exact sub_nonpos.mp (hp.trans (sub_nonpos.mpr (add_le_add
  (ray_mono x hr p) (ray_mono y hs p))))
lemma mixed {I:Type*} {l:Filter I} {r s:I→Factor}
   (hr:Tendsto (fun i=>(r i).val) l (𝓝 0))
   (hs:Tendsto (fun i=>(s i).val) l (𝓝 0)):
   Tendsto (fun i=>M.F (x.scale (r i)+y.scale (s i))) l (𝓝 (M.germ (x+y))):=by
 apply tendsto_order.mpr
 constructor
 · intro b hb
   apply Eventually.of_forall
   intro i
   have h:=M.germ_le (x+y) (min (r i) (s i))
   rw [Bag.scale_add] at h
   exact hb.trans_le (h.trans (M.F_mono x y (min_le_left ..) (min_le_right ..)))
 intro b hb
 obtain ⟨t,ht⟩:=exists_lt_of_ciInf_lt hb
 rw [Bag.scale_add] at ht
 filter_upwards [hr.eventually (ge_mem_nhds t.pos),hs.eventually (ge_mem_nhds t.pos)] with i h k
 exact ht.trans_le' (M.F_mono x y h k)
omit [OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Geometry] in
private lemma drip:Tendsto (fun t:Factor=>t.val) atBot (𝓝 0):=by
 refine tendsto_order.mpr ⟨fun _ h=> .of_forall fun t=>h.trans t.pos,fun b hb=> ?_⟩
 exact eventually_lt_atBot (⟨b,hb⟩:Factor)
lemma germ_scale (r:Factor):M.germ (x+y.scale r)=M.germ (x+y):=by
 have d:Tendsto (fun t:Factor=>(t.prod r).val) atBot (𝓝 0):=by
  simpa using! drip.mul_const r.val
 refine tendsto_nhds_unique (M.mixed _ _ drip drip) ?_
 simpa only [Bag.scale_prod] using M.mixed x y drip d
end Atlas
def Bag.returned (w:Place K) (x:Bag S K):=x.pay (compRate w 1)
abbrev Sky (S:Scene) (K:Type) [Field K] [NumberField K]:=
 ∀w:Place K,(warm w).Rep S 1
def report (p:Sky S K) (w:Place K):Bag S K →+ ℝ:=
 (warm w).profile (p w)
namespace Atlas
variable (M:Atlas S) (x y z:Bag S K)
lemma warm_compare:
   ∃C, ∀(w:Place K) (t u:Factor),u.val= t.val*t.val→ ∀z,
    ∃p:(warm w).Rep S 1,
     M.V (warm w) u.val (x.scale t+y.scale u)-
     (M.F (x.scale t+(Bag.returned w z).scale u)+C*t.val)
     ≤(warm w).profile p y-(warm w).profile p z:=by
 obtain ⟨C,hC⟩:=Air.pay_bound x .base
 refine ⟨C,fun w t u e z=> ?_⟩
 have hv:=Valid.place w u.pos
 obtain ⟨p,hp⟩:=M.diff hv (x.scale t+y.scale u) (x.scale t+z.scale u)
 have eu:1=u.val/u.val:=by exact (div_self u.pos.ne').symm
 rw [map_add,map_add,add_sub_add_left_eq_sub,Air.zoom_eq _ hv p u eu,
   Air.zoom_eq _ hv p u eu] at hp
 refine ⟨_,(sub_le_sub le_rfl ?_).trans hp⟩
 apply (M.upper u.pos _ w).trans
 have hz:compRate w 1=compRate w u.val/u.val:=by
   cases w;exact eu;simp [compRate]
 let d:=compRate w u.val/t.val
 rw [Bag.pay_add,Bag.scale_pay x t (rfl:d=_),Bag.scale_pay z u hz]
 let z' :=(z.returned w).scale u
 obtain ⟨q,hq⟩:=M.diff .base ((x.pay d).scale t+z') (x.scale t+z')
 have et:0=0/t.val:=by simp
 rw [map_add,map_add,add_sub_add_right_eq_sub,Air.zoom_eq _ .base q t et,
   Air.zoom_eq _ .base q t et] at hq
 refine sub_le_iff_le_add'.mp (hq.trans (sub_le_iff_le_add'.mpr (hC _ d _ t.pos.le ?_)))
 dsimp [d]
 cases w<;> simp only [compRate,id]
 · rw [e,mul_div_cancel_right₀ _ t.pos.ne']
 · rw [zero_div];exact t.pos.le
lemma germ_warm (s:Finset (FinPlace K)) (z:Place K→Bag S K) {b:ℝ}
  (h: ∀p:Sky S K, ∑w∈ spots s,(report p w y-report p w (z w))≤b):
  ∑w∈ spots s,(M.germ (x+y)-M.germ (x+(z w).returned w))≤b:=by
 obtain ⟨C,hC⟩:=M.warm_compare x y
 have d:Tendsto (fun t:Factor=>(t.prod t).val) atBot (𝓝 0):=by
  simpa using! drip.mul drip
 have l (w):=(M.mixed x y drip d).sub
  ((M.mixed x ((z w).returned w) drip d).add (drip.const_mul C))
 simp only [mul_zero,add_zero] at l
 refine le_of_tendsto' (tendsto_finsetSum (spots s) (fun w _=>l w)) ?_
 intro t
 choose p hp using fun w=>hC w t (t.prod t) rfl (z w)
 refine le_trans ?_ ((Finset.sum_le_sum (fun w _=>hp w)).trans (h p))
 rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib]
 exact sub_le_sub (M.product (t.prod t).pos _ s) le_rfl
end Atlas
end OAI.NumberTheory.RankCircuits.PF
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
section
variable {k₀:StationField} {p:Nat.Primes} {n:ℕ} {b:ℝ}
namespace Atlas
variable (A:Atlas k₀ p n b)
open Classical
set_option synthInstance.maxSize 2048 in
def altitude (s:Stamp) (c:A.Chip):ℝ:=
 if c.Lit s then (c.freq s)⁻¹ else 0
set_option synthInstance.maxSize 2048 in
lemma altitude_clip {s:Stamp} (e:s.b≤b):
  s.toBand.mu-A.measure.eval (A.altitude s)∈ Set.Icc 0 (2*(A.g.err/s.a)):=by
 let f (i):=(rho p (A.g.lap s.toBand i)*(A.g.cell i).b)⁻¹
 have t:A.altitude s=(fun c=>if A.Fog s.a s.b c then f c.i else 0):=by
  funext c;rw [altitude,Chip.fog_lit]
  split
  · rw [Chip.freq,Chip.slot_lap ‹_› e]
  · rfl
 rw [t,A.fog_sum s.toBand f]
 convert A.g.clip_mu (Chip.slim _ s) using 3
 rename_i i _
 dsimp [f]
 field_simp [(A.g.cell i).pos'.ne']
end Atlas
end
namespace Params
variable [PrismAPI] (z:Params) {p:HPrime}
open NSA.Pin21
set_option synthInstance.maxSize 2048 in
private abbrev chip105 (z:Params) (p:HPrime):=
 extend (extend (extend (extend (extend start z.k constV) p constV) z.n constV) z.bar constV)
  z.maps (a:=fun t=>∀ p:Nat.Primes,Atlas t.1.1.1.2 p t.1.2 t.2)
  ⟨fun g=>NSA.Transfer.Prog.rep_readType _ _ _ _ (NSA.Transfer.Prog.models_push _ _ _ _ _ _ _
    (NSA.Transfer.Prog.models_push _ _ _ _ _ _ _
    (NSA.Transfer.Prog.models_push _ _ _ _ _ _ _ NSA.Transfer.Prog.models_empty g.1.1.1.2) g.1.2) g.2)⟩
private abbrev ac105 (s:Slot) (c:z.Cell p):=
 extend (extend (chip105 z p) s constV) c
  (a:=fun t=>(t.1.2 t.1.1.1.1.2).Chip)
  ⟨fun g=>NSA.Transfer.Prog.rep_readType _ _ _ _ ((chip105 z p).sound g.1)⟩
def altitude (s:Slot) (c:z.Cell p):fixed ℝ:=
 (Image.mk (C:=z.ac105 s c) (I:=fixed ℝ) (fun _=>ℝ) constV).pick
  (fun t=>(t.1.1.2 t.1.1.1.1.1.2).altitude t.1.2 t.2)
variable {s:Slot}
open Transfer Transfer.Prog ShelfModel
section
universe u5 v5
variable {j:Stage} {G:Type u5} {A:G→Type v5} {I:NSA.Obj.{v5}} {e:Prog.Env G}
 {s:Sample→G} {y:∀i,A (s i)} {x:I} {f:∀t,A t}
private abbrev p105:=@models_push j G A I e x s y
private abbrev r105 {h:Prog.Fits G A f e I}:=@rep_read j G A f e I h s
end
omit [PrismAPI] in
private lemma native105 {j:Stage} {I:NSA.Obj.{0}} {T:Sample→Type}
  (i:Rep j I T) (f:I→fixed ℝ) (F:∀t,T t→ℝ)
  (h:∀ (k:I) (r:Reidx j) (x:∀t,T (r t)),Rep r.stage k x→Rep r.stage (f k) (fun t=>F (r t) (x t))):
  Native f:=by
 obtain ⟨a,y⟩:=(rep_arr i (rep_std j ℝ)).exists_represented F
 refine ⟨a,fun k=>?_⟩
 obtain ⟨r,x,g⟩:=i.exists_rep k
 exact ((h k r x g).eq_iff (rep_ieval (i.reidx r) (rep_std _ ℝ) (y.reidx r) g)).mpr
  (Filter.Eventually.of_forall fun _=>rfl)
set_option maxHeartbeats 1300000 in
set_option synthInstance.maxSize 2048 in
lemma altitude_mass (hs:z.Live s):
  (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq z.G.v (heval (z.cloud p) (z.altitude s)) ((s.a⁻¹-s.b⁻¹))):=by
 obtain ⟨l,r⟩:let d:=s.a⁻¹-s.b⁻¹-heval (z.cloud p) (z.altitude s)
    0≤d∧d≤2*(z.dust p/s.a):=by
  have e:s.b≤z.bar:=by
   apply le_of_not_gt
   intro k
   apply z.gaps_d.2
   have two:z.d.Mod 2:=z.d.mod_std 2
   refine Grow.trans (Grow.of_abs_le ?_) (two.mul hs.mod.1)
   rw [abs_of_pos z.gaps.2.2.1]
   exact (k.le.trans s.b_le).trans (le_abs_self _)
  obtain ⟨j,W,g⟩:=(extend (chip105 z p) s constV).ok
  have m:=(chip105 z p).sound g.1
  have x:Rep j (z.chip p) _:=rep_readType _ _ _ _ m
  have c:Rep j (z.cloud p) _:=r105 m
  have i:=Lift.rep_map Stamp.toBand g.2
  have u:=Lift.rep_map Band.a i
  have v:=Lift.rep_map Band.b i
  have w:=(rep_truth (Lift.rep_map₂ (fun x y:ℝ=>x≤y) v g.1.1.2)).mp e
  have d:Rep j (z.dust p) _:=r105 (p105 (p105 (p105 (p105 (p105 models_empty
   g.1.1.1.1.2) g.1.1.1.1.1.2) g.1.1.1.2) g.1.1.2) g.1.2)
  have a:=rep_heval x c (z.altitude s) (fun t=>((W t).1.2 (W t).1.1.1.1.2).altitude (W t).2)
   (fun k r y h=>r105 (p105 (p105 (m.reidx r) (g.2.reidx r)) h))
  have b:=Lift.rep_map₂ (fun x y:ℝ=>x-y)
   (Lift.rep_map₂ (fun x y:ℝ=>x-y) (Lift.rep_map Inv.inv u) (Lift.rep_map Inv.inv v)) a
  have k:=Lift.rep_map₂ (fun x y:ℝ=>x*y) (rep_std j (2:ℝ))
   (Lift.rep_map₂ (fun x y:ℝ=>x/y) d u)
  exact (tr_and _ _ _ _ (rep_truth (Lift.rep_map₂ (fun x y:ℝ=>x≤y) (rep_std j (0:ℝ)) b))
   (rep_truth (Lift.rep_map₂ (fun x y:ℝ=>x≤y) b k))).mpr
   (w.mono fun i y=>((W i).1.2 (W i).1.1.1.1.2).altitude_clip y)
 have fine:=z.dust_fine p
 have t:z.G.Tiny (z.dust p):=by
  refine Grow.trans_much (Grow.of_abs_le ?_) (WdB105.dockTick z)
  rw [abs_of_pos fine.1,one_div]
  exact (fine.2.1.trans fine.2.2).trans (le_abs_self _)
 have two:z.G.Mod 2:=z.G.mod_std 2
 have j:z.G.Tiny (2*(z.dust p/s.a)):=by
  rw [div_eq_mul_inv,mul_comm 2]
  exact (t.mul_mod (hs.mod.2.1.mono (WdB105.dockScale z))).mul_mod two
 apply AlmostEq.symm
 refine Grow.trans_much (Grow.of_abs_le ?_) j
 rw [abs_of_nonneg l]
 exact r.trans (le_abs_self _)
set_option maxHeartbeats 2050000 in
set_option synthInstance.maxSize 2048 in
lemma altitude_total (hp:z.Has p) (hs:z.Live s)
   {d:(fixed Real)} (md:z.G.Mod d) (f:z.Cell p→(fixed Real)) (hf:Native f)
   (on: ∀c:z.Cell p,c.Lit s→(OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq z.G.v (f c) (d/c.pitch s)))
   (off: ∀c:z.Cell p, ¬c.Lit s→(OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq z.G.v (f c) 0)):
   (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq z.G.v (heval (z.cloud p) f) (d*(s.a⁻¹-s.b⁻¹))):=by
 letI:=z.mod_cloud hp
 obtain ⟨j,W,g⟩:=(extend (extend (chip105 z p) s constV) d constV).ok
 have m:=(chip105 z p).sound g.1.1
 have x:Rep j (z.chip p) _:=rep_readType _ _ _ _ m
 let F t:=((W t).1.1.2 (W t).1.1.1.1.1.2).altitude (W t).1.2
 have n:=native105 x (z.altitude s) F
   (fun k r y h=>r105 (p105 (p105 (m.reidx r) (g.1.2.reidx r)) h))
 have v:=native105 x (fun c=>d*z.altitude s c) (fun t i=>(W t).2*F t i)
   (fun k r y h=>Lift.rep_map₂ (fun a b:ℝ=>a*b) (g.2.reidx r)
     (show Rep r.stage (z.altitude s k) _ from r105 (p105 (p105 (m.reidx r) (g.1.2.reidx r)) h)))
 have w:AlmostEq z.G.v (d*heval (z.cloud p) (z.altitude s)) (d*(s.a⁻¹-s.b⁻¹)):=by
   unfold AlmostEq
   rw [←mul_sub,mul_comm]
   exact Much.mul_bounded (z.altitude_mass (p:=p) hs) md
 refine AlmostEq.trans ?_ w
 rw [←eval_mulNative (z.cloud p) d n]
 refine eval_aeqNative (s:=z.G.v) (z.cloud p) (z.G.mod_mass (z.cloud p)) hf v ?_
 intro (c:z.Cell p) _
 obtain ⟨r,y,h⟩:=x.exists_rep c
 have a:Rep _ (z.altitude s c) _:=r105 (p105 (p105 (m.reidx r) (g.1.2.reidx r)) h)
 have l:Tr _ (c.Lit s) _:=tr_readProp _ _ _ _ (p105 (p105 (m.reidx r) h) (g.1.2.reidx r))
 by_cases hc:c.Lit s
 · have b:Rep _ (c.pitch s) _:=r105 (p105 (p105 (m.reidx r) h) (g.1.2.reidx r))
   have e:z.altitude s c=(c.pitch s)⁻¹:=
     (a.eq_iff (Lift.rep_map Inv.inv b)).mpr ((l.mp hc).mono fun i k=>if_pos k)
   rw [e,←div_eq_mul_inv]
   exact on c hc
 · have e:z.altitude s c=0:=
     (a.eq_iff (rep_std _ (0:ℝ))).mpr (((tr_not _ _ l).mp hc).mono fun i k=>if_neg k)
   rw [e,mul_zero]
   exact off c hc
end Params
end OAI.NumberTheory.RankCircuits.Square
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth Square Curve Bundle HX HX.Obj
open scoped Square.CastFees
open Pas Igneous Igneous.Freeze
namespace Prism.Rotor
namespace Valid
variable {z:Archive} (k:SQ.Fixture z.main)
variable {s:Slot} {m:(fixed Nat)} {D:Rotor z.Spect m}
variable (hs:s.Mod z.main.u) (h:D.Valid s.t)
include hs h
lemma voucher_sorted (r):
  k.Voucher s (D.sorted z s r) 0:=by
 have l:z.main.Live s:=z.main.live hs
 refine ⟨le_rfl,(h.sorted_box l r).mono (by linarith only [h.a]), ?_,
  by
   have u:0≤k.tax s:=mul_nonneg (zero_le_one.trans k.K_bounds.1) s.self_pos.le
   refine AlmostLE.trans (AlmostLE.of_le ?_) (h.sorted_lower k hs r)
   unfold SQ.Fixture.debit
   linarith only [u]⟩
 rw [h.sorted_eq]
 exact ((z.main.rampX_unruffled l).scale _ _).plus
  (z.hawser.striped_unruffled l ((z.hawser.cold_covers l).stripe (h.ink r)))
lemma voucher_plain (w:D.Sized):
  k.Voucher s (D.plain z s) D.bill:=by
 have l:z.main.Live s:=z.main.live hs
 refine ⟨h.bill_pos.le,(h.plain_box l).mono (by linarith only [h.a]), ?_,
  by
   have u:0≤k.tax s:=mul_nonneg (zero_le_one.trans k.K_bounds.1) s.self_pos.le
   refine AlmostLE.trans (AlmostLE.of_le ?_) (h.plain_lower k hs w)
   unfold SQ.Fixture.debit
   linarith only [u]⟩
 exact (h.voucher_sorted k hs _).unruffled.move l
  (h.readyEncode w).cheap _ (h.pulse w l)
lemma voucher_gate [PlaceAPI] [Keeps z] (w:D.Sized) (T:Torch z):
  k.Voucher s (D.gate T s) D.bill:=by
 have l:z.main.Live s:=z.main.live hs
 exact ⟨h.bill_pos.le,(h.gate_box l T).mono (by linarith only [h.a]),
  (h.voucher_plain k hs w).unruffled.move l
   (by
    have u:=z.main.priceB_le (T.pivot_ok (-D.k))
    rw [T.pivot_ht] at u
    unfold Square.Params.CheapB
    rw [le_antisymm u (z.main.priceB_nonneg _)]
    exact z.main.d.mod_zero)
   _ (T.yaw_hom l _),
  h.gate_lower k hs w T⟩
end Valid
end Prism.Rotor
end OAI.NumberTheory.RankCircuits
end
end
noncomputable section
section
namespace OAI.NumberTheory.RankCircuits.Assembly
open NSA Growth HX HX.Obj Square Igneous Freeze VF
variable [PlaceAPI] {z:Archive}
open ScaleSeq St SQ Collision Prism
variable {ε:(fixed Real)} (d:Recipe) (q:Strip)
namespace Cab
variable (F:Cab z) (r:Strut ε)
variable (G:Gear z.rankR)
def fuel (G:Gear z.rankR):=
 2*overhead z+2*coarseK z.E+G.m/2*(10*cushion G)
lemma fuel_nonneg:0≤ fuel G:=by
 (have:=(over_bounds z).1;have:=coarseK_pos z.E;have:=G.hm;have:=one_cushion G;try simp only [fuel] at*; nlinarith)
include r
set_option synthInstance.maxSize 2048 in
lemma brake (rk:d.rank= true) (m:z.main.G.Mod ((q.grip ε)))
  (B:((z.main.X (q.slot ε))).Flag) (b:B.Fits deskScale):
  Capped (((((z.torque.body (q.slot ε) 0)).dg ((F.land (Slot.mu (q.slot ε)) (Param.y 0)))+((z.torque.body (q.slot ε) 0)).dg B)-
    (((z.torque.body (q.slot ε) 0)).dg (clasp m ((F.land (Slot.mu (q.slot ε)) (Param.y 0))) (((F.brace d q ε)).symm.move B))+
     ((z.torque.body (q.slot ε) 0)).dg (clasp m B (((F.brace d q ε)).move ((F.land (Slot.mu (q.slot ε)) (Param.y 0)))))))/(z.main.G.res (Slot.mu (q.slot ε)))/((z.main.G.res ε))^2)
   (2*coarseK z.E*q.loss d):=by
 apply q.charge_grip r.1 d (by linarith [coarseK_pos z.E]) (brace_pole d q F r rk)
 have dh:deskScale≤z.torque.roof.h:=(QS_strictMono.monotone
  (by decide:30000≤40000000+1)).trans (f_h z)
 have hg:z.torque.roof.h≤z.main.G:=z.torque.roof.gaps.2.2.le
 have am:deskScale.Mod amplitude:=Scale.Mod.mono (show (QS 1100).Mod (Q 1100) from (QS_cmp _).2)
  (QS_strictMono.monotone (by decide:1100≤30000))
 have slide {a b c:z.main.G.R}
   (h:OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (z.main.G.res z.torque.roof.h.v) (a) (b+c)):
   OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (z.main.G.res deskScale.v) (a-b) (c):=by
  have g:Grow (z.main.G.res z.torque.roof.h.v) (z.main.G.res deskScale.v) 1:=
   ((Foam.Matches.of_res _ _ (Scale.le_def.mp (dh.trans hg))).iff_grow
    (Foam.Matches.one _) (Foam.Matches.of_res _ _ (Scale.le_def.mp hg)) (fun l=>l (Grow.refl _))).mpr
    (Scale.le_def.mp dh)
  change AlmostLE _ _ _ at h ⊢
  unfold AlmostLE at h ⊢
  rw [sub_sub]
  exact fun l=>h (Grow.change l g)
 exact slide ((z.torque.body (q.slot ε) 0).dg_exchange_iso (z.torque.body (q.slot ε) 0)
  ((F.land_box ..).fits (am.mono dh)) (b.up dh) (F.brace d q ε) (q.grip_pos r.1) ((q.grip_mod r.1).mono dh))
set_option synthInstance.maxSize 2048 in
lemma brake_near (R:((z.main.X (q.slot ε))).Flag)
   (n:OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) ((R.nd (F.resting d q ε none)).val) (ε)):
   OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (R.nd (((F.ghost d q ε none)).move ((F.land (Slot.mu (q.slot ε)) (Param.y 0))))) ((z.main.G.res ε)):=by
 let L:=F.lamp (q.slot ε) (std (Param.y 0))
 change OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) ((R.nd (((F.ghost d q ε none)).move L)).val) (ε) at n
 have l:gS.Tiny (((F.land (Slot.mu (q.slot ε)) (Param.y 0))).nd L).val:=F.land_lamp (Slot.good37 (Pace.site q r.1) (QS_strictMono.monotone (by decide:30000≤1000000))) _
 have t:=R.nd_triangle (((F.ghost d q ε none)).move L) (((F.ghost d q ε none)).move ((F.land (Slot.mu (q.slot ε)) (Param.y 0))))
 rw [Iso.nd_move,L.nd_comm] at t
 have m:z.main.G.Mod ε:=Grow.weaken r.1.2.1.grow
 have u:Grow gS.v 1 ε:=by
   simpa only [inv_mul_cancel₀ r.1.1.ne',one_mul] using Grow.mul r.1.eps.2.2 (Grow.refl ε)
 have v:¬z.main.G.Tiny ε:=fun h=>h (u.change (Scale.le_def.mp (gS_G z)))
 apply Grow.trans_much (Grow.of_abs_le ((abs_of_nonneg (R.nd_nonneg _)).le.trans (t.trans (le_abs_self _))))
 apply Much.add
 · exact ((Foam.Matches.of_val _ _).iff_much (Foam.Matches.of_res _ _ m) (Foam.Matches.ofNat _ 2) v).mpr n
 exact ((Foam.Matches.of_val _ _).iff_much (Foam.Matches.of_res _ _ m)
   (Foam.Matches.ofNat _ 2) v).mpr fun h=>l (u.trans (Grow.weaken h))
variable [Passage] [PassagePlus]
set_option synthInstance.maxSize 2048 in
lemma marked (rk:d.rank= true) (f:F.Flight ε)
  (h:F.Hoard G G.v ε) (h₀:F.Hoard G 0 ε)
  (R B:((z.main.X (q.slot ε))).Flag) (b:B.Fits deskScale) (n:B.Nudged R ((q.grip ε)))
  (near:OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) ((R.nd (F.resting d q ε none)).val) (ε)):
  ∃A,A.Nudged R (((q.grip ε))+((q.grip ε)))∧
   Capped (F.score d q G ε none A B)
    (-(G.g*(q.hor/q.vol))+fuel G*q.loss d):=by
 have m:=(q.grip_mod r.1).mono ((QS_strictMono.monotone (by decide:30000≤1000000)).trans (gS_G z))
 refine ⟨clasp m B (((F.brace d q ε)).move ((F.land (Slot.mu (q.slot ε)) (Param.y 0)))),
  (clasp_nudge (q.grip_pos r.1).le m _ _).trans n, ?_⟩
 have u:=unmarked q d f h h₀ _ (clasp_nudge (q.grip_pos r.1).le m _ (((F.brace d q ε)).symm.move B))
 have x:=brake d q F r rk m B b
 have ep:=(denomination (z:=z) r.1 q).2.1
 have kp:0<z.main.G.res ((q.grip ε)):=by
  apply (div_pos_iff_of_pos_right ep).mp
  rw [q.grip_ratio r.1]
  exact (cast_lt ..).mpr (by linarith [q.store_pos])
 have c:=(clasp_reserve q d ((F.brace d q ε)) ((F.ghost d q ε none)) m (one_cushion G) ep kp
  (q.grip_store r.1) ((F.lamp (q.slot ε) (std (G.east 0)))) ((F.land (Slot.mu (q.slot ε)) (Param.y 0))) ((F.move (q.slot ε) ε (std (G.east 0)))) B R (brace_y d q F r G) (brace_s d q F r G)
  (f.swept q G).step n (brake_near d q F r R near)).scale (b:=G.m/2) (by linarith [G.hm])
 rw [score,ending,ite_eq_left rk]
 change Capped (tally G ε (((F.ghost d q ε none)).move ((F.lamp (q.slot ε) (std (G.east 0))))) (((F.ghost d q ε none)).move ((F.move (q.slot ε) ε (std (G.east 0))))) _ _) _
 refine ((u.add x).add c).settle (AlmostLE.of_le <| le_of_eq ?_)
  (le_of_eq (by unfold fuel;ring))
 rw [show (EmbedStd.up (G.m/2):z.main.G.R)=(z.main.G.ofReal) G.m/2 by
  change (z.main.G.ofReal) _=_;rw [cast_div,cast_ofNat]]
 unfold tally rating Setup.energy
 ring
end Cab
end OAI.NumberTheory.RankCircuits.Assembly
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.PF
open OAI.NumberTheory.Transcendence.Tensor
open Real (log exp)
open Filter Topology
variable {S:Scene} {K:Type} [Field K]
 [NumberField K]
structure Moment (S:Scene) (K:Type) [Field K] [NumberField K] where
 H:Bag S K →+ ℝ
 scale (x:Bag S K) (r:Factor):H (x.scale r)=H x
 diff (x y:Bag S K) {b:ℝ}
  (h: ∀p:(cold K).Rep S 0,(cold K).profile p x-(cold K).profile p y≤b):
  H x-H y≤b
 compare (s:Finset (FinPlace K)) (y:Bag S K) (z:Place K→Bag S K) {b:ℝ}
  (h: ∀p:Sky S K, ∑w∈ spots s,(report p w y-report p w (z w))≤b):
  ∑w∈ spots s,(H y-H ((z w).returned w))≤b
namespace Atlas
variable [OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Geometry] (M:Atlas S)
def changeBy (y x:Bag S K):=M.germ (x+y)-M.germ x
lemma bounded_change (y:Bag S K):Mean.Bounded (M.changeBy y):=by
 obtain ⟨b,hb⟩:=Air.bounded y .base
 refine ⟨b,fun x=>abs_sub_le_iff.mpr
  ⟨M.germ_diff _ _ (fun p=> ?_),M.germ_diff _ _ (fun p=> ?_)⟩⟩
  <;>rw [map_add]<;>linarith only [(abs_le.mp (hb p)).1,(abs_le.mp (hb p)).2]
include M in
lemma moment:Nonempty (Moment S K):=by
 obtain ⟨E,hE⟩:=Mean.invariant (I:=Bag S K)
 let H:Bag S K →+ ℝ:={
   toFun y:=E.avg (M.changeBy y)
   map_zero' :=by
    rw [show M.changeBy (0:Bag S K)= fun _=>0 from funext fun x=>by simp [changeBy],E.const]
   map_add' :=by
    intro y z
    rw [←hE _ (M.bounded_change z) y,←E.add]
    congr 1
    funext x
    simp only [changeBy,←add_assoc];ring }
 refine ⟨H, ?_, ?_, ?_⟩
 · intro x r
   exact congrArg E.avg (funext fun y=>by rw [changeBy,changeBy,M.germ_scale])
 · intro x y b h
   change E.avg _-E.avg _≤_
   rw [←E.sub]
   refine E.le_const ((M.bounded_change x).sub (M.bounded_change y)) (fun z=> ?_)
   rw [changeBy,changeBy,sub_sub_sub_cancel_right]
   refine M.germ_diff _ _ fun p=> ?_
   rw [map_add,map_add,add_sub_add_left_eq_sub]
   exact h p
 · intro s y z b h
   simp only [H,AddMonoidHom.coe_mk,ZeroHom.coe_mk,←E.sub]
   rw [←E.sum]
   refine E.le_const (Mean.Bounded.sum (fun _ _=>(M.bounded_change _).sub (M.bounded_change _)))
    (fun x=> ?_)
   simpa only [changeBy,sub_sub_sub_cancel_right] using M.germ_warm x y s z h
end Atlas
namespace Moment
variable (m:Moment S K)
lemma base_mean:
  ∃E:Mean ((cold K).Rep S 0),
    ∀x,E.avg (fun p=>(cold K).profile p x)= m.H x:=by
 let val (x:Bag S K) p:=(cold K).profile (S:=S) (c:=0) p x
 let test x y p:=val x p-val y p-(m.H x-m.H y)
 obtain ⟨E,hE⟩:=Mean.exists_by_tests (fun f=> ∃x y,f= test x y)
  ⟨0,0,by ext;simp [test]⟩
  (by
    rintro _ _ ⟨x,y,rfl⟩ ⟨u,v,rfl⟩
    refine ⟨x+u,y+v,?_⟩
    funext p
    simp only [test,val,map_add,Pi.add_apply];ring)
  (by
    rintro _ ⟨x,y,rfl⟩ b hb
    linarith [m.diff x y (fun p=>sub_le_iff_le_add.mp (hb p))])
 have h x y:m.H x-m.H y≤E.avg (val x)-E.avg (val y):=by
  have hv (x):Mean.Bounded (val x):=Air.bounded x .base
  have g:=hE _ ⟨x,y,rfl⟩ (((hv x).sub (hv y)).sub (.const _))
  unfold test at g
  rwa [E.sub,E.sub,E.const,sub_nonneg] at g
 refine ⟨E,fun x=> ?_⟩
 have a:=h 0 x
 have b:=h x 0
 simp only [val,map_zero,E.const] at a b
 linarith
def test (s:Finset (FinPlace K)) (y:Bag S K) (z:Place K→Bag S K)
  (p:Sky S K):=
 ∑w∈ spots s,((report p w y-report p w (z w))-
  (m.H y-m.H ((z w).returned w)))
lemma test_mono {s t:Finset (FinPlace K)} (h:s⊆ t) (y:Bag S K) (z:Place K→Bag S K):
   ∃z',m.test s y z= m.test t y z' :=by
 classical
 refine ⟨fun w=>if w∈ spots s then z w else y, ?_⟩
 have hs:spots s⊆ spots t:=by
   rintro (_|v)
   · simp
   · simp only [spots_fin];exact (h ·)
 funext p
 simp only [test]
 refine Eq.trans ?_ (Finset.sum_subset hs ?_)
 · exact Finset.sum_congr rfl fun w hw=>by rw [ite_eq_left hw]
 · intro w _ hw
   rw [ite_eq_right hw]
   cases w
   · simp at hw
   · simp [Bag.returned,compRate,Bag.zero_pay]
lemma test_sup (s y z) (b:ℝ) (h: ∀p,m.test s y z p≤b):0≤b:=by
 simp only [test] at h
 have e:=m.compare s y z (fun p=>sub_le_iff_le_add.mp (by
  rw [←Finset.sum_sub_distrib];exact h p))
 linarith
lemma test_bounded (s y z):Mean.Bounded (m.test s y z):=by
 have h (w:Place K) x:Mean.Bounded (fun p:Sky S K=>report p w x):=
  (Air.bounded x (.place w zero_lt_one)).comp (fun p:Sky S K=>p w)
 unfold test
 exact Mean.Bounded.sum fun w _=>((h w _).sub (h w _)).sub (.const _)
lemma sky_nonneg: ∃E:Mean (Sky S K), ∀s y z,0≤E.avg (m.test s y z):=by
 classical
 obtain ⟨E,hE⟩:=Mean.exists_by_tests (fun f=> ∃s y z,f= m.test s y z)
  ⟨∅,0,fun _=>0,by funext;simp [test,Bag.returned,Bag.pay_empty]⟩
  (by
    rintro _ _ ⟨s,y,z,rfl⟩ ⟨t,u,v,rfl⟩
    obtain ⟨z',hz⟩:=m.test_mono (show s⊆ s∪t from Finset.subset_union_left) y z
    obtain ⟨v',hv⟩:=m.test_mono (show t⊆ s∪t from Finset.subset_union_right) u v
    rw [hz,hv]
    refine ⟨s∪t,y+u,z'+v',?_⟩
    funext p
    simp only [test,Pi.add_apply,map_add,Bag.returned,Bag.pay_add,←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _=>by ring)
  (by rintro _ ⟨s,y,z,rfl⟩;exact m.test_sup s y z)
 exact ⟨E,fun s y z=>hE _ ⟨_,_,_,rfl⟩ (m.test_bounded s y z)⟩
def paid (E:Mean (Sky S K)) (w:Place K) (x:Bag S K):=
 E.avg (fun p=>report p w x)
lemma seek: ∃E:Mean (Sky S K),
   (∀w x,paid E w x≤ m.H (x.returned w))∧
   (∀y s,0≤ ∑w∈ spots s,(paid E w y-m.H y)):=by
 classical
 obtain ⟨E,hE⟩:=m.sky_nonneg
 refine ⟨E,fun w x=> ?_,fun y s=> ?_⟩
 · obtain ⟨s,hs⟩: ∃s,w∈ spots s:=by
    cases w
    case arch=>exact ⟨∅,by simp⟩
    case fin v=>exact ⟨{v},by simp⟩
   let z u:=if u=w then x else 0
   have h:m.test s 0 z= fun p=>m.H (x.returned w)-report p w x:=by
    funext p
    unfold test
    rw [Finset.sum_eq_single_of_mem w hs]
    · simp only [z,ite_true,map_zero];ring
    · intro u _ hu
      simp [z,hu,Bag.returned,Bag.pay_empty]
   have g:=hE s 0 z
   rwa [h,E.sub,E.const,sub_nonneg] at g
 · have g:=hE s y (fun _=>0)
   unfold test at g
   simp only [Bag.returned,Bag.pay_empty,map_zero,sub_zero] at g
   simpa only [paid,E.sum,E.sub,E.const] using g
include m in
lemma formula:Nonempty (Formula S K):=by
 obtain ⟨D,hD⟩:=m.base_mean
 obtain ⟨E,hE,pf⟩:=m.seek
 let W (w:Place K):=E.map (fun p=>p w)
 let M:Means S K:=⟨arch0 K,D,fun v=>W (.fin v),fun σ=>W (.arch σ)⟩
 have c u:M.c u= m.H {u}:=by
   rw [←hD]
   simp only [Air.profile_one]
   rfl
 have f u v:M.f u v= paid E (.fin v) {u}:=by
   simp only [paid,report,Air.profile_one]
   rfl
 have a u σ:M.a u σ= paid E (.arch σ) {u}:=by
   simp only [paid,report,Air.profile_one]
   rfl
 refine ⟨M,fun u v=> ?_,fun u σ=> ?_,fun u s=> ?_,fun u r hr=> ?_⟩
 · rw [f,c]
   simpa only [Bag.returned,compRate,Bag.zero_pay] using hE (.fin v) {u}
 · rw [a,c]
   simpa only [Bag.returned,compRate,Bag.pay,id_eq,Multiset.map_singleton] using hE (.arch σ) {u}
 · have h:=pf {u} s
   rw [sum_spots] at h
   simp only [Finset.sum_sub_distrib] at h
   simp only [f,c,a,Finset.sum_sub_distrib]
   linarith
 · rw [c,c]
   simpa only [Bag.scale,Multiset.map_singleton] using m.scale {u} ⟨r,hr⟩
end Moment
end OAI.NumberTheory.RankCircuits.PF
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
namespace Params
variable [PrismAPI] (z:Params) {p:HPrime}
variable {s:Slot} (hp:z.Has p) (hs:z.Live s)
omit [PrismAPI] in
set_option synthInstance.maxSize 2048 in
lemma runs_zero:z.runs 0=0:=by rw [runs,hnatCast_zero,zero_div]
omit [PrismAPI] in
set_option synthInstance.maxSize 2048 in
lemma runs_slot (s:Slot):(OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq z.G.v (z.runs (s.m z.n)) s.t):=by
 unfold runs
 rw [OAI_S2Pin.NumberTheory.RankCircuits.Growth.almostEq_eq]
 simpa only [ratioBill,hintCast_hnatCast] using WdB105.dockLoad z s
omit [PrismAPI] in
set_option synthInstance.maxSize 2048 in
lemma cast_fullBill (s) (p):
  (z.fullBill s p:(fixed Real))=
   ((z.sepBill s p:(fixed Int)):(fixed Real))+((z.ratioBill s:(fixed Int)):(fixed Real)):=by
 rw [fullBill,hintCast_add]
open NSA.Pin21 Transfer Transfer.Prog ShelfModel
private abbrev row105:=Σ t:(Σ _:(Σ _:(Σ _:(Σ _:Unit,StationField),Nat.Primes),ℕ),ℝ),
 ∀p:Nat.Primes,Atlas t.1.1.1.2 p t.1.2 t.2
private abbrev frm105 (t:row105):=t.2 t.1.1.1.2
section
variable {z} {j:Stage} {R:Sample→ row105} {S:Sample→Type} {C:∀i,(frm105 (R i)).Chip}
 {I:NSA.Obj.{0}} {X Y:z.Land p I} {U V:∀i,(frm105 (R i)).Land (S i)} {c:z.Cell p} {A:Sample→ℝ}
private abbrev cx105 (X Y:z.Land p I) (c:z.Cell p):=
 let e:=extend (chip105 z p) I constV
 let g:=extend e X (a:=fun t=>(frm105 t.1).Land t.2)
  ⟨fun x=>rep_readType _ _ _ _ (e.sound x)⟩
 let h:=extend g Y (a:=fun t=>(frm105 t.1.1).Land t.1.2)
  ⟨fun x=>rep_readType _ _ _ _ (e.sound x.1)⟩
 extend h c (a:=fun t=>(frm105 t.1.1.1).Chip)
  ⟨fun x=>rep_readType _ _ _ _ ((chip105 z p).sound x.1.1.1)⟩
set_option maxHeartbeats 1200000 in
private lemma den105 (h:(chip105 z p).valid j R) (b:Rep j I S)
  (x:Rep j X U) (y:Rep j Y V) (u:Rep j z.area A) (d:Rep j c C):
  Rep j (z.density X Y c) (fun i=>Atlas.len (U i) (V i) (C i)/(C i).cell.b/A i):=by
 have f:Rep j (Cell.freq (z:=z) (p:=p) c) _:=r105 (p105 ((chip105 z p).sound h) d)
 have e:=(cx105 X Y c).sound (s:=fun i=>⟨⟨⟨⟨R i,S i⟩,U i⟩,V i⟩,C i⟩) (j:=j) ⟨⟨⟨⟨h,b⟩,x⟩,y⟩,d⟩
 have a:Rep j ((Image.mk (C:=cx105 X Y c) (I:=fixed ℝ) (fun _=>ℝ) constV).pick
   (fun t=>Atlas.len t.1.1.2 t.1.2 t.2)) _:=r105 e
 exact pd (pd a f) u
end
set_option maxHeartbeats 1420000 in
private lemma nativeKL105 (K L:z.soil p):Native (z.density K L)∧Native (z.delta K L):=by
 obtain ⟨j,W,H⟩:=(extend (extend (chip105 z p) z.L constV) z.area constV).ok
 have g:=H.1
 have b:=(chip105 z p).sound g.1
 have I:Rep j (z.chip p) _:=rep_readType _ _ _ _ b
 have e:=(extend (chip105 z p) z.L constV).sound g
 have Y:Rep j (z.parcel p z.L) _:=rep_readType _ _ _ _ e
 obtain ⟨u,X,h⟩:=Y.exists_rep K
 obtain ⟨v,Z,k⟩:=(Y.reidx u).exists_rep L
 have m:=(g.2.reidx u).reidx v
 have l:=(I.reidx u).reidx v
 have y:=h.reidx v
 let E:=chip105 z p
 have n:=E.ext (E.ext g.1 u) v
 have o:=(H.2.reidx u).reidx v
 refine ⟨native105 l (z.density K L)
   (fun i c=>Atlas.len (X (v i)) (Z i) c/c.cell.b/(W (u (v i))).2) ?_,
   native105 l (z.delta K L)
   (fun i c=>Atlas.len (X (v i)) (Z i) c/c.cell.b/(W (u (v i))).2-
    Atlas.len (Z i) (X (v i)) c/c.cell.b/(W (u (v i))).2) ?_⟩
 · intro c r C t
   exact den105 (E.ext n r) (m.reidx r) (y.reidx r) (k.reidx r) (o.reidx r) t
 intro c r C t
 exact Lift.rep_map₂ (fun x y:ℝ=>x-y)
   (den105 (E.ext n r) (m.reidx r) (y.reidx r) (k.reidx r) (o.reidx r) t)
   (den105 (E.ext n r) (m.reidx r) (k.reidx r) (y.reidx r) (o.reidx r) t)
omit [PrismAPI] in
private lemma ell105 (s:Slot):s.ell=hlog (s.b/s.a):=by
 obtain ⟨j,W,h⟩:=exists_rep_hy s
 have m:=Lift.rep_map Stamp.toBand h
 exact ((Lift.rep_map Band.ell m).eq_iff (Lift.rep_map Real.log
  (Lift.rep_map₂ (fun x y:ℝ=>x/y) (Lift.rep_map Band.b m) (Lift.rep_map Band.a m)))).mpr
  (Filter.Eventually.of_forall fun _=>rfl)
private lemma invp105 {c:z.Cell p} (l:c.Lit s) (e:z.Live s):z.G.Mod (c.pitch s)⁻¹:=
 Scale.Mod.of_between (e.mod.2.1.mono (WdB105.dockScale z)) (inv_nonneg.mpr (c.pitch_pos s).le)
  (by simpa only [one_div] using one_div_le_one_div_of_le s.a_pos (l.pitch e).1.le)
include hs
set_option synthInstance.maxSize 2048 in
lemma density_gust {d:z.Pulse p} {h} (md:z.G.Mod h) (b:z.Beats d h)
  (a) (c:z.Cell p) (hc:c.Lit s):
  (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq z.G.v (z.density ((Params.Wind.blow (z.gust d) (z.berth s a))) (z.berth s a) c) (h*s.t)):=by
 rw [←z.delta_eq (z.gust_le ..),delta_gust,hc.panes]
 have mt:=hs.mod.2.2.mono (WdB105.dockScale z)
 exact AlmostEq.mul (b c) (z.runs_slot s) (AlmostEq.bounded (b c) md)
  (AlmostEq.bounded (z.runs_slot s) mt)
include hp
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1050000 in
lemma vol_gust {d:z.Pulse p} {h} (md:z.G.Mod h) (b:z.Beats d h) (a):
   (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq z.G.v (z.vol ((Params.Wind.blow (z.gust d) (z.berth s a))) (z.berth s a)) (h*s.mu)):=by
 rw [Slot.mu,ell105,←mul_assoc]
 have mt:=hs.mod.2.2.mono (WdB105.dockScale z)
 have u:s.b≤ s.a*p.num:=s.b_le.trans ((mul_le_mul_of_nonneg_right p.num_two_le s.a_pos.le).trans_eq (mul_comm ..))
 refine z.integrate_shade hp s.a_pos s.lt.le u (md.mul mt) _ (z.nativeKL105 _ _).1 ?_ ?_
 · intro c hc;exact z.density_gust hs md b a c (Cell.fog_lit.mp hc)
 · intro c hc
   rw [←z.delta_eq (z.gust_le ..),delta_gust,
    Cell.panes_off (Cell.fog_lit.not.mp hc),runs_zero,mul_zero]
   exact AlmostEq.refl _
set_option synthInstance.maxSize 2048 in
lemma debt_ballast {e} (md:z.G.Mod (z.load e)) (a):
   (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq z.G.v (z.debt ((Params.Wind.blow (z.ballast e) (z.berth (p:=p) s a))) (z.berth s a)) (z.fare p e*s.nu)):=by
 rw [Slot.nu, ←mul_assoc,debt_eval]
 have mf:z.G.Mod (z.fare p e):=by rw [fare_eq];exact md.mul (WdB105.dockLog z hp)
 have mt:=hs.mod.2.2.mono (WdB105.dockScale z)
 refine z.altitude_total hp hs (mf.mul mt) _ (z.nativeKL105 _ _).2 ?_ ?_
 · intro c hc
   rw [delta_ballast,hc.panes,div_eq_mul_inv,div_eq_mul_inv]
   exact AlmostEq.mul_right (AlmostEq.mul_left (z.runs_slot s) mf) (z.invp105 hc hs)
 · intro c hc
   rw [delta_ballast,Cell.panes_off hc,runs_zero,mul_zero,zero_div]
   exact AlmostEq.refl _
set_option synthInstance.maxSize 2048 in
lemma debt_sep:
   (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq z.G.v (z.debt (z.plain (p:=p) s) (z.berth s .sep)) (s.t*s.nu*z.k.diff p/2)):=by
 rw [show s.t*s.nu*z.k.diff p/2=
    (z.k.diff p/2*s.t^2)*(s.a⁻¹-s.b⁻¹) by rw [Slot.nu];ring,debt_eval]
 have md:z.G.Mod (z.k.diff p/2):=by
   have d:=z.k.diff_nonneg p
   exact Scale.Mod.of_between ((z.mod_diff p).mono (z.ur.le.trans z.rG.le))
    (div_nonneg d (by norm_num)) (div_le_self d (by norm_num))
 have mt:=hs.mod.2.2.mono (WdB105.dockScale z)
 refine z.altitude_total hp hs (md.mul (mt.pow 2)) _ (z.nativeKL105 _ _).2 ?_ ?_
 · intro c hc
   rw [delta_sep,hc.panes,div_eq_mul_inv _ (Cell.pitch ..),
    div_eq_mul_inv _ (Cell.pitch ..),sq,sq]
   have h:=z.runs_slot s
   have mh:=AlmostEq.bounded h mt
   exact AlmostEq.mul_right (AlmostEq.mul_left (AlmostEq.mul h h mh mh) md) (z.invp105 hc hs)
 · intro c hc
   rw [delta_sep,Cell.panes_off hc,runs_zero,sq,mul_zero,mul_zero,zero_div]
   exact AlmostEq.refl _
end Params
end OAI.NumberTheory.RankCircuits.Square
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA ScaleSeq Growth Square HX HX.Obj Igneous Freeze Assembly Pas VF Prism
set_option synthInstance.maxSize 2048 in
lemma HX.Obj.Flag.undo_scale {G:Scale} {κC:HX.Sig G} {C:HX G κC} {V:C.Obj} (F:V.Flag)
  {a:(fixed Real)} (ha:0<a) (n m):
  (F.scale a⁻¹ n).scale a m= F:=by
 apply HX.Obj.Flag.ext
 intro t
 rw [cut_scale ha,cut_scale (inv_pos.mpr ha),
  show t/a/a⁻¹=t by field_simp]
namespace Pas
open NSA.Pin21
set_option synthInstance.maxSize 2048 in
lemma Board.Striped.shrink {G:Scale} {κC:HX.Sig G} {C:HX G κC} {V:C.Obj}
  {S:NSA.Obj.{0}} [HIdx S] {b:Board S V}
  {f:Paint S} {F} (h:b.Striped f F) {a:(fixed Real)} (ha:0<a) (m):
  b.Striped (a•f) (F.scale a m):=by
 intro t
 rw [Flag.cut_scale ha,h]
 congr 2
 apply arr_ext
 intro i
 have h:(patch f (t/a) i=std true)↔(patch (a•f) t i=std true):=by
  rw [patch_eq,patch_eq,Arr.smul_apply,div_le_iff₀' ha]
 generalize patch f (t/a) i=u,patch (a•f) t i=v at*
 revert h
 refine (NSA.Pin21.ask (NSA.Pin21.ad (NSA.Pin21.ad NSA.Pin21.start u) v) _).use ?_
 rintro ⟨⟨_,u⟩,v⟩ h
 cases u<;>cases v<;> simp_all
end Pas
namespace Ink
open scoped Square.CastFees
variable [PlaceAPI]
variable {z:Archive} {s:Slot} {m:(fixed Nat)} {D:Rotor z.Spect m}
 {X Y H:(z.main.X s).Flag}
section
omit [PlaceAPI]
set_option synthInstance.maxSize 2048 in
lemma Ready.mod (a:Ready s):s.Mod z.main.u:=
 Slot.later35 a.1.1 (QS_strictMono.monotone (by decide:200000≤200000000))
set_option synthInstance.maxSize 2048 in
lemma Ready.free (_:Ready s):OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (0) (s.a*hsqrt packetLog):=by
 have h:0<hsqrt packetLog:=by
  have p:=(logQ_large 10000003).1
  have v:=trop_hsqrt packetLog
  refine lt_of_le_of_ne v.1 fun t=> ?_
  rw [←t,zero_pow (by decide),max_eq_left p.le] at v
  exact p.ne v.2
 exact fun w=>(mul_pos s.a_pos h).ne' w.eq_zero
set_option synthInstance.maxSize 2048 in
lemma Ready.live (a:Ready s):z.main.Live s:=z.main.live a.mod
end
omit [PlaceAPI] in
set_option synthInstance.maxSize 2048 in
lemma unruffled_test (h:z.main.Unruffled s H) {f} (t:Test z s false f):
   H.leak f H=0:=by
 rcases t with rfl|⟨p,i,fee,_,rfl⟩
 · exact Flag.Via.leak (fun _=>by
    intro _ _ l;obtain ⟨x,hx,rfl⟩:=Hom.mem_image.mp l;simpa using hx)
 · have c:z.main.Cheap (z.main.powMat p i):=z.main.fee35 (fee.mono (pin_d z))
   exact (h.scalar _ c).leak
set_option maxHeartbeats 2300000 in
set_option synthInstance.maxSize 2048 in
lemma voucher_paid {r} (v:z.fixture.Voucher s H r) (a:Ready s)
   (l:OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (r) (s.a*hsqrt packetLog)):Paid z s H:=by
 refine ⟨⟨⟨_,B35.twice,v.box⟩,?_⟩,fun _ t=> ?_⟩
 · let t:=hsqrt packetLog
   have p:=(logQ_large 10000003).1
   have h:=(logQ_large 10000003).2.1.abs_lt
   rw [abs_one,abs_of_pos p] at h
   have w:=trop_hsqrt packetLog
   have e:t^2=packetLog:=w.2.trans (max_eq_left p.le)
   have o:1≤ t:=by nlinarith only [w.1,e,h]
   have pt:=zero_lt_one.trans_le o
   have mt:gS.Mod t:=by
    apply Scale.Mod.root24
    have j:=((K36.same packetLog).trans_much (logQ_large 10000003).2.2).abs_lt
    exact Grow.trans (Grow.of_abs_le j.le) (N36.mq (by decide:0≤1000000))
   have g:=Slot.good37 a.1 (show QS 200000≤ gS from QS_strictMono.monotone (by decide))
   have m:=(Slot.mu35 g.1).mul mt
   have u:gS.Mod (s.mu*t)⁻¹:=by
    rw [mul_inv]
    exact (Slot.miMu37 g).mul (B35.down gS.mod_one (inv_pos.mpr pt).le (inv_le_one_of_one_le₀ o))
   have q:=mul_pos s.mu_pos pt
   apply ((Foam.Matches.of_val z.main.G _).iff_much
    (Foam.Matches.of_res _ _ (m.mono (gS_G z))) (Foam.Matches.ofNat _ 2)
    (C38.nz (u.mono (gS_G z)) q)).mpr
   rw [Scale.R.val_max,Scale.R.val_neg,Scale.R.val_zero]
   have sm:Much 2 s.self (s.mu*t):=by
    intro i
    have j:=i.mul (Grow.refl s.mu⁻¹)
    rw [mul_comm s.mu t,mul_inv_cancel_right₀ s.mu_pos.ne',←div_eq_mul_inv] at j
    have k:=(j.pow 10).trans a.2.2
    rw [show t^10=packetLog^5 by rw [←e,←pow_mul]] at k
    have r:=(K36.rise (sq_nonneg packetLog) (pow_le_pow_right₀ h.le (by decide:2≤5))).trans k
    apply (logQ_large 10000003).2.1
    simpa only [sq,mul_inv_cancel_right₀ p.ne',mul_inv_cancel₀ p.ne'] using r.mul (Grow.refl packetLog⁻¹)
   have fs:Much 2 (z.fixture.tax s) (s.mu*t):=by
    refine Grow.trans_much ?_ sm
    rw [SQ.Fixture.tax_eq]
    simpa only [one_mul] using z.fixture.K_bounds.2.mul (Grow.refl s.self)
   have nr:Much 2 (r*s.nu) (s.mu*t):=by
    intro i
    have j:=i.mul (Grow.refl s.nu⁻¹)
    rw [mul_inv_cancel_right₀ s.nu_pos.ne',mul_right_comm] at j
    apply l
    refine (Grow.mul (K36.rise s.a_pos.le ?_) (Grow.refl t)).trans j
    rw [←div_eq_mul_inv,le_div_iff₀ s.nu_pos,mul_comm]
    exact (le_div_iff₀ s.a_pos).mp s.nu_bounds.2
   have d:Much 2 (z.fixture.debit s r) (s.mu*t):=by
    unfold SQ.Fixture.debit
    rw [mul_assoc 32]
    simpa only [nsmul_eq_mul,Nat.cast_ofNat] using
     ((Grow.nsmul _ 39).trans_much fs).add ((Grow.nsmul _ 32).trans_much nr)
   have k:gS.Tiny (max (-z.fixture.debit s r-((z.fixture.bank s).dg H).val) 0):=
    Scale.Tiny.mono v.price (gS_u z)
   have n:0≤z.fixture.debit s r:=by
    have y:0≤z.fixture.tax s:=mul_nonneg (zero_le_one.trans z.fixture.K_bounds.1) s.self_pos.le
    unfold SQ.Fixture.debit
    exact add_nonneg (mul_nonneg (by norm_num) y) (mul_nonneg (mul_nonneg (by norm_num) v.nonneg) s.nu_pos.le)
   refine Grow.trans_much (K36.rise (le_max_right _ _) ?_) (Much.add d (fun i=>C38.nz u q (i.weaken.trans_much k)))
   exact max_le (by linarith only [le_max_left (-z.fixture.debit s r-((z.fixture.bank s).dg H).val) 0])
    (add_nonneg n (le_max_right _ _))
 · rw [unruffled_test v.unruffled t];exact fun w=>one_ne_zero w.eq_zero
set_option synthInstance.maxSize 2048 in
lemma paid_ramp (a:Ready s):Paid z s (z.main.rampX s):=
 voucher_paid (z.fixture.voucher_rampX a.mod) a a.free
omit [PlaceAPI] in
private lemma max105 {k t:Hy ℝ} (hk:Grow 2 k 1) (e:t=max k 1):
  0<t∧Grow 2 t 1∧Grow 2 1 t∧Grow 2 t⁻¹ 1∧max t⁻¹ 0*k≤1:=by
 subst t
 have m:=le_max_right k (1:Hy ℝ)
 have a:=zero_lt_one.trans_le m
 have n:Grow 2 1 (max k 1):=K36.rise zero_le_one m
 refine ⟨a,?_,n,n.inv_bounded,?_⟩
 · rcases le_total k 1 with h|h
   · rw [max_eq_right h];exact Grow.refl _
   rwa [max_eq_left h]
 rw [max_eq_left (inv_pos.mpr a).le,inv_mul_le_iff₀ a,mul_one]
 exact le_max_left ..
set_option synthInstance.maxSize 2048 in
lemma paid_stripe {f:Paint z.Spect} (pf:Printable z.main.G f) (a:Ready s)
  {k:(fixed Real)} (hf: ∀i, |f i| ≤k) (hk:OAI.NumberTheory.RankCircuits.Growth.Grow (2) (k) (1)):
  Paid z s ((z.helm s).stripe f):=by
 have c:=z.hawser.cold_covers (s:=s) a.live
 obtain ⟨t,te⟩: ∃t,t= max k 1:=⟨_,rfl⟩
 obtain ⟨n,w,_,i,b⟩:=max105 hk te
 have v:=z.fixture.voucher_striped a.mod z.hawser
  (s:=s) ((((c.stripe pf).box c hf).scale t⁻¹ i.weaken).mono b)
  ((c.stripe pf).shrink (inv_pos.mpr n) _)
 have u:=(voucher_paid v a a.free).scale w
 exact (congrArg (Paid z s) (Flag.undo_scale ((z.hawser.cold s).stripe f) n
  (B35.unif i _) (B35.unif w _))).mp u
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 900000 in
lemma Lot.cash (L:Lot z s) (x:Floats z s X) (p:Paid z s H):
  ∀ᶠ q in L.typical,
   OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) ((lens z s q (X+H)).nd (lens z s q X+lens z s q H)) (1):=by
 obtain ⟨c,hc,b⟩:=p.cheap.boxed
 obtain ⟨t,te⟩: ∃t,t= max c 1:=⟨_,rfl⟩
 obtain ⟨n,w,j,i,v⟩:=max105 hc te
 filter_upwards [L.support,L.affine x (p.scale i)
  ((b.scale _ i.weaken).mono (v.trans one_le_two)) w j n.le] with q h g
 rw [(L.shot h).lens_eq,CutMap.map_scale] at g
 have a:=Flag.undo_scale H n (B35.unif i _) (B35.unif w _)
 have b:=Flag.undo_scale ((L.shot h).map.map H) n (B35.unif i _) (B35.unif w _)
 erw [a,b] at g
 rw [(L.shot h).lens_eq]
 exact g
end Ink
end OAI.NumberTheory.RankCircuits
end
end
noncomputable section
section
namespace OAI.NumberTheory.RankCircuits.Assembly
open NSA Growth HX HX.Obj Square Igneous Freeze VF
variable [PlaceAPI] {z:Archive}
open ScaleSeq SQ
namespace Cab
variable {F:Cab z} {G:Gear z.rankR} {ε:(fixed Real)}
set_option synthInstance.maxSize 2048 in
def Tow (F:Cab z) (G:Gear z.rankR) (ε:(fixed Real)):=
 ∀(d:Recipe) (q:Strip) (R B:(z.main.X (q.slot ε)).Flag),
  R.Fits deskScale→
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) ((R.nd (F.resting d q ε none)).val) (ε)→
  B.Nudged R (ε*std (d.radius q none)/12)→
  ∃A,A.Nudged R (ε*std (d.radius q none)/3)∧
   Capped (F.score d q G ε none A B)
    (-(d.edge G*(q.hor/q.vol))+fuel G*q.loss d)
set_option synthInstance.maxSize 2048 in
lemma Flight.tow [Passage] [PassagePlus]
   (f:F.Flight ε) (r:Strut ε)
   (h:F.Hoard G G.v ε) (h₀:F.Hoard G 0 ε):
   F.Tow G ε:=by
 intro d q R B fits near n
 change B.Nudged R (q.grip ε) at n
 have l:q.grip ε+q.grip ε≤ ε*std (d.radius q none)/3:=by
   rw [Recipe.radius,Strip.grip]
   have a:=q.grip_pos r.1
   rw [Strip.grip] at a
   linarith
 unfold Recipe.edge
 split
 · rename_i rk
   obtain ⟨_,m,b⟩:=fits
   obtain ⟨A,t,e⟩:=marked d q F r G rk f h h₀ R B
    ((n.box b).fits (m.add (q.grip_mod r.1))) n near
   exact ⟨A,t.mono l,e⟩
 · rename_i rk
   refine ⟨B,n.mono (by (have:=q.grip_pos r.1;grind)),?_⟩
   rw [score,ending,ite_eq_right rk,tally,sub_self,zero_div,zero_mul,neg_zero,zero_add]
   exact Capped.zero.mono (mul_nonneg (fuel_nonneg G) (q.loss_pos d).le)
end Cab
end OAI.NumberTheory.RankCircuits.Assembly
end
end
section
namespace OAI.NumberTheory.RankCircuits.PF
theorem exists_formula {S:Scene} (h:S.ModularPrices)
  (K:Type) [Field K] [NumberField K]:Nonempty (Formula S K):=by
 let:=Geo.geometry
 obtain ⟨M⟩:=atlas h
 obtain ⟨m⟩:=M.moment (K:=K)
 exact m.formula
end OAI.NumberTheory.RankCircuits.PF
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
namespace Params
variable (z:Params)
set_option synthInstance.maxSize 2048 in
def buoy:=z.d.mid (Scale.of z.bar z.bar_below)
set_option synthInstance.maxSize 2048 in
lemma gaps_buoy:z.d<z.buoy∧((OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much z.buoy.v 1 z.bar)):=by
 have q:=Scale.mid_gap (show z.d< Scale.of z.bar z.bar_below from
  lt_of_not_ge fun h=>z.gaps_d.2 (Scale.of_le.mp h))
 exact ⟨q.1,fun e=>q.2 (Scale.of_le.mpr e)⟩
set_option synthInstance.maxSize 2048 in
def Light (a:Mode):=z.buoy.Mod (z.load a.shift)
set_option synthInstance.maxSize 2048 in
def stow (a:Mode):=if |z.load a.shift| ≤z.buoy.v then a else Mode.canon
set_option synthInstance.maxSize 2048 in
lemma light_stow (a:Mode):z.Light (z.stow a):=by
 unfold stow
 split
 · rename_i e
   exact Grow.base_of_le (e.trans (le_abs_self _))
 · exact Grow.change z.valid_canon z.gaps_buoy.1.le
set_option synthInstance.maxSize 2048 in
lemma stow_valid {a} (ha:z.Valid a):z.stow a=a:=by
 apply if_pos
 exact (Grow.trans_much ha (Scale.lt_def.mp z.gaps_buoy.1)).abs_lt.le.trans
  (abs_of_pos z.buoy.v_pos).le
set_option synthInstance.maxSize 2048 in
lemma load_sub_cast (x y:(fixed Int)):
 ((x-y:(fixed Int)):(fixed Real))=x-y:=hintCast_sub x y
variable [PrismAPI] {p:HPrime}
set_option synthInstance.maxSize 2048 in
def drag (s) (p) (a):=z.debt (z.plain (p:=p) s) (z.berth s a)
set_option synthInstance.maxSize 2048 in
lemma drag_sub (s) (p) (a b):
  z.drag s p b-z.drag s p a=z.debt (z.berth (p:=p) s a) (z.berth s b):=
 (sub_eq_of_eq_add' (z.debt_add (z.link_room ..) (z.link_berth ..)).symm)
set_option synthInstance.maxSize 2048 in
lemma drag_mono {s a b} (h:z.berth (p:=p) s a≤z.berth s b):
  z.drag s p a≤z.drag s p b:=by
 rw [←sub_nonneg,drag_sub];exact z.debt_nonneg h
set_option synthInstance.maxSize 2048 in
lemma drag_canon (s p):z.drag s p .canon=0:=z.debt_self _
variable {s:Slot} (hp:z.Has p) (hs:z.Live s)
include hp hs
set_option synthInstance.maxSize 2048 in
lemma drag_twist (a) {e} (me:z.G.Mod (z.load e)):
  (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq z.G.v (z.drag s p a-z.drag s p (a.twist e)) (z.fare p e*s.nu)):=by
 rw [drag_sub,berth_twist]
 exact z.debt_ballast hp hs me a
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1500000 in
lemma mod_drag {a} (h:z.Light a):z.G.Mod (z.drag s p a):=by
 have aux {e} (m:z.G.Mod (z.load e)):z.G.Mod (z.drag s p (Mode.canon.twist e)):=by
  have j:=z.drag_twist hp hs .canon m
  rw [drag_canon,zero_sub] at j
  have l:z.G.Mod (z.fare p e):=by rw [fare_eq];exact m.mul (WdB105.dockLog z hp)
  have w:=AlmostEq.bounded j (l.mul (WdB105.dockNu z hs))
  simpa only [neg_neg] using Scale.Mod.neg w
 have lo:=z.berth_low (p:=p) s a
 have hi:=z.berth_high (p:=p) s a
 rw [plain,←berth_twist] at lo hi
 have bg:z.buoy≤z.G:=le_of_not_gt fun x=>z.gaps_buoy.2 (z.on_r.2.mono (z.rG.le.trans x.le))
 have l:z.G.Mod (z.load a.shift):=Scale.Mod.mono h bg
 have g:z.G.Mod (z.load (z.gapBill s p .canon .canon)):=
  (z.mod_gapBill hs hp z.valid_canon z.valid_canon).mono (WdB105.dockScale z)
 have m:z.G.Mod (z.load (z.fullBill s p)):=by
  apply Scale.Mod.of_between g
  · apply (mul_nonneg_iff_of_pos_right p.log_pos).mp
    rw [←fare_eq,fullBill,fare_add]
    exact add_nonneg (z.fare_nonneg ..) (z.fare_nonneg ..)
  · apply le_of_mul_le_mul_right _ p.log_pos
    rw [←fare_eq,←fare_eq,fullBill,fare_add,add_comm]
    have a:=(z.gapBill_fare s p .canon .canon).2.1
    rw [add_sub_cancel_right] at a
    exact a
 have u:z.G.Mod (z.load (a.shift-z.fullBill s p)):=by
  unfold load
  rw [load_sub_cast,sub_div]
  exact l.sub m
 have x:=aux l
 have y:=aux u
 have w:=Scale.Mod.of_between (y.sub x) (sub_nonneg.mpr (z.drag_mono lo))
  (sub_le_sub (z.drag_mono hi) le_rfl)
 simpa only [sub_add_cancel] using w.add x
omit hp hs
open Classical Transfer Transfer.Prog
set_option synthInstance.maxSize 2048 in
def wharf (s:Slot) (p:HPrime) (a:Mode):z.G.R:=
 if h:z.Has p∧z.Live s then
  z.G.res' (z.drag s p (z.stow a)) (z.mod_drag h.1 h.2 (z.light_stow a))
 else 0
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1800000 in
lemma legal_wharf:Legal z.wharf:=by
 have m:Legal z.Has:=legal_fun fun J _ h=>plot_readProp _ _ (plot_push _ _ (legal_auto _ J) h)
 have l:Legal z.Live:=by
   refine legal_fun fun P _ x=>?_
   have tt:=legal_auto z.slotCap P
   have b:=Lift.plot_map Band.b (Lift.plot_map Stamp.toBand x)
   have a:=Lift.plot_map Band.a (Lift.plot_map Stamp.toBand x)
   have t:=Lift.plot_map Stamp.t x
   exact (legal_and.map (legal_truth.map (Lift.plot_map₂ (fun a b:ℝ=>a≤b) b tt))).app
    ((legal_and.map (legal_truth.map (Lift.plot_map₂ (fun a b:ℝ=>a≤b)
     (Lift.plot_map (Inv.inv:ℝ→ℝ) a) tt))).app
    (legal_truth.map (Lift.plot_map₂ (fun a b:ℝ=>a≤b) t tt)))
 have st:Legal z.stow:=by
   refine legal_fun fun P _ x=>?_
   have d:=Lift.plot_map (fun a:ℤ=>(a:ℝ)) (Lift.plot_map Gauge.shift x)
   have n:=Lift.plot_map₂ (fun a b:ℝ=>a/b) d (legal_auto (z.n:fixed ℝ) P)
   exact plot_ite (legal_truth.map (Lift.plot_map₂ (fun a b:ℝ=>a≤b)
    (NSA.legal_abs.map n) (legal_auto z.buoy.v P))) x (legal_auto Mode.canon P)
 have b:Legal (@berth _ z):=by
   refine legal_fun fun _ _ h=>plot_fun fun _ r _ x=>plot_fun fun P u _ y=>?_
   apply plot_read
   exact plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _
    (plot_push _ _ (plot_push _ _ (legal_auto empty P) (legal_auto z.k P)) ((h.reindex r).reindex u))
    (legal_auto z.n P)) (legal_auto z.bar P)) (legal_auto z.maps P)) (legal_auto z.L P)) (x.reindex u)) y
 refine legal_fun fun _ _ s=>plot_fun fun _ r _ p=>plot_fun fun P u _ a=>?_
 have h:=(s.reindex r).reindex u
 have k:=p.reindex u
 unfold wharf
 refine plot_dite ((legal_and.map (m.map k)).app (l.map h)) ?_ ?_
 · refine plot_fun fun J t _ _=>?_
   have w:=((b.map k).app h)
   have x:=w.app (legal_auto Mode.canon P)
   have y:=w.app (st.map a)
   have v:=(z.legal_vol.map k).app (legal_auto z.L P)
   have d:=Lift.plot_map₂ (fun a b:ℝ=>a-b) ((v.app x).app y) ((v.app y).app x)
   exact (z.G.legal_res'.map (d.reindex t)).app (plot_proof _)
 · exact plot_fun fun J _ _ _=>legal_auto 0 J
include hp hs
set_option synthInstance.maxSize 2048 in
lemma wharf_follows {a} (ha:z.Valid a):
  (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq z.G.v (z.drag s p a) ((z.wharf s p a).val)):=by
 rw [wharf,dite_eq_left ⟨hp,hs⟩,Scale.res',z.stow_valid ha]
 exact Scale.res_approx (z.mod_drag hp hs (Grow.change ha z.gaps_buoy.1.le))
set_option synthInstance.maxSize 2048 in
lemma wharf_canon:z.wharf s p .canon=0:=by
 have h:=z.wharf_follows hp hs z.valid_canon
 rw [drag_canon] at h
 exact (Scale.res_eq h).symm.trans z.G.res_zero
set_option synthInstance.maxSize 2048 in
lemma wharf_sep:
  z.wharf s p .sep=z.G.res (s.t*s.nu*z.k.diff p/2):=
 (Scale.res_eq (AlmostEq.trans (AlmostEq.symm (z.debt_sep hp hs)) (z.wharf_follows hp hs z.valid_sep))).symm
set_option synthInstance.maxSize 2048 in
lemma wharf_twist {a e} (ha:z.Valid a) (me:z.d.Mod (z.load e)):
  z.wharf s p (a.twist e)=z.wharf s p a-z.G.res (z.fare p e*s.nu):=by
 have h:=z.drag_twist hp hs a (e:=e) (me.mono (WdB105.dockScale z))
 rw [eq_sub_iff_add_eq, ←eq_sub_iff_add_eq']
 exact Scale.res_eq (AlmostEq.trans (AlmostEq.symm h)
  (AlmostEq.sub (z.wharf_follows hp hs ha) (z.wharf_follows hp hs (ha.twist me))))
end Params
end OAI.NumberTheory.RankCircuits.Square
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA ScaleSeq Growth Square HX HX.Obj Igneous Freeze Assembly Pas VF Prism
namespace Ink
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {V:C.Obj} {X Y Z W:V.Flag}
set_option synthInstance.maxSize 2048 in
def Blur (X Y:V.Flag):=OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (X.nd Y) (1)
namespace Blur
set_option synthInstance.maxSize 2048 in
lemma refl (X:V.Flag):Blur X X:=by
 rw [Blur,X.nd_self]
 exact fun h=>one_ne_zero (Grow.eq_zero h)
set_option synthInstance.maxSize 2048 in
lemma symm (h:Blur X Y):Blur Y X:=by
 rw [Blur,Y.nd_comm];exact h
set_option synthInstance.maxSize 2048 in
lemma trans (h:Blur X Y) (j:Blur Y Z):Blur X Z:=by
 apply Grow.trans_much _ (Much.add h j)
 exact Grow.of_abs_le (by rw [abs_of_nonneg (X.nd_nonneg Z)]
                          exact (X.nd_triangle Y Z).trans (le_abs_self _))
set_option synthInstance.maxSize 2048 in
instance:Trans (@Blur G _ C V) Blur Blur:=⟨trans⟩
set_option synthInstance.maxSize 2048 in
lemma act (h:Blur X Y) (u:V.Aut):Blur (u•X) (u•Y):=by
 rw [Blur,nd_act];exact h
set_option synthInstance.maxSize 2048 in
lemma absorb {u:V.Aut} (h:Blur X Y) (j:Blur (u•Y) Y):Blur (u•X) X:=
 ((h.act u).trans j).trans h.symm
set_option synthInstance.maxSize 2048 in
lemma add (h:Blur X Y) (j:Blur Z W):Blur (X+Z) (Y+W):=by
 have l:(X+Z).nd (Y+W)≤X.nd Y+Z.nd W:=by
  unfold Flag.nd;rw [Flag.unitPt_add,Flag.unitPt_add];exact X.unitPt.d_add ..
 apply Grow.trans_much _ (Much.add h j)
 exact Grow.of_abs_le (by rw [abs_of_nonneg ((X+Z).nd_nonneg (Y+W))]
                          exact l.trans (le_abs_self _))
set_option synthInstance.maxSize 2048 in
lemma change_gate (h:Blur Z W) (d:OAI.NumberTheory.RankCircuits.Growth.Grow (2) (X.nd Y) (1)):
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (2) (X.npair Z-Y.npair Z) (X.npair W-Y.npair W):=by
 change Much 2 (X.npair Z-Y.npair Z-(X.npair W-Y.npair W)) 1
 rw [show X.npair Z-Y.npair Z-(X.npair W-Y.npair W)=
  X.npair Z+Y.npair W-X.npair W-Y.npair Z by ring]
 apply Grow.trans_much _ (Much.mul_bounded h d)
 rw [mul_comm (Z.nd W)]
 exact Grow.of_abs_le ((X.abs_npair_diff Y Z W).trans (le_abs_self _))
set_option synthInstance.maxSize 2048 in
lemma pair (h:Blur X Y) (m:OAI.NumberTheory.RankCircuits.Growth.Grow (2) (Z.nnorm) (1)):
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (2) (X.npair Z) (Y.npair Z):=by
 exact Grow.trans_much (Grow.of_abs_le ((X.abs_npair_sub Y Z).trans (le_abs_self _)))
  (Much.mul_bounded h m)
set_option synthInstance.maxSize 2048 in
lemma opened {u:V.Aut} (x:Blur (u•X) X) (y:Blur (u•Y) Y) (b:Blur (u•Z) W)
  (d:OAI.NumberTheory.RankCircuits.Growth.Grow (2) (X.nd Y) (1)) (m:Z.box 2):
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (2) (X.npair Z-Y.npair Z) (X.npair W-Y.npair W):=by
 change Blur (u.move X) X at x
 change Blur (u.move Y) Y at y
 change Blur (u.move Z) W at b
 have m₂:G.Mod 2:=by simpa only [one_add_one_eq_two] using G.mod_one.add G.mod_one
 have v:=m.nnorm m₂ (by norm_num)
 rw [Scale.res_ofNat] at v
 have v₂:Grow 2 (2:G.R) 1:=by
  simpa only [one_add_one_eq_two] using Grow.add (Grow.refl (1:G.R)) (Grow.refl (1:G.R))
 have n:Grow 2 (u.move Z).nnorm 1:=by
  rw [u.nnorm_move]
  apply Grow.trans _ v₂
  exact Grow.of_abs_le (by rw [abs_of_nonneg Z.nnorm_nonneg];exact v.trans (le_abs_self _))
 rw [←u.npair_move X Z,←u.npair_move Y Z]
 exact AlmostEq.trans (AlmostEq.sub (x.pair n) (y.pair n)) (b.change_gate d)
end Blur
end Ink
namespace Ink
open scoped Square.CastFees
variable [PlaceAPI]
variable {z:Archive} {s:Slot} {m:(fixed Nat)} {D:Rotor z.Spect m}
 {X Y H:(z.main.X s).Flag}
variable {o:Orders z.Spect} {T:Torch z} {reel:HPrime→Shift z.Spect}
set_option synthInstance.maxSize 2048 in
structure Cargo (T:Torch z) (s:Slot) (D:Rotor z.Spect m) (o:Orders z.Spect)
  (reel:HPrime→Shift z.Spect) (X:(z.main.X s).Flag):Prop
  extends Floats z s X where
 odor: ∃S,Pool S∧ ∀L:Lot z s,L.k⊆ S→ ∀ᶠ p in L.typical,
  ∀h:Shot z s p, ∀u,h.Key T D o (reel p) u→
   Blur (u•lens z s p X) (lens z s p X)
namespace Cargo
set_option synthInstance.maxSize 2048 in
lemma lamp (q:HParam) (n:NS q) (F:Cab z)
  (x:Floats z s X)
  {S} (pool:Pool S) (spec: ∀p∈ S, ∀h:Shot z s p,
    Blur (lens z s p X) (h.grip T D.k (reel p)•lens z s p (F.lamp s q))):
  Cargo T s D o reel X:=by
 refine ⟨x,S,pool,fun L b=> ?_⟩
 filter_upwards [L.support] with p hp h _ k
 exact (spec p (b hp) h).absorb (k.lamp F n)
variable (x:Cargo T s D o reel X)
include x
set_option synthInstance.maxSize 2048 in
lemma add (j:Paid z s H)
  (safe: ∀p, ∀h:Shot z s p, ∀u,h.Key T D o (reel p) u→
   u•lens z s p H=lens z s p H):
  Cargo T s D o reel (X+H):=by
 obtain ⟨S,h,f⟩:=x.odor
 refine ⟨x.toFloats.add j,S,h,fun L b=> ?_⟩
 filter_upwards [f L b,L.cash x.toFloats j] with p g d h u k
 apply Blur.absorb d
 rw [act_add,safe p h u k]
 exact (g h u k).add (.refl _)
set_option synthInstance.maxSize 2048 in
lemma stripe (r:Ready s) {f:Paint z.Spect} (pf:Printable z.main.G f)
  {c:(fixed Real)} (hf: ∀i, |f i| ≤c) (hc:OAI.NumberTheory.RankCircuits.Growth.Grow (2) (c) (1)) (ord:D.ordered o f):
  Cargo T s D o reel (X+(z.helm s).stripe f):=
 x.add (paid_stripe pf r hf hc) (fun _ _ _ k=>k.stripe f pf ord)
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1900000 in
lemma ramp (r:Ready s) {c:(fixed Real)} (hc:OAI.NumberTheory.RankCircuits.Growth.Grow (2) (c) (1)):
  Cargo T s D o reel (X+(z.main.rampX s).scale c (B35.unif hc _)):=by
 refine x.add ((paid_ramp r).scale hc) ?_
 intro p h u k
 rw [h.lens_eq,CutMap.map_scale,←h.lens_eq,act_scale,k.ramp]
end Cargo
set_option synthInstance.maxSize 2048 in
structure Rated (z:Archive) (s:Slot) (D:Rotor z.Spect m):Prop where
 ready:Ready s
 valid:D.Valid s.t
 size:D.Sized
 wide:OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (pencilWidth*s.a/hsqrt (hsqrt packetLog)) (m*D.θ)
 light:OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (D.bill) (s.a*hsqrt packetLog)
namespace Rated
variable (r:Rated z s D)
include r
omit [PlaceAPI] in
set_option synthInstance.maxSize 2048 in
lemma large {p} (h:Shot z s p):
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (p.num*depth z s p) (m*D.θ):=by
 have a:pencilWidth=(z.main.n:(fixed Real)):=by rfl
 have hi:=mul_le_mul_of_nonneg_left ((div_le_iff₀ z.main.on_n.1).mp h.rounds.2) p.num_pos.le
 rw [show p.num*(2*(s.a/p.num/hsqrt (hsqrt packetLog))*(z.main.n:fixed ℝ))=
    2*(pencilWidth*s.a/hsqrt (hsqrt packetLog)) by
   rw [a,div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv]
   field_simp [p.num_pos.ne']<;>ring] at hi
 refine Grow.trans_much (K36.rise (mul_nonneg p.num_pos.le (by rw [←hnatCast_zero (α:=ℝ)];exact hnatCast_le.mpr zero_le)) hi) ?_
 apply Grow.trans_much _ r.wide
 simpa only [one_mul] using Grow.mul B35.twice (Grow.refl (pencilWidth*s.a/hsqrt (hsqrt packetLog)))
variable [Keeps z]
set_option synthInstance.maxSize 2048 in
lemma gate_paid (T:Torch z):Paid z s (D.gate T s):=
 voucher_paid (r.valid.voucher_gate z.fixture r.ready.mod r.size T) r.ready r.light
omit [Keeps z] in
set_option synthInstance.maxSize 2048 in
lemma sorted_paid (o):Paid z s (D.sorted z s o):=
 voucher_paid (r.valid.voucher_sorted z.fixture r.ready.mod o) r.ready r.ready.free
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1250000 in
lemma quota (ho:hpFree D.strip o)
  (per: ∀p,Shot z s p→D.Periodic p (reel p))
  (x:Cargo T s D o reel X)
  (y:Cargo T s D o reel Y)
  (d:OAI.NumberTheory.RankCircuits.Growth.Grow (2) (X.nd Y) (1)):
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (2) (X.npair (D.gate T s)-Y.npair (D.gate T s)) (
    X.npair (D.sorted z s o)-Y.npair (D.sorted z s o)):=by
 obtain ⟨S,h,f⟩:=x.odor
 obtain ⟨U,g,j⟩:=y.odor
 let L:Lot z s:=⟨r.ready,S∩U,h.inter g⟩
 have fs:=f L (fun _ m=>(HFinset.mem_inter.mp m).1)
 have ju:=j L (fun _ m=>(HFinset.mem_inter.mp m).2)
 have hb:=(r.valid.voucher_gate z.fixture r.ready.mod r.size T).box
 have sb:=(r.valid.voucher_sorted z.fixture r.ready.mod o).box
 have a:=L.recover x.toFloats (r.gate_paid T) hb y.toFloats d
 have b:=L.recover x.toFloats (r.sorted_paid o) sb y.toFloats d
 obtain ⟨p,⟨⟨⟨hp,keyx⟩,keyy⟩,a⟩,b⟩:=
  ((((L.support.and fs).and ju).and a).and b).exists
 have h:=L.shot hp
 obtain ⟨u,k⟩:=h.key T r.valid r.size (r.large h) (per p h) ho
 have ds:=h.sq x.toStill y.toStill d
 have opened:=Blur.opened (keyx h u k) (keyy h u k) k.bump
  (by
   let y:=((lens z s p) X).nd ((lens z s p) Y)
   have k:Grow 2 (X.nd Y^2) 1:=by simpa only [one_pow] using d.pow 2
   have j:Grow 2 (max (y^2-X.nd Y^2) 0) 1:=Much.grow ds
   apply Grow.trans _ ((j.add k).add (Grow.refl 1))
   apply Grow.of_abs_le
   change |y|≤_
   apply le_trans _ (le_abs_self _)
   rw [abs_of_nonneg (show 0≤y from Flag.nd_nonneg ..)]
   nlinarith only [le_max_left (y^2-X.nd Y^2) 0,sq_nonneg (y-1)])
  (by rw [h.lens_eq];exact sb.map _)
 exact AlmostEq.trans (AlmostEq.symm a) (AlmostEq.trans (AlmostEq.symm opened) b)
end Rated
end Ink
end OAI.NumberTheory.RankCircuits
end
end
noncomputable section
section
namespace OAI.NumberTheory.RankCircuits.Assembly
open NSA Growth HX HX.Obj Square Igneous Freeze VF
variable [PlaceAPI] {z:Archive}
namespace Cab
open ScaleSeq St Filter SQ Eng Collision
variable {F:Cab z} {G:Gear z.rankR} {K:ℝ}
variable {I E:Type} (L:Layout I E) {ε:(fixed Real)}
set_option synthInstance.maxSize 2048 in
structure Clutch (F:Cab z) (G:Gear z.rankR) (ε:(fixed Real)) (K:ℝ):Prop where
 pace:Pace ε
 freight:F.Freight G ε
 hoard:F.Hoard G 0 ε
 tow:F.Tow G ε
 games:F.Stadium G ε K
 fuel_bound:fuel G≤K
 charge:G.charge≤K
 fee:1000*overhead z≤K
 big:3200≤K
namespace Clutch
set_option synthInstance.maxSize 2048 in
lemma launch
  (p:Pace ε) (fr:F.Freight G ε) (h:F.Hoard G 0 ε) (t:F.Tow G ε)
  (s:F.Stadium G ε K):
  ∃K',F.Clutch G ε K' :=by
 obtain ⟨x,u⟩:=(Set.finite_singleton K).insert (fuel G) |>.insert G.charge |>.insert
  (1000*overhead z) |>.insert 3200 |>.bddAbove
 refine ⟨x,p,fr,h,t,?_,u (by simp),u (by simp),u (by simp),u (by simp)⟩
 intro d q χ R r
 obtain ⟨T,a,b,c⟩:=s d q χ R r
 exact ⟨T,a,b,c.mono (mul_le_mul_of_nonneg_right (u (by simp)) (q.loss_pos d).le)⟩
variable (c:F.Clutch G ε K) [Fintype I]
set_option synthInstance.maxSize 2048 in
theorem prize [Soundness] [Engine] (q:Strip) (j:L.d.Reg)
  (legality:L.Legal (airspace z)):
  let m:=(F.seal L.d q j c.pace.eps)
  ∀ᶠ b in Swell,
   ((L.board z j ε)).Valid z.torque deskScale ε (std G.m) b boot
    (F.head (Gear.east G 0)) (F.head (Param.y 0)) (F.lamp boot G.ex) (F.lamp boot y₀)
    (F.lamps (Gear.east G 0) ((L.board z j ε))) (L.center F j ε)∧
   ∃R,((L.board z j ε)).Award z.torque deskScale ε (std G.m) b (std (G.charge*L.d.rush j))
    ((m.glob z.torque).move (F.head (Gear.east G 0))) ((m.glob z.torque).move (F.head (Param.y 0)))
    (m.localFlags (F.lamps (Gear.east G 0) ((L.board z j ε)))) (m.localFlags (L.center F j ε)) R:=by
 intro m
 have f:=L.board_fair z j legality c.pace.1
 filter_upwards [swell_pos,swell_inf,swell_tiny c.pace.2.1] with b p i t
 have v:=c.hoard.valid f ⟨p,i,fun h=>t
  (Grow.trans (Grow.weaken h) (by simpa only [one_mul] using Grow.mul (K36.same b) (Grow.refl ε)))⟩
 exact ⟨v,Engine.award (v.mark m) (c.freight.seal_pay L.d q j c.pace)⟩
end Clutch
section
variable (d:Recipe) (q:Strip)
set_option synthInstance.maxSize 2048 in
def Invite (F:Cab z) (j:d.Reg) (R:((z.main.X (q.slot ε))).Flag):=
 R.Fits deskScale∧OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) ((R.nd (F.resting d q ε j)).val) (ε)
set_option synthInstance.maxSize 2048 in
def Tap (j:d.Reg) (R B:((z.main.X (q.slot ε))).Flag):=
 B.Nudged R (ε*std (d.radius q j)/12)
variable {d q}
omit [PlaceAPI] in
set_option synthInstance.maxSize 2048 in
lemma Tap.eased {j} {R B:((z.main.X (q.slot ε))).Flag} (t:Tap d q j R B) (p:Pace ε):
  B.Nudged R (ε*std (d.radius q j)/3):=by
 have k:=mul_pos p.1 (std_strictMono (d.radius_pos q j))
 exact Flag.Nudged.mono t (by linarith only [k])
end
end Cab
end OAI.NumberTheory.RankCircuits.Assembly
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
namespace Params
variable [PrismAPI] (z:Params) {p:HPrime}
open NSA.Pin21
namespace Cell
variable {z} (c:z.Cell p)
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1500000 in
def tempo (s:Slot):fixed ℤ:=
 (NSA.Pin21.Image.mk (C:=z.ac105 s c) (I:=fixed ℤ) (fun _=>ℤ) NSA.Pin21.constV).pick
  (fun t=>t.2.P.e (t.2.room t.1.2).j)
set_option synthInstance.maxSize 2048 in
def score (s:Slot) (x:(fixed Int)):=
 (x:(fixed Real))*c.tick/c.freq/z.n*c.pitch s
set_option synthInstance.maxSize 2048 in
lemma score_le (s) (x y):c.score s x≤c.score s y↔x≤y:=by
 have pos:0<c.freq:=zero_lt_one.trans_le (c.frequencies.1.trans c.frequencies.2.1)
 rw [score,score,mul_le_mul_iff_left₀ (c.pitch_pos s),
  div_le_div_iff_of_pos_right z.on_n.1,div_le_div_iff_of_pos_right pos,
  mul_le_mul_iff_left₀ c.tick_bounds.1]
 exact (hintCast_strictMono (α:=ℝ)).le_iff_le
set_option synthInstance.maxSize 2048 in
lemma score_add (s x y):c.score s (x+y)=c.score s x+c.score s y:=by
 simp [score,hintCast_add,add_mul,add_div]
set_option synthInstance.maxSize 2048 in
lemma score_nat (s) (d:(fixed Nat)):c.score s d=c.height d*c.pitch s:=by
 rw [score,hintCast_hnatCast,height]
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1900000 in
lemma score_tempo (s) (e):c.score s (c.tempo s*e)=z.fare p e:=by
 refine (NSA.Pin21.ask (NSA.Pin21.ad (NSA.Pin21.ad (NSA.Pin21.ad (chip105 z p) s) c) e) _).use ?_
 rintro ⟨⟨⟨⟨⟨⟨⟨⟨_,K⟩,p⟩,n⟩,b⟩,F⟩,s⟩,c⟩,e⟩
 push_cast
 rw [mul_right_comm,c.P.e_mul,zpow_neg,Atlas.Chip.freq,rho]
 have h:=rho_pos p (c.room s).j
 rw [rho] at h
 field_simp [c.cell.pos'.ne']
end Cell
section
omit [PrismAPI]
set_option synthInstance.maxSize 2048 in
def ask (p:HPrime) (s:Slot):=z.fare p (s.m z.n)
set_option synthInstance.maxSize 2048 in
lemma ask_nonneg (s) (p):0≤z.ask p s:=z.fare_nonneg ..
set_option synthInstance.maxSize 2048 in
lemma ask_approx (hp:z.Has p) (s):
  (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq z.G.v (z.ask p s) (s.t*p.log)):=by
 rw [ask,z.fare_eq,load,hintCast_hnatCast]
 exact AlmostEq.mul_right (z.runs_slot s) (WdB105.dockLog z hp)
end
set_option synthInstance.maxSize 2048 in
lemma Cell.Lit.score_m {z:Params} {c:z.Cell p} {s} (h:c.Lit s):
  c.score s (c.tempo s*c.panes s)=z.ask p s:=by
 rw [Cell.score_tempo,h.panes,ask]
end Params
end OAI.NumberTheory.RankCircuits.Square
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA ScaleSeq Growth Square HX HX.Obj Igneous Freeze Assembly Pas VF Prism
namespace Pas
open NSA.Pin21 NSA.HMatrix
variable {S A:NSA.Obj.{0}}
set_option synthInstance.maxSize 2048 in
abbrev Bit (S:NSA.Obj.{0}):Type:=HP S (fixed Bool)
namespace Bit
variable (p:Bit S)
section
open NSA.Pin21
set_option synthInstance.maxSize 2048 in
def leg (i j:Bool):zMat S:=by
 refine (im (ad (ad start S) p) _).pick ?_
 rintro ⟨⟨_,S⟩,p⟩
 exact cross p i j
set_option synthInstance.maxSize 2048 in
def take (i:Bool) (f:(NSA.Arr (S) (A))):(NSA.Arr (S) (A)):=by
 refine (im (ad (ad (ad (ad start S) A) p) f) _).pick ?_
 rintro ⟨⟨⟨⟨_,S⟩,A⟩,p⟩,f⟩
 exact fun s=>f (p.put s i)
set_option maxHeartbeats 350000 in
set_option synthInstance.maxSize 2048 in
lemma take_free (i) (f:(NSA.Arr (S) (A))):hpFree p (p.take i f):=by
 refine (ask (ad (ad (ad (ad start S) A) p) f) _).use ?_
 rintro ⟨⟨⟨⟨_,S⟩,A⟩,p⟩,f⟩
 intro s j
 simp
set_option maxHeartbeats 400000 in
theorem take_apply (i:Bool) (f:NSA.Arr S A) (s:S):
  p.take i f s= f (hpPut p s (std i)):=by
 refine (ask (ad (ad (ad (ad (ad start S) A) p) f) s) _).use ?_
 rintro ⟨⟨⟨⟨⟨_,S⟩,A⟩,p⟩,f⟩,s⟩
 rfl
set_option synthInstance.maxSize 2048 in
def tint (i:Bool):Swatch S:=by
 refine (im (ad (ad start S) p) _).pick ?_
 rintro ⟨⟨_,S⟩,p⟩
 exact fun s=>p.get s == i
end
variable [HIdx S]
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1200000 in
lemma leg_diag (i):p.leg i i=zMask (p.tint i):=by
 refine (ask (ad (ad (ad (ad start S) p) (idxFin (I:=S))) (idxDec (I:=S))) _).use ?_
 rintro ⟨⟨⟨⟨_,S⟩,p⟩,fS⟩,dS⟩
 letI:=fS
 letI:=dS
 change cross p i i=Matrix.diagonal (fun s=>if (p.get s==i)=true then (1:ℤ) else 0)
 rw [cross_diag]
 simp only [beq_iff_eq]
section
open NSA.Pin21
set_option maxHeartbeats 400000 in
set_option synthInstance.maxSize 2048 in
lemma ht_leg (i j):zHt (p.leg i j)=0:=by
 have h:HFinite S:=inferInstance
 revert h
 refine (ask (ad (ad start S) p) _).use ?_
 rintro ⟨⟨_,S⟩,p⟩ h
 letI:=h
 letI:=Fintype.ofFinite S
 apply le_antisymm _ (zHeight_nonneg _)
 apply (zHeight_infM ..).trans
 rw [zHeight_le]
 cases i<;>cases j<;> simp [Matrix.single]
end
set_option synthInstance.maxSize 2048 in
lemma load_leg (i j):LoadsMat (p.leg i j):=by
 unfold LoadsMat
 rw [p.ht_leg]
 exact Grow.zero _
omit [HIdx S] in
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1200000 in
lemma fits_send (i j) (f:(NSA.Arr (S) (A))):Fits (p.leg i j) f (p.take j f):=by
 intro s t h
 revert h
 refine (ask (ad (ad (ad (ad (ad (ad start S) A) p) f) s) t) _).use ?_
 rintro ⟨⟨⟨⟨⟨⟨_,S⟩,A⟩,p⟩,f⟩,s⟩,t⟩ h
 change cross p i j s t≠0 at h
 change f t= f (p.put s j)
 obtain ⟨e,_,hj,_⟩:=cross_ne p h
 rw [←hj]
 show f t= f (p.put s (p.get t))
 rw [e]
omit [HIdx S] in
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1200000 in
lemma fits_recv (i j) (f:(NSA.Arr (S) (A))):Fits (p.leg i j) (p.take i f) f:=by
 intro s t h
 revert h
 refine (ask (ad (ad (ad (ad (ad (ad start S) A) p) f) s) t) _).use ?_
 rintro ⟨⟨⟨⟨⟨⟨_,S⟩,A⟩,p⟩,f⟩,s⟩,t⟩ h
 change cross p i j s t≠0 at h
 change f (p.put t i)= f s
 obtain ⟨e,hi,_,_⟩:=cross_ne p h
 rw [←hi]
 show f (p.put t (p.get s))= f s
 rw [e.symm]
end Bit
namespace Board
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {V:C.Obj} (b:Board S V) (p:Bit S)
set_option synthInstance.maxSize 2048 in
def leg (i j:Bool):V.End:=b.seat (p.leg i j)
set_option synthInstance.maxSize 2048 in
def remix:((HX.Obj.prod (V) (V))).End:=
 ((b.leg p false false).copair (b.leg p true false)).pair
 ((b.leg p false true).copair (b.leg p true true))
set_option synthInstance.maxSize 2048 in
lemma remix_apply {o} (v:((HX.Obj.prod (V) (V))).El o):
 b.remix p v=
  (b.leg p false false v.fst+b.leg p true false v.snd).pair
  (b.leg p false true v.fst+b.leg p true true v.snd):=by simp [remix]
variable [HIdx S]
set_option synthInstance.maxSize 2048 in
lemma leg_diag (i):b.leg p i i=b.mask (p.tint i):=by
 unfold leg mask
 rw [p.leg_diag]
namespace Covers
variable {b} {ok} (h:b.Covers ok)
include h
set_option synthInstance.maxSize 2048 in
lemma ok_leg (i j):ok (p.leg i j):=
 h.cheap (by rw [p.ht_leg];exact Grow.zero _)
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1200000 in
lemma leg_mul (i j k l):
   b.leg p i j*b.leg p k l= if j=k then b.leg p i l else 0:=by
 unfold leg
 rw [←h.mul (h.ok_leg ..) (h.ok_leg ..)]
 split
 · subst k
   congr 1
   refine (ask (ad (ad (ad (ad start S) p) (idxFin (I:=S))) (idxDec (I:=S))) _).use ?_
   rintro ⟨⟨⟨⟨_,S⟩,p⟩,fS⟩,dS⟩
   letI:=fS
   letI:=dS
   simp [cross_mul]
 · rename_i g
   rw [←h.zero]
   congr 1
   refine (ask (ad (ad (ad (ad start S) p) (idxFin (I:=S))) (idxDec (I:=S))) _).use ?_
   rintro ⟨⟨⟨⟨_,S⟩,p⟩,fS⟩,dS⟩
   letI:=fS
   letI:=dS
   simp [cross_mul,g]
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1200000 in
lemma leg_sum:
  b.leg p false false+b.leg p true true=1:=by
 unfold leg
 rw [←h.add (h.ok_leg ..) (h.ok_leg ..), ←h.one]
 congr 1
 refine (ask (ad (ad (ad (ad start S) p) (idxFin (I:=S))) (idxDec (I:=S))) _).use ?_
 rintro ⟨⟨⟨⟨_,S⟩,p⟩,fS⟩,dS⟩
 letI:=fS
 letI:=dS
 exact cross_sum p
set_option synthInstance.maxSize 2048 in
lemma remix_twice {o} (v:((HX.Obj.prod (V) (V))).El o):
  b.remix p (b.remix p v)=v:=by
 simp [remix_apply, ←Hom.mul_apply,h.leg_mul,
  ←Hom.add_apply,h.leg_sum]
set_option synthInstance.maxSize 2048 in
def relay:((HX.Obj.prod (V) (V))).Aut:=
 ⟨b.remix p,Hom.bijective_of_inverse _ (h.remix_twice p) (h.remix_twice p)⟩
set_option synthInstance.maxSize 2048 in
lemma relay_hom:(h.relay p).hom=b.remix p:=rfl
set_option synthInstance.maxSize 2048 in
lemma relay_inv:(h.relay p)⁻¹=h.relay p:=by
 rw [inv_eq_iff_mul_eq_one]
 apply Iso.hom_injective
 rw [Iso.hom_mul,Iso.hom_one,h.relay_hom]
 apply Hom.ext
 intro v;rw [Hom.mul_apply,h.remix_twice,Hom.one_apply]
set_option synthInstance.maxSize 2048 in
lemma return_relay (F:((HX.Obj.prod (V) (V))).Flag):h.relay p•(h.relay p•F)= F:=by
 nth_rw 1 [←h.relay_inv p]
 exact inv_smul_smul ..
end Covers
end Board
end Pas
end OAI.NumberTheory.RankCircuits
end
end
end
