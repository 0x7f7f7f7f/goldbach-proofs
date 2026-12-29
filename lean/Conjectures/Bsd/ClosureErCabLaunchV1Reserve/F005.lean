import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.F004
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostLE->qL5,AlmostEq->qE5,Much->qM5
open Filter.Eventually renaming of_forall->ef5
open OAI.NumberTheory.RankCircuits.NSA renaming exists_rep_hy->xh5
open OAI.NumberTheory.RankCircuits.NSA.ShelfModel renaming Stage->jj5,Sample->ss5
namespace OAI.NumberTheory.RankCircuits.NSA
private alias Rep.ri:=Rep.reidx
end OAI.NumberTheory.RankCircuits.NSA
namespace WdB115
open OAI.NumberTheory.RankCircuits.NSA
noncomputable section
universe u v w
variable {A:Type u} {B:Type v} {C:Type w}
section
open ShelfModel
private lemma q5 {s:Hy A} {F:A->Type v} {I:Obj.{v}} {x:I} {e:I=m5 s F}
 {j:jj5} {a:Sample->Sigma F} (h:Rep j (p5 s F x e) a):
 Rep j s (λ i=>(a i).1)∧Rep j x (λ i=>(a i).2):=by
 obtain⟨u,k,b,r,w⟩:=(V5 s F x e).choose_spec
 refine ⟨u ▸ R5 h Sigma.fst,Eq.trans w ?_⟩
 exact congrArg (GermKit.G.map (λ q:Sigma F=>GermKit.D.mk _ q.2)) ((rep_hy.mp r).symm.trans (rep_hy.mp h))
private lemma pr9 {B:Type v} {x:Hy A} {y:Hy B} {j:jj5} {a:Sample->A×B}
 (h:Rep j (z5 x y) a):Rep j x (λ i=>(a i).1)∧Rep j y (λ i=>(a i).2):=by
 obtain⟨k,t,u,r,w⟩:=GermKit.pair_surj (germEquiv _ x) (germEquiv _ y)
 have d:=rep_hy.mp h
 rw[z5,Lift.map₂,Equiv.apply_symm_apply,←r,←w] at d
 exact ⟨rep_hy.mpr (r.symm.trans (congrArg (GermKit.G.map Prod.fst) d)),
 rep_hy.mpr (w.symm.trans (congrArg (GermKit.G.map Prod.snd) d))⟩
end
open Transfer.Prog ShelfModel
private lemma e9 {A:Type u} {j:jj5} {x:Hy A} {a:Sample->A}(h:Rep j x a):
 Models j (push Unit (λ _=>A) (fixed A) empty x) (λ i=>⟨(),a i⟩):=
 models_push _ _ _ _ _ _ _ models_empty h
private lemma q8.{u1,v1} {A:Type u1} {B:Type v1} {x:Hy A} {y:Hy B} {j:jj5}
   {a:Sample->A} {b:Sample->B} (h:Rep j x a) (k:Rep j y b):
   Rep j (z5 x y) (λ i=>(a i,b i)):=by
 apply rep_hy.mpr
 rw[z5,Lift.map₂,Equiv.apply_symm_apply,rep_hy.mp h,rep_hy.mp k]
 rfl
private abbrev j7:=jj5
private lemma p7.{ua,va}{j:j7}{Γ:Type ua}{A:Γ->Type va}{I:Obj.{va}}
 {e:Transfer.Prog.Env Γ}{x:I}{s:ss5->Γ}{y:∀i,A (s i)}
 (t:Transfer.Prog.Models j e s)(h:Rep j x y):
 Transfer.Prog.Models j (Transfer.Prog.push Γ A I e x) (λ i=>⟨s i,y i⟩):=
 Transfer.Prog.models_push _ _ _ _ _ _ _ t h
private lemma pf9 {s:Hy A}{F:A->Type v}{I:Obj.{v}}{x:I}
 {e:I=m5 s F}{j:Stage}{a:Sample->Sigma F}
 (h:Rep j (p5 s F x e) a):Rep j s (λ i=>(a i).1):=
 (V5 s F x e).choose_spec.1 ▸ R5 h Sigma.fst
private lemma psU {s:Hy A}{F:A->Type v}{I:Obj.{v}}{x:I}
 {e:I=m5 s F}{j:j7}{a:Sample->Sigma F}
 (h:Rep j (p5 s F x e) a):Rep j x (λ i=>(a i).2):=by
 exact (q5 h).2
private lemma eqU {s:Hy A}{F:A->Type v}{I:Obj.{v}}
 (h:∀{j:Stage} {a:Sample->A},Rep j s a->Rep j I (λ i=>F (a i))):I=m5 s F:=by
 obtain⟨j,a,hs⟩:=xh5 s
 exact payload_inj ((h hs).trans (R5 hs F).symm)
end
end WdB115
open WdB115 hiding s5 r5 rr5 sp5 sc5
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square NSA Growth ScaleSeq
open scoped Performance
-- OAI.NumberTheory.EllipticRank.Ambient.Offers.Ticket
section
namespace Playhouse
variable (z:Playhouse)
def Open:=(Truth (m5 (z.p) (λ P=>Nonempty P.U)))
def Tickets:Obj:=(tyH (z.p) (λ P=>P.U))
abbrev Ticket:=z.Tickets.El
def rate (k:z.Ticket):(Hy ℝ):=(m5 (p5 (z.p) (λ P=>P.U) (k) rfl) (λ ρ=>(ρ.1.item ρ.2).e))
def fee (k:z.Ticket):(Hy ℝ):=(m5 (p5 (z.p) (λ P=>P.U) (k) rfl) (λ ρ=>(ρ.1.item ρ.2).h))
def rods:(Hy ℝ):=(m5 (z.p) (λ P=>P.rods))
def rent:(Hy ℝ):=(m5 (z.p) (λ P=>P.rent))
def par:(Hy ℝ):=(m5 (z.p) (λ P=>P.par))
def coeff:(Hy ℝ):=(m5 (z.p) (λ P=>P.coeff))
end Playhouse
namespace Advert
variable {z:Playhouse}(f:Advert z)
def Print (k:z.Ticket):=
 (Truth (m5 (p5 (p5 (z.p) (λ P=>Flyer P.toScenery) (f) rfl) (λ ρ=>ρ.1.U) (k) (WdB115.s5 z.p (λ P=>Flyer P.toScenery) f rfl (λ P=>P.U)).symm) (λ ρ=>ρ.1.2.Print (ρ.1.1.item ρ.2).sku ρ.1.1.tix)))
def index (e h:(Hy ℝ)) (start:z.Open):z.Ticket:=
 (WdB115.r5 (z5 (z5 (p5 (cutH (z.p) (λ P=>Nonempty P.U) (by exact (std_truth _).symm.trans (congrArg std (eq_true (start))))) (λ ρ=>Flyer ρ.1.toScenery) (f) (by symm; apply cu5 _ _ _ (λ P:Production=>Flyer P.toScenery))) (e)) (h)) (λ ρ=>ρ.1.1.1.1.U) (λ ρ=>letI:=ρ.1.1.1.2;ρ.1.1.1.1.index ρ.1.1.2 ρ.1.2 ρ.2) (by
   let h₀:m5 z.p (λ P=>Nonempty P.U)=std True:=(std_truth _).symm.trans (congrArg std (eq_true start))
   let t:=cutH z.p (λ P=>Nonempty P.U) h₀
   let w:=p5 t (λ ρ=>Flyer ρ.1.toScenery) f (cu5 z.p _ h₀ (λ P=>Flyer P.toScenery)).symm
   symm
   exact (mf5 (z5 w e) h (λ q=>q.1.1.1.U)).trans
     ((mf5 w e (λ q=>q.1.1.U)).trans ((WdB115.s5 t (λ ρ=>Flyer ρ.1.toScenery) f
       (cu5 z.p _ h₀ (λ P=>Flyer P.toScenery)).symm (λ ρ=>ρ.1.U)).trans
       (cu5 z.p _ h₀ (λ P=>P.U)))) ))
def Stock (e h:(Hy ℝ)):=
 ∃start,
   f.Print (f.index e h start) ∧
   (qL5 Ceiling.v e (z.rate (f.index e h start))) ∧
   (qL5 Ceiling.v (z.fee (f.index e h start)) h)
def Backed (r p:(Hy ℝ)):=
 (Truth (m5 (z5 (z5 (p5 (z.p) (λ P=>Flyer P.toScenery) (f) (by first | rfl | simp only[mc5,mk5,mi5])) (r)) (p)) (λ ρ=>ρ.1.1.2.Backed ρ.1.2 ρ.2)))
open Filter ShelfModel Transfer.Prog
private lemma n115 (z:Playhouse):
   Much Ceiling.v 1 (z.n:Hy ℝ)∧0<(z.n:Hy ℝ):=by
 rw[z.facts.2.1]
 refine ⟨?_,Q_pos _⟩
 intro h
 exact (Ej_trigger 50).2.2 ((K36.rise (Q_pos _).le
   (Q_strictMono (by decide:510000001<1000000000)).le).trans (Grow.change h (EjS_cmp 50).1))
private lemma q3 (z:Playhouse) [z.OffBook]:
   Much Ceiling.v 1 z.dialG∧1≤ z.dialG:=by
 rw[z.dialG_eq]
 exact ⟨λ h=>Ej_gap (by decide:50<55) (Grow.change h (EjS_cmp 50).1),one_le_two.trans (Ej_two_le _)⟩
private lemma q6 {a b:Hy ℝ}(m:Ceiling.Mod a)
   (k:qL5 Ceiling.v b a):
   Ceiling.Mod (max b a):=by
 have h:Ceiling.Mod (max (b-a) 0):=Much.grow k
 rw[show max b a=max (b-a) 0+a by rw[←max_add_add_right,sub_add_cancel,zero_add]]
 exact h.add m
private lemma q4 (z:Playhouse) [z.OffBook]:Ceiling.Tiny z.tix:=by
 have a:1≤(z.n:Hy ℝ)+1:=le_add_of_nonneg_left (n115 z).2.le
 have l:Much Ceiling.v 1 ((z.n:Hy ℝ)+1):=Much.trans_grow (n115 z).1
   (K36.rise (n115 z).2.le (le_add_of_nonneg_right zero_le_one))
 rw[z.weather.2.2.2.2,sq]
 apply Grow.trans_much _ (K36.inv l)
 have p:=inv_nonneg.mpr (zero_le_one.trans a)
 exact K36.rise (mul_nonneg p p) (mul_le_of_le_one_right p (inv_le_one_of_one_le₀ a))
private abbrev b9:=p5 z.p (λ P=>Flyer P.toScenery) f rfl
variable {f}
set_option maxHeartbeats 850000 in
private lemma q2 [z.OffBook](fit:f.Fit) {j:jj5} {a:Sample->Σ P:Production,Flyer P.toScenery}
   (w:Rep j f.b9 a):
   ∀ᶠ i in base j,∀k:(a i).1.Lane,(a i).2.widths k≤(a i).1.wide:=by
 have u:Rep j z.p (λ i=>(a i).1):=(q5 w).1
 have n:Rep j z.n (λ i=>(a i).1.n):=rep_read _ _ _ _ _ _ _ (e9 (R5 u (λ t=>t.toScenery)))
 have h:=pm (phnat (α:=ℝ) n) (ps (R5 u (λ t=>t.dial.width)) (R5 u (λ t=>t.trim)))
 have b:Rep j (tyH z.p (λ P=>P.Lane)) (λ i=>(a i).1.Lane):=R5 u (λ t=>t.Lane)
 let k:=λ x:tyH z.p (λ P=>P.Lane)=>m5
   (p5 f.b9 (λ q=>q.1.Lane) x
     (WdB115.s5 z.p (λ P=>Flyer P.toScenery) f rfl (λ P=>P.Lane)).symm)
   (λ q=>q.1.2.widths q.2)
 have d:=Transfer.tr_all (tyH z.p (λ P=>P.Lane)) (λ i=>(a i).1.Lane)
   (λ x=>k x≤(z.n:Hy ℝ)*(z.widthTape-z.trim))
   (λ i x=>(a i).2.widths x≤(a i).1.wide) b (by
     intro x r y hy
     have p:=b5 (λ q=>q.1.Lane)
       (WdB115.s5 z.p (λ P=>Flyer P.toScenery) f rfl (λ P=>P.Lane)).symm (w.ri r) hy
     exact ple (R5 p (λ q=>q.1.2.widths q.2)) (h.ri r))
 exact d.mp (λ x=>(fit.widths x).2)
private abbrev f9:=Σ P:Production,Flyer P.toScenery
private def r7 (t:f9) (a b:ℝ):Prop:=
 t.1.toProgram.Retail∧t.2.Box ∧
   ∃i:t.1.Item,t.2.Print i.sku 0∧i.e=a∧i.h=b∧|i.e|≤(t.1.n:ℝ)^2∧|i.h|≤(t.1.n:ℝ)^2
private lemma r5 {t:f9} {a b:ℝ} (s:r7 t a b):Nonempty t.1.U:=by
 obtain⟨retail,box,i,q,_,_,ae,bh⟩:=s
 obtain⟨k,_⟩:=retail _ box i q ae bh
 exact ⟨k⟩
set_option maxHeartbeats 1150000 in
private lemma r8 [z.OffBook](fit:f.Fit) {r p a b:Hy ℝ}(s:f.Backed r p)
   (ea:a≤ max (r/z.par) 0) (pb:p/z.rent≤ b)
   (caps:0<(z.n:Hy ℝ)∧(0≤ a∧a≤ z.dialG^4)∧b≤ z.dialG^4 ∧
     |a|≤(z.n:Hy ℝ)^2∧|b|≤(z.n:Hy ℝ)^2)
   {j:jj5} {t:Sample->f9} {R P A B:Sample->ℝ}
   (w:Rep j f.b9 t) (hr:Rep j r R) (hp:Rep j p P) (ha:Rep j a A) (hb:Rep j b B):
   ∀ᶠ i in base j,r7 (t i) (A i) (B i):=by
 have d:Rep j z.p (λ i=>(t i).1):=(q5 w).1
 have n:Rep j z.n (λ i=>(t i).1.n):=rep_read _ _ _ _ _ _ _ (e9 (R5 d (λ q=>q.toScenery)))
 have q:=phnat (α:=ℝ) n
 have c:=pnp 4 (R5 d (λ g=>(g.dial.I.G:ℝ)))
 obtain⟨pos,ac,bc,ae,bh⟩:=caps
 have e:=(ple ha (pmax (pd hr (R5 d (λ g=>g.par))) (pz j))).mp ea
 have l:=(ple (pd hp (R5 d (λ g=>g.rent))) hb).mp pb
 have m:=(rep_truth (R5 (q8 (q8 w hr) hp) (λ g=>g.1.1.2.Backed g.1.2 g.2))).mp s
 have x:=(rep_truth (R5 d (λ g=>g.toProgram.Retail))).mp z.retail
 have y:=(rep_truth (R5 d (λ g=>Score g.theater.P g.K0))).mp z.score
 have u:=(rep_truth (R5 w (λ g=>g.2.Box))).mp fit.box
 have abs115 {a:Hy ℝ} {a':Sample->ℝ} (v:Rep j a a') (h:|a|≤(z.n:Hy ℝ)^2):
     ∀ᶠ i in base j,|a' i|≤((t i).1.n:ℝ)^2:=
   (((ple (pn (pnp 2 q)) v).mp (abs_le.mp h).1).and ((ple v (pnp 2 q)).mp
     (abs_le.mp h).2)).mono λ _ H=>abs_le.mpr H
 filter_upwards [x,y,u,q2 fit w,m,e,l,(plt (pz j) q).mp pos,
   (ple (pz j) ha).mp ac.1,(ple ha c).mp ac.2,(ple hb c).mp bc,abs115 ha ae,abs115 hb bh]
   with i retail score box wide backed ap bp positive al ah hi ab bb
 have:=score.laws
 obtain⟨it,pr,h₁,h₂⟩:=(t i).2.list positive wide backed ap bp ⟨al,ah⟩ hi
 exact ⟨retail,box,it,pr,h₁,h₂,h₁.symm ▸ ab,h₂.symm ▸ bb⟩
private abbrev r3 (f:Advert z) (start:z.Open):=
 p5 (cutH z.p (λ P=>Nonempty P.U)
   (by exact (std_truth _).symm.trans (congrArg std (eq_true start))))
   (λ t=>Flyer t.1.toScenery) f (by symm;apply cu5 _ _ _ (λ P:Production=>Flyer P.toScenery))
private lemma r6 {start:z.Open} {j:jj5} {x:Sample->Σ t:{P:Production//Nonempty P.U},Flyer t.1.toScenery}
   (w:Rep j (f.r3 start) x):
   Rep j f.b9 (λ i=>(⟨(x i).1.1,(x i).2⟩:f9)):=by
 have a:Rep j z.p (λ i=>(x i).1.1):=by
   have l:=(q5 w).1
   have e:=(ce5 z.p (λ P=>Nonempty P.U)
     (by exact (std_truth _).symm.trans (congrArg std (eq_true start)))).choose_spec
   exact e ▸ R5 l Subtype.val
 exact b5 (λ P=>Flyer P.toScenery) rfl a (q5 w).2
set_option maxHeartbeats 800000 in
private lemma r4 {start:z.Open} {e h:Hy ℝ} {j:jj5} {E H:Sample->ℝ}
   {x:Sample->Σ t:{P:Production//Nonempty P.U},Flyer t.1.toScenery}
   (w:Rep j (f.r3 start) x) (u:Rep j e E) (v:Rep j h H):
   Rep j (f.index e h start) (λ i=>letI:=(x i).1.2; (x i).1.1.index (x i).2 (E i) (H i)):=by
 unfold index
 exact WdB115.rr5 _ _ _ (q8 (q8 w u) v)
variable [z.OffBook]
set_option maxHeartbeats 1900000 in
theorem stock (fit:f.Fit) {e h r p:(Hy ℝ)}(s:f.Backed r p)
   (me:Ceiling.Mod e) (mh:Ceiling.Mod h)
   (er:(qL5 Ceiling.v e (r / z.par))) (ph:(qL5 Ceiling.v (p / z.rent) h)):
   f.Stock e h:=by
 let a:=max (min e (r / z.par)) 0
 let b:=max (p / z.rent) h
 have ea:a≤ max (r / z.par) 0:=max_le_max (min_le_right ..) le_rfl
 have pb:p / z.rent≤ b:=le_max_left ..
 have mm:0≤ a∧Ceiling.Mod a∧Ceiling.Mod b:=by
   refine ⟨le_max_right _ _,B35.down (show Ceiling.Mod |e| from me.abs) (le_max_right _ _) ?_,
     q6 mh ph⟩
   exact max_le ((min_le_left ..).trans (le_abs_self _)) (abs_nonneg _)
 have gap:(qL5 Ceiling.v (max (e - a) (b - h)) 0):=by
   refine B35.bound (g:=Ceiling) (c:=max (e-r/z.par) 0+max (p/z.rent-h) 0)
     (Scale.Tiny.add er ph) ?_
   rw[sub_zero]
   apply max_le
   · have m:e-a≤ max (e-r/z.par) 0:=by
       apply sub_le_iff_le_add.mpr
       have l:min e (r/z.par)≤ a:=le_max_left _ _
       rcases le_total e (r/z.par) with g|g
       · rw[min_eq_left g] at l
         exact l.trans (le_add_of_nonneg_left (le_max_right _ _))
       · rw[min_eq_right g] at l
         exact sub_le_iff_le_add.mp ((sub_le_sub_left l _).trans (le_max_left _ _))
     exact m.trans (le_add_of_nonneg_right (le_max_right _ _))
   · have m:b-h=max (p/z.rent-h) 0:=by rw[show b=max (p/z.rent) h from rfl,← max_sub_sub_right,sub_self]
     rw[m]
     exact le_add_of_nonneg_left (le_max_right _ _)
 have caps:(0 < (z.n:(Hy ℝ)))∧(0≤ a∧a≤ z.dialG^4) ∧
     b≤ z.dialG^4∧|a|≤(z.n:(Hy ℝ))^2∧|b|≤(z.n:(Hy ℝ))^2:=by
   obtain⟨v,n⟩:=n115 z
   obtain⟨w,d⟩:=q3 z
   have D:=le_self_pow₀ d (by decide:4≠0)
   have k:=v.abs_lt
   rw[abs_one,abs_of_pos n] at k
   have N:=le_self_pow₀ k.le (by decide:2≠0)
   exact ⟨n,⟨mm.1,(B35.far mm.2.1 w (zero_lt_one.trans_le d)).le.trans D⟩,
     (B35.far mm.2.2 w (zero_lt_one.trans_le d)).le.trans D,
     (B35.far (show Ceiling.Mod |a| from mm.2.1.abs) v n).le.trans N,
     (B35.far (show Ceiling.Mod |b| from mm.2.2.abs) v n).le.trans N⟩
 let loss:=max (e - a) (b - h)+z.tix
 have low:(qL5 Ceiling.v loss 0):=by
   have y:=B35.plus (g:=Ceiling) gap (B35.bound (g:=Ceiling) (q4 z) (sub_zero z.tix).le)
   rwa [zero_add] at y
 suffices z.Open∧∀start,
     f.Print (f.index e h start) ∧
     e - z.rate (f.index e h start)≤ loss∧z.fee (f.index e h start) - h≤ loss by
   obtain⟨start,check⟩:=this
   obtain⟨q,ea',pb'⟩:=check start
   exact ⟨start,q,B35.move (g:=Ceiling) low (by rw[sub_zero];exact ea'),
     B35.move (g:=Ceiling) low (by rw[sub_zero];exact pb')⟩
 have start:z.Open:=by
   obtain⟨j,t,g⟩:=xh5 (z5 (z5 (z5 (z5 f.b9 r) p) a) b)
   obtain⟨d,k⟩:=pr9 g
   obtain⟨m,q⟩:=pr9 d
   obtain⟨u,l⟩:=pr9 m
   obtain⟨w,o⟩:=pr9 u
   apply (rep_truth (R5 (q5 w).1 (λ P=>Nonempty P.U))).mpr
   exact (r8 fit s ea pb caps w o l q k).mono λ _ y=>r5 y
 refine ⟨start,λ st=>?_⟩
 obtain⟨j,t,g⟩:=exists_rep_hy
   (z5 (z5 (z5 (z5 (z5 (z5 (f.r3 st) e) h) r) p) a) b)
 obtain⟨d,k⟩:=pr9 g
 obtain⟨m,q⟩:=pr9 d
 obtain⟨u,l⟩:=pr9 m
 obtain⟨w,o⟩:=pr9 u
 obtain⟨w₀,hh⟩:=pr9 w
 obtain⟨w₁,he⟩:=pr9 w₀
 have fl:=r6 w₁
 have pc:=r4 w₁ he hh
 have pr:=b5 (λ t=>t.1.U)
   (WdB115.s5 z.p (λ P=>Flyer P.toScenery) f rfl (λ P=>P.U)).symm fl pc
 have zp:=(q5 fl).1
 have pr':=b5 (λ P=>P.U) rfl zp pc
 have e₀:=R5 pr' (λ t=>(t.1.item t.2).e)
 have h₀:=R5 pr' (λ t=>(t.1.item t.2).h)
 have ch:=R5 pr (λ t=>t.1.2.Print (t.1.1.item t.2).sku t.1.1.tix)
 have lo:=pa (pmax (ps he q) (ps k hh)) (R5 zp (λ P=>P.tix))
 apply (Transfer.tr_and _ _ _ _ (rep_truth ch)
   (Transfer.tr_and _ _ _ _ (ple (ps he e₀) lo) (ple (ps h₀ hh) lo))).mpr
 filter_upwards [r8 fit s ea pb caps fl o l q k] with i y
 obtain⟨retail,box,it,hp,ha,hb,ae,bh⟩:=y
 letI:=(t i).1.1.1.1.1.1.1.2
 rw[←ha,←hb]
 exact (t i).1.1.1.1.1.1.1.1.toProgram.index_spec retail box hp ae bh _ _
end Advert
end
-- OAI.NumberTheory.EllipticRank.Ambient.Gallery.Cable
section
open Gate Gems FQ HX
namespace Playhouse
variable (z:Playhouse)
def Path:NSA.Obj.{0}:=(tyH (z.p) (λ P=>P.Path))
def stepIn (j:z.Pod):z.Path:=(WdB115.r5 (p5 (z.p) (λ P=>P.Pad) (j) (by first | rfl | simp only[mc5,mk5,mi5])) (λ ρ=>ρ.1.Path) (λ ρ=>.inl ρ.2) (by first | rfl | exact (WdB115.s5 z.p (λ P=>P.Pad) j rfl (λ P=>P.Path)).symm))
def stepOut (j:z.Pod):z.Path:=(WdB115.r5 (p5 (z.p) (λ P=>P.Pad) (j) (by first | rfl | simp only[mc5,mk5,mi5])) (λ ρ=>ρ.1.Path) (λ ρ=>.inr ρ.2) (by first | rfl | exact (WdB115.s5 z.p (λ P=>P.Pad) j rfl (λ P=>P.Path)).symm))
abbrev here:=z.stepIn 0
abbrev there:=z.stepOut 0
lemma paths (a:z.Path):
   (∃j,a=z.stepIn j)∨(∃j,a=z.stepOut j):=by
 exact WdB109.sum_paths z.p (λ P=>P.Pad) (I:=z.Pod) (J:=z.Path) rfl rfl a
instance:HFinite z.Path:=
 (WdB109.sum_count z.p (λ P=>P.Pad) (I:=z.Pod) (J:=z.Path) rfl rfl inferInstance).1
instance path_small (v:View):v.level.Small z.Path where
 finite:=inferInstance
 mod:=by
   have e:hcard z.Path=hcard z.Pod+hcard z.Pod:=
     (WdB109.sum_count z.p (λ P=>P.Pad) (I:=z.Pod) (J:=z.Path) rfl rfl inferInstance).2
   rw[e,hnatCast_add]
   exact (z.pod_small v).mod.add (z.pod_small v).mod
instance:View.mid.level.Small z.Path:=z.path_small .mid
instance:View.high.level.Small z.Path:=z.path_small .high
end Playhouse
namespace Advert
variable {z:Playhouse}(f:Advert z)
def width (a:z.Path):(Hy ℝ):=(m5 (p5 (p5 (z.p) (λ P=>Flyer P.toScenery) (f) (by first | rfl | simp only[mc5,mk5,mi5])) (λ ρ=>ρ.1.Path) (a) (by first | rfl | exact (WdB115.s5 z.p (λ P=>Flyer P.toScenery) f rfl (λ P=>P.Path)).symm)) (λ ρ=>ρ.1.2.span ρ.2))
open ShelfModel Filter
private lemma r2 {j:jj5} {a:Sample->f9}(w:Rep j f.b9 a):
   Rep j f.x (λ i=>(a i).2.x):=by
 have b:Rep j z.Pod (λ i=>(a i).1.Pad):=R5 (q5 w).1 (λ t=>t.Pad)
 have e:Arr z.Pod (fixed ℝ)=m5 z.p (λ P=>P.Pad->ℝ):=
   (rep_arr b (rep_std j ℝ)).unique (R5 (q5 w).1 _)
 exact WdB115.rr5 (s:=f.b9) (λ q=>q.1.Pad->ℝ) (λ q=>q.2.x) (I:=Arr z.Pod (fixed ℝ))
   (e.trans (WdB115.s5 z.p (λ P=>Flyer P.toScenery) f rfl (λ P=>P.Pad->ℝ)).symm) w
private lemma s7 {j:jj5} {a:Sample->f9}(w:Rep j f.b9 a)
   {k:z.Pod} {u:∀i,(a i).1.Pad} (v:Rep j k u):
   Rep j (f.width (z.stepOut k)) (λ i=>(a i).2.span (.inr (u i))):=by
 have l:=b5 (λ P=>P.Pad) rfl (q5 w).1 v
 have d:Rep j (z.stepOut k) (λ i=>(Sum.inr (u i):(a i).1.Path)):=by
   unfold Playhouse.stepOut
   exact WdB115.rr5 _ _ _ l
 exact R5 (b5 (λ t=>t.1.Path)
   (WdB115.s5 z.p (λ P=>Flyer P.toScenery) f rfl (λ P=>P.Path)).symm w d)
   (λ q=>q.1.2.span q.2)
private lemma s5 {j:jj5} {a:Sample->f9}(w:Rep j f.b9 a):
   Rep j (0:z.Pod) (λ i=>(0:(a i).1.Pad)):=
 WdB115.rr5 (s:=z.p) (λ t=>t.Pad) (λ t=>0) rfl (q5 w).1
@[simp] lemma width_in (j):f.width (z.stepIn j)=f.x j:=by
 obtain⟨m,t,g⟩:=xh5 (p5 f.b9 (λ a=>a.1.Pad) j
   (WdB115.s5 z.p (λ P=>Flyer P.toScenery) f rfl (λ P=>P.Pad)).symm)
 obtain⟨w,d⟩:=q5 g
 have p:=(q5 w).1
 have b:Rep m z.Pod (λ i=>(t i).1.1.Pad):=R5 p (λ a=>a.Pad)
 have v:Rep m (z.stepIn j) (λ i=>(Sum.inl (t i).2:(t i).1.1.Path)):=by
   unfold Playhouse.stepIn
   exact WdB115.rr5 _ _ _ (b5 (λ P=>P.Pad) rfl p d)
 have q:=b5 (λ a=>a.1.Path)
   (WdB115.s5 z.p (λ P=>Flyer P.toScenery) f rfl (λ P=>P.Path)).symm w v
 exact (R5 q (λ a=>a.1.2.span a.2)).unique (rep_ieval b (rep_std m ℝ) (f.r2 w) d)
@[simp] lemma width_here:f.width z.here=f.x 0:=f.width_in 0
@[simp] lemma width_there:f.width z.there=f.y:=by
 obtain⟨m,t,w⟩:=xh5 f.b9
 have r:=f.s7 w (f.s5 w)
 simp only[Flyer.span,Scenery.format,ite_true] at r
 exact r.unique (R5 w (λ q=>q.2.y))
lemma width_empty {j} (ne:j≠0):f.width (z.stepOut j)=0:=by
 obtain⟨m,t,g⟩:=xh5 (p5 f.b9 (λ a=>a.1.Pad) j
   (WdB115.s5 z.p (λ P=>Flyer P.toScenery) f rfl (λ P=>P.Pad)).symm)
 obtain⟨w,d⟩:=q5 g
 apply ((f.s7 w d).eq_iff (pz m)).mpr
 exact ((Transfer.tr_not _ _ (d.eq_iff (f.s5 w))).mp ne).mono λ _ h=>by
   simp[Flyer.span,Scenery.format,h]
end Advert
section
universe u v
variable {A:Type u}
private lemma s8 {J:Probe} {s:J->Hy A}(F:A->Type v)(f:∀a,F a)
   {I:J->Obj.{v}} {e:∀j,I j=m5 (s j) F} (h:Plot s):
   Plot (λ j=>WdB115.r5 (s j) F f (e j)):=by
 change IsInternal (λ j=>ibox (WdB115.r5 (s j) F f (e j)))
 have eq:(λ j=>ibox (WdB115.r5 (s j) F f (e j))) =
     λ j=>Lift.map (λ t=>(⟨F t,f t⟩:GermKit.D)) (s j):=by
   funext j
   obtain⟨k,a,r⟩:=xh5 (s j)
   have u:=WdB115.rr5 F f (e j) r
   exact (rep_ibox u.type u).unique (Lift.rep_map _ r)
 rw[eq]
 exact (Lift.plot_map _ h).internal
private lemma s3 {J:Probe} {s:J->Hy A}(F:A->Type v)
   {I:J->Obj.{v}} {x:∀j,I j} {e:∀j,I j=m5 (s j) F} (h:Plot s) (t:Plot x):
   Plot (λ j=>p5 (s j) F (x j) (e j)):=by
 classical
 by_cases q:Nonempty J
 · have ne:Nonempty (Sigma F):=by
     obtain⟨i⟩:=q
     obtain⟨k,a,_⟩:=xh5 (p5 (s i) F (x i) (e i))
     obtain⟨w,_⟩:=Filter.nonempty_of_mem (Filter.univ_mem (f:=OAI.NumberTheory.RankCircuits.NSA.base k))
     exact ⟨a w⟩
   let g:=λ a (u:GermKit.D.{v})=>if d:u.type=F a then
     (⟨a,cast d u.val⟩:Sigma F) else Classical.choice ne
   have eq:(λ j=>p5 (s j) F (x j) (e j)) =
       (λ j=>Lift.map₂ g (s j) (ibox (x j))):=by
     funext j
     obtain⟨m,k,c,hc,hx⟩:=(V5 (s j) F (x j) (e j)).choose_spec
     have r:Rep k (s j) (λ i=>(c i).1):=m ▸ R5 hc Sigma.fst
     have l:=Lift.rep_map₂ g r (rep_ibox hx.type hx)
     apply (hc.eq_iff l).mpr
     exact ef5 λ i=>by simp[g]
   rw[eq]
   exact Lift.plot_map₂ g h (plot_ibox t)
 · change IsInternal (λ j=>ibox (p5 (s j) F (x j) (e j)))
   have eq:(λ j=>ibox (p5 (s j) F (x j) (e j))) =
       λ _:J=>std (⟨PUnit,PUnit.unit⟩:GermKit.D.{max u v}):=
     funext λ j=>(q ⟨j⟩).elim
   rw[eq]
   exact isInternal_const _ _
end
namespace Run
open ShelfModel Transfer.Prog
variable (z:Run)
private lemma s9:z.feed.shapes=m5 z.p (λ P=>P.Shape):=by
 obtain⟨j,t,h⟩:=xh5 z.p
 have f:Rep j z.feed.f (λ i=>(t i).frame):=R5 h Production.frame
 exact (rep_readType _ _ _ _ (e9 f)).unique (R5 h (λ P=>P.Shape))
private abbrev s6:=p5 z.p (λ P=>P.Shape) z.String.val z.s9
private abbrev pl9 (q:Σ P:Production,P.Shape):=q.1.Panel q.2
private abbrev t9:=p5 z.s6 pl9 z.panel rfl
private abbrev tw9:=Σ q:Σ P:Production,P.Shape,pl9 q
private lemma s4 {j:jj5} {T:Sample->tw9}(h:Rep j z.t9 T):
   Rep j z.Voices (λ i=>(T i).2.T):=R5 h (λ q=>q.2.T)
private lemma s2.{u}(g:Production->Type u):
   m5 z.t9 (λ q=>g q.1.1)=m5 z.p g:=
 (WdB115.s5 z.s6 pl9 z.panel rfl (λ q=>g q.1)).trans
   (WdB115.s5 z.p (λ P=>P.Shape) z.String.val z.s9 g)
private lemma k9 {j:jj5} {T:Sample->tw9}(h:Rep j z.t9 T):
   Rep j z.p (λ i=>(T i).1.1):=(q5 (q5 h).1).1
private lemma t7 {j:jj5} {T:Sample->tw9}(h:Rep j z.t9 T):
   Rep j z.feed.f (λ i=>(T i).1.1.frame):=R5 (z.k9 h) Production.frame
private lemma t5:z.feed.shapes=m5 z.t9 (λ t=>t.1.1.Shape):=
 z.s9.trans (z.s2 (λ P=>P.Shape)).symm
private abbrev t8:z.feed.shapes:=
 WdB115.r5 z.t9 (λ q=>q.1.1.Shape) (λ q=>q.2.Sock) z.t5
private lemma sr9 {j:jj5} {T:Sample->tw9}(h:Rep j z.t9 T):
   Rep j z.t8 (λ i=>(T i).2.Sock):=
 WdB115.rr5 (λ q=>q.1.1.Shape) (λ q=>q.2.Sock) z.t5 h
theorem sock_vol:
   m5 z.t9 (λ t=>t.2.Sock.vol)=z.strings*(z.view.volume+z.view.volume):=by
 obtain⟨j,t,h⟩:=xh5 z.t9
 have v:Rep j z.view.volume (λ i=>((t i).1.1.Stereo (t i).1.1.shard).vol):=
   R5 (z.k9 h) (λ P=>(P.Stereo P.shard).vol)
 apply ((R5 h (λ q=>q.2.Sock.vol)).eq_iff
   (pm (phnat (rep_hcard (z.s4 h))) (pa v v))).mpr
 exact ef5 λ i=>by
   unfold Production.Panel.Sock
   exact (Shape.vol_pi (λ _:(t i).2.T=>(t i).1.1.Satchel)).trans
     ((Gate.FSum.const (I:=(t i).2.T) (t i).1.1.Satchel.vol).trans
       (congrArg (λ b:ℝ=>(Nat.card (t i).2.T:ℝ)*b) (Shape.vol_prod ..)))
abbrev Sock:z.Reg:=
 ⟨z.t8,by
   unfold FQ.Input.Active
   have e:z.feed.vol z.t8=m5 z.t9 (λ q=>q.2.Sock.vol):=by
     obtain⟨j,t,h⟩:=xh5 z.t9
     have v:Rep j (z.feed.vol z.t8) (λ i=>(t i).2.Sock.vol):=
       rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (e9 (z.t7 h)) (z.sr9 h))
     exact v.unique (R5 h (λ q=>q.2.Sock.vol))
   rw[e,z.sock_vol]
   exact z.strings_spec.2.2.mul (z.view.dimensions.2.2.2.add z.view.dimensions.2.2.2)⟩
private lemma t3:z.feed.Map z.Sock z.String=m5 z.t9 (λ t=>t.2.Sock.Hom t.1.2):=by
 obtain⟨j,t,h⟩:=xh5 z.t9
 have p:Rep j z.String.val (λ i=>(t i).1.2):=(q5 (q5 h).1).2
 have r:Rep j (z.feed.Map z.Sock z.String) (λ i=>(t i).2.Sock.Hom (t i).1.2):=
   rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _
     (models_push _ _ _ _ _ _ _ (e9 (z.t7 h)) (z.sr9 h)) p)
 exact r.unique (R5 h _)
private lemma t6:z.feed.Ore z.Sock=m5 z.t9 (λ t=>t.1.1.Ore t.2.Sock):=by
 obtain⟨j,t,h⟩:=xh5 z.t9
 have r:Rep j (z.feed.Ore z.Sock) (λ i=>(t i).1.1.Ore (t i).2.Sock):=
   rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ (e9 (z.t7 h)) (z.sr9 h))
 exact r.unique (R5 h _)
private abbrev t4 (a:z.Path):=
 p5 z.t9 (λ t=>t.1.1.Path) a (z.s2 (λ P=>P.Path)).symm
private abbrev t2 (k:z.Ticket):=
 p5 z.t9 (λ t=>t.1.1.U) k (z.s2 (λ P=>P.U)).symm
def spool (a:z.Path):z.Via z.Sock z.String:=
 WdB115.r5 (z.t4 a) (λ q=>q.1.2.Sock.Hom q.1.1.2) (λ q=>q.1.2.spool q.2)
   (z.t3.trans (WdB115.s5 z.t9 (λ q=>q.1.1.Path) a
     (z.s2 (λ P=>P.Path)).symm (λ q=>q.2.Sock.Hom q.1.2)).symm)
def lot (k:z.Ticket):z.Pool z.Sock:=
 WdB115.r5 (z.t2 k) (λ q=>q.1.1.1.Ore q.1.2.Sock) (λ q=>q.1.2.lot q.2)
   (z.t6.trans (WdB115.s5 z.t9 (λ q=>q.1.1.U) k
     (z.s2 (λ P=>P.U)).symm (λ q=>q.1.1.Ore q.2.Sock)).symm)
private lemma u9 {u:Input} {a:u.Reg} {j:jj5} {f:Sample->Frame}
   (h:Rep j u.f f) {A:∀i,Gems.Shape (f i).g} (k:Rep j a.1 A)
   {x:u.Ore a} {X:∀i,Gems.Bundle (f i).C (A i)} (l:Rep j x X):
   Rep j (u.countOre x) (λ i=>((X i).l.size:ℝ)):=
 rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (e9 h) k) l)
set_option maxHeartbeats 1200000 in
lemma lot_fine (k):z.feed.Fine (z.lot k):=by
 have e:z.feed.countOre (z.lot k)=z.strings:=by
   obtain⟨j,t,g⟩:=xh5 (z.t2 k)
   have h:Rep j z.t9 (λ i=>(t i).1):=(q5 g).1
   have w:Rep j (z.lot k) (λ i=>(t i).1.2.lot (t i).2):=by
     unfold lot
     exact WdB115.rr5 _ _ _ g
   have v:Rep j (z.feed.countOre (z.lot k))
       (λ i=>(((t i).1.2.lot (t i).2).l.size:ℝ)):=
     u9 (u:=z.feed) (a:=z.Sock) (x:=z.lot k)
       (f:=λ i=>(t i).1.1.1.frame) (A:=λ i=>(t i).1.2.Sock)
       (X:=λ i=>(t i).1.2.lot (t i).2) (z.t7 h) (z.sr9 h) w
   apply (v.eq_iff (phnat (rep_hcard (z.s4 h)))).mpr
   exact ef5 λ i=>by
     letI:=Fintype.ofFinite (t i).1.2.T
     rw[Nat.card_eq_fintype_card]
     rfl
 unfold FQ.Input.Fine
 rw[e]
 exact z.strings_spec.2.2
abbrev cable (k:z.Ticket):z.C.Zone z.Sock:=z.press.useOre _ (z.lot_fine k)
theorem legal_cable:Legal z.cable:=by
 have k:Legal z.lot:=by
   refine legal_fun λ J x h=>?_
   unfold lot
   exact s8 _ _ (s3 _ (legal_auto z.t9 J) h)
 exact legal_fun λ J x h=>((z.press.legal_useOre.map (legal_auto z.Sock J)).app (k.map h)).app
   (plot_proof (λ i=>z.lot_fine (x i)))
abbrev pull:z.Via z.Sock z.String:=z.spool z.here
abbrev push:z.Via z.Sock z.String:=z.spool z.there
abbrev both:z.Via z.Sock (Knobs.prod z.String z.String):=
 z.pull.pair z.push
end Run
end
-- OAI.NumberTheory.EllipticRank.Ambient.Offers.Balcony
section
namespace Playhouse
variable (z:Playhouse)
lemma nv:(qM5 Ceiling.v 1 ((z.n:(Hy ℝ)))):=
 (Advert.n115 z).1
lemma np:0 < (z.n:(Hy ℝ)):=(Advert.n115 z).2
lemma coeff_eq:z.coeff=z.K0 / 100000000:=by
 obtain⟨j,a,w⟩:=xh5 z.p
 have v:Rep j z.K0 (λ i=>(a i).K0):=
   Transfer.Prog.rep_read _ _ _ _ _ _ _ (e9 (R5 w (λ t=>t.toScenery)))
 exact (R5 w (λ P=>P.coeff)).unique (pd v (rep_std j (100000000:ℝ)))
lemma coefficient:(OAI.NumberTheory.RankCircuits.Growth.Grow 2 z.coeff 1):=by
 rw[z.coeff_eq]
 apply Grow.trans _ z.facts.2.2.2.2
 apply Grow.of_abs_le
 rw[abs_div,abs_of_pos (by norm_num:0<(100000000:Hy ℝ))]
 exact div_le_self (abs_nonneg _) (by norm_num)
variable (s:Slot)
lemma order_pos:0 < s.m z.n:=by
 have m:0<(s.m z.n:Hy ℝ):=(mul_pos z.np s.t_pos).trans_le (s.m_bounds z.n).1
 obtain⟨j,t,h⟩:=xh5 (s.m z.n)
 exact (plt (pz j) h).mpr (((plt (pz j) (phnat h)).mp m).mono λ _ q=>Nat.cast_pos.mp q)
def dep:=(s.m z.n:(Hy ℝ)) / z.n
lemma dep_eq:(qE5 Ceiling.v (dep z s) s.t):=by
 have m:=s.m_bounds z.n
 have a:s.t≤ dep z s:=(le_div_iff₀' z.np).mpr m.1
 have b:=(div_le_div_of_nonneg_right m.2.le z.np.le)
 rw[add_div,mul_div_cancel_left₀ _ z.np.ne'] at b
 change dep z s≤_ at b
 apply Grow.trans_much _ (K36.inv z.nv)
 apply Grow.of_abs_le
 rw[abs_of_nonneg (sub_nonneg.mpr a),abs_of_pos (inv_pos.mpr z.np)]
 rw[one_div] at b
 linarith only [b]
variable [z.OffBook]
private lemma f115:Much Ceiling.v 1 z.fader:=by
 rw[z.fader_eq]
 exact λ h=>Ej_gap (by decide:50<75) (Grow.change h (EjS_cmp 50).1)
lemma wax:1≤ z.fader∧Ceiling.Tiny (z.fader^6 / z.n):=by
 rw[z.fader_eq,z.facts.2.1]
 refine ⟨one_le_two.trans (Ej_two_le _),?_⟩
 have b:Much (Ej 75) 1 (Q 1000000000):=Much.trans_grow (Ej_trigger 75).2.2
   (K36.rise (Q_pos _).le (Q_strictMono (by decide:510000001<1000000000)).le)
 have l:Much (Ej 75) (Ej 75^6) (Q 1000000000):=(K36.pow (K36.same _) 6).trans_much b
 intro t
 have u:Grow (Ej 75) (Ej 50) 1:=Grow.base_of_le (by
   rw[abs_of_pos (zero_lt_two.trans_le (Ej_two_le 50)),abs_of_pos (zero_lt_two.trans_le (Ej_two_le 75))]
   exact le_of_not_gt λ k=>Ej_gap (by decide:50<75) (Grow.base_of_le (by
     rw[abs_of_pos (zero_lt_two.trans_le (Ej_two_le 50)),abs_of_pos (zero_lt_two.trans_le (Ej_two_le 75))]
     exact k.le)))
 have h:=(Grow.change (Grow.change t (EjS_cmp 50).1) u).mul (Grow.refl (Q 1000000000))
 rw[one_mul,div_mul_cancel₀ _ (Q_pos _).ne'] at h
 exact l h
private lemma u7 {d x:Hy ℝ}(dg:1≤ d)(hp:1≤ x)(ld:hlog d≤ x/2):
   0≤ d*hexp (-x)∧d*hexp (-x)≤(x/2)⁻¹:=by
 revert dg hp ld
 open Pin21 in
   refine (ask (ad (ad start d) x) _).use ?_
 rintro ⟨⟨_,d⟩,x⟩ dg hp ld
 have p:0<d:=by linarith
 have q:0<x/2:=by linarith
 refine ⟨mul_nonneg p.le (Real.exp_pos _).le,?_⟩
 calc
   _=Real.exp (Real.log d-x):=by rw[sub_eq_add_neg,Real.exp_add,Real.exp_log p]
   _≤ Real.exp (-(x/2)):=Real.exp_le_exp.mpr (by linarith)
   _≤_:=by rw[Real.exp_neg];exact inv_anti₀ q (by linarith only [Real.add_one_le_exp (x/2)])
lemma glitter_decay:Ceiling.Tiny (z.k.dg*hexp (-z.fader)):=by
 have h:Ceiling.Mod (hlog z.k.dg):=by
   have r:Q 200000000≤ Ej 50:=(Q_strictMono (by decide:200000000<510000000)).le.trans
     ((Ej_trigger 50).2.1.symm.le.trans (Ej_trigger 50).1)
   exact ((Grow.change z.size.log_dg (QS_cmp 200000000).1).change (Grow.base_of_le
     (by rw[abs_of_pos (Q_pos _),abs_of_pos (zero_lt_two.trans_le (Ej_two_le _))];exact r))).change
     (EjS_cmp 50).2
 have p:0<z.fader:=zero_lt_one.trans_le z.wax.1
 have k:Much Ceiling.v 1 (z.fader/2):=by
   intro a
   apply z.f115
   have j:=Grow.add (Grow.refl (g:=Ceiling.v) (z.fader/2)) (Grow.refl (z.fader/2))
   rw[add_halves] at j
   exact j.trans a
 have b:=u7 z.k.dg_ge z.wax.1 (B35.far h k (half_pos p)).le
 exact Grow.trans_much (K36.rise b.1 b.2) (K36.inv k)
def tax (D:(Hy ℝ)):=
 (s.m z.n:(Hy ℝ))*s.ell+D*s.m z.n*hexp (-z.fader)
lemma tax_value (hs:s.Mod Ceiling) {D}(hD:|D|≤ z.k.dg):
   (qE5 Ceiling.v (tax z s D / z.n) s.mu):=by
 rw[show tax z s D / z.n =
   dep z s*s.ell+dep z s*(D*hexp (-z.fader)) by unfold tax dep;ring]
 have t:Ceiling.Mod s.ell:=B35.down Ceiling.mod_one s.ell_pos.le s.ell_lt.le
 have d:Ceiling.Mod (dep z s):=B35.approx (dep_eq z s) hs.2.2
 have m:Ceiling.Tiny (D*hexp (-z.fader)):=by
   apply Grow.trans_much _ z.glitter_decay
   apply Grow.of_abs_le
   rw[abs_mul,abs_mul]
   exact mul_le_mul_of_nonneg_right (hD.trans (le_abs_self _)) (abs_nonneg _)
 have h:qE5 Ceiling.v
     (dep z s*(D*hexp (-z.fader))) 0:=by
   unfold qE5
   rw[sub_zero,mul_comm]
   exact Scale.Tiny.mul_mod m d
 have q:=(AlmostEq.mul_right (dep_eq z s) t).add h
 rw[add_zero] at q
 exact q
def amp:=s.a⁻¹ - s.b⁻¹
def trouble:=hlog (2 / s.ell)
lemma amp_mod (hs:s.Mod Ceiling):
   Ceiling.Mod (amp s)∧Ceiling.Mod (amp s / s.ell)∧Ceiling.Mod (amp s*trouble s):=by
 have u:0<amp s:=sub_pos.mpr ((inv_lt_inv₀ s.b_pos s.a_pos).mpr s.lt)
 have v:amp s≤ s.ell/s.a:=by
   apply le_of_mul_le_mul_left _ s.t_pos
   rw[←mul_div_assoc]
   exact s.nu_bounds.2
 have e:0≤ trouble s:=nonneg_of_mul_nonneg_right
   (show 0≤ s.t*s.nu*trouble s from s.self_pos.le) (mul_pos s.t_pos s.nu_pos)
 refine ⟨B35.down hs.2.1 u.le (sub_le_self _ (inv_nonneg.mpr s.b_pos.le)),
   B35.down hs.2.1 (div_nonneg u.le s.ell_pos.le) ?_,
   B35.down ((B35.twoMod Ceiling).mul hs.2.1) (mul_nonneg u.le e) ?_⟩
 · rw[div_le_iff₀ s.ell_pos,mul_comm,←div_eq_mul_inv]
   exact v
 · apply le_of_mul_le_mul_left _ s.t_pos
   apply le_of_mul_le_mul_left _ s.t_pos
   rw[←mul_assoc s.t (amp s),←mul_assoc s.t 2,←div_eq_mul_inv]
   rw[← mul_assoc s.t (s.t*amp s)]
   exact s.self_bounds.2
def due (w d:(Hy ℝ)):=
 (s.m z.n:(Hy ℝ))*amp s *
   (w+s.m z.n*(d+z.coeff*trouble s)+z.coeff*(z.fader)^6 / s.ell)
lemma due_value (hs:s.Mod Ceiling) {d}(md:Ceiling.Mod d)
   {w y} (my:Ceiling.Mod y) (h:(qE5 Ceiling.v (w / z.n) y)):
   (qE5 Ceiling.v (due z s w d / (z.n:(Hy ℝ))^2) (y*s.nu+z.coeff*s.self+s.t*s.nu*d)):=by
 let k:=amp s*d+amp s*trouble s*z.coeff
 have m:=amp_mod s hs
 have mt:Ceiling.Mod s.t:=hs.2.2
 have l:=dep_eq z s
 have ml:Ceiling.Mod (dep z s):=B35.approx l mt
 have mc:Ceiling.Mod z.coeff:=z.coefficient.weaken
 have mk:Ceiling.Mod k:=(m.1.mul md).add (m.2.2.mul mc)
 have small:qE5 Ceiling.v
     ((amp s / s.ell)*z.coeff*((z.fader)^6/z.n)) 0:=by
   unfold qE5
   rw[sub_zero,mul_comm]
   exact Scale.Tiny.mul_mod z.wax.2 (m.2.1.mul mc)
 rw[show due z s w d / (z.n:(Hy ℝ))^2=dep z s*((w/z.n)*amp s+dep z s*k +
       (amp s / s.ell)*z.coeff*((z.fader)^6/z.n)) by unfold k due dep;ring,
   show y*s.nu+z.coeff*s.self+s.t*s.nu*d =
     s.t*(y*amp s+s.t*k+0) by unfold k trouble amp Slot.self Slot.nu;ring]
 have F:=((AlmostEq.mul_right h m.1).add (AlmostEq.mul_right l mk)).add small
 exact AlmostEq.mul l F ml (B35.approx F (((my.mul m.1).add (mt.mul mk)).add Ceiling.mod_zero))
end Playhouse
end
-- OAI.NumberTheory.EllipticRank.Ambient.Offers.Aisle
section
namespace Playhouse
variable (z:Playhouse)
private lemma u8 {j:jj5} {a:ss5->Production}(w:Rep j z.p a):
   Rep j z.n (λ i=>(a i).n):=Transfer.Prog.rep_read _ _ _ _ _ _ _ (e9 (R5 w (λ t=>t.toScenery)))
lemma unit_par (w):z.rods*w / z.par=w / z.n:=by
 obtain⟨j,a,t⟩:=xh5 (z5 z.p w)
 obtain⟨p,x⟩:=pr9 t
 apply ((pd (pm (R5 p (λ P=>P.rods)) x) (R5 p (λ P=>P.par))).eq_iff
   (pd x (phnat (z.u8 p)))).mpr
 exact ef5 λ i=>mul_div_mul_left _ _ (a i).1.rods_pos.ne'
lemma unit_rent (w):z.rods*w / z.rent=w / (z.n:(Hy ℝ))^2:=by
 obtain⟨j,a,t⟩:=xh5 (z5 z.p w)
 obtain⟨p,x⟩:=pr9 t
 apply ((pd (pm (R5 p (λ P=>P.rods)) x) (R5 p (λ P=>P.rent))).eq_iff
   (pd x (pnp 2 (phnat (z.u8 p))))).mpr
 exact ef5 λ i=>by
   rw[Scenery.rent,Scenery.par,mul_assoc,pow_two,mul_div_mul_left _ _ (a i).1.rods_pos.ne']
lemma rent_pos:0 < z.rent:=by
 obtain⟨j,a,t⟩:=xh5 z.p
 apply (plt (pz j) (R5 t (λ P=>P.rent))).mpr
 exact ((plt (pz j) (phnat (z.u8 t))).mp z.np).mono λ i h=>mul_pos (mul_pos (a i).rods_pos h) h
private lemma h9:StageSize.R≤ Ceiling:=by
 have t:Q 300000000≤ Ej 50:=(Q_strictMono (by decide:300000000<510000000)).le.trans
   ((Ej_trigger 50).2.1.symm.le.trans (Ej_trigger 50).1)
 exact Scale.le_def.mpr (((QS_cmp 300000000).1.change (Grow.base_of_le
   (by rw[abs_of_pos (Q_pos _),abs_of_pos (zero_lt_two.trans_le (Ej_two_le _))];exact t))).change (EjS_cmp 50).2)
lemma upper:
   1≤ z.bar∧StageSize.R.Mod z.bar ∧
   0≤ z.high.overhead∧Ceiling.Mod z.high.overhead:=by
 have a:=z.high.overhead_mod
 refine ⟨?_,?_,a.1,a.2.mono ((QS_strictMono.monotone (by decide:200000000≤300000000)).trans h9)⟩
 · rw[z.facts.1]; exact one_le_two.trans StageSize.R.two_le
 · rw[z.facts.1]; exact B35.selfMod _
lemma disc:0≤ z.k.rd∧StageSize.R.Mod z.k.rd:=by
 exact ⟨z.k.rd_nonneg,z.size.rd.mono (QS_strictMono.monotone (by decide:200000000≤300000000))⟩
end Playhouse
namespace Advert
variable {z:Playhouse}(f:Advert z)
def vsum:(Hy ℝ):=(m5 (p5 (z.p) (λ P=>Flyer P.toScenery) (f) (by first | rfl | simp only[mc5,mk5,mi5])) (λ ρ=>∑ j,ρ.2.u j))
def vo:(Hy ℝ):=(m5 (p5 (z.p) (λ P=>Flyer P.toScenery) (f) (by first | rfl | simp only[mc5,mk5,mi5])) (λ ρ=>ρ.2.v))
variable [z.OffBook]
lemma units:
   (qE5 Ceiling.v (f.vsum / z.n) f.total) ∧
   (qE5 Ceiling.v (f.vo / z.n) f.y):=by
 have p:=z.np
 have a:f.vsum / z.n=f.total - hcard z.Pod*(2*z.fold):=by
   obtain⟨j,a,w⟩:=xh5 f.b9
   have d:=(q5 w).1
   have q:=phnat (α:=ℝ) (z.u8 d)
   have k:Rep j z.Pod (λ i=>(a i).1.Pad):=R5 d (λ t=>t.Pad)
   have u:=R5 w (λ t=>∑ i,t.2.u i)
   have t:=R5 w (λ t=>∑ i,t.2.x i)
   apply ((pd u q).eq_iff (ps t (pm (phnat (rep_hcard k)) (pm (rep_std j (2:ℝ)) (R5 d (λ t=>t.fold)))))).mpr
   refine ((plt (pz j) q).mp p).mono λ i e=>?_
   rw[Finset.sum_div]
   simp only[Flyer.u,Scenery.raw,mul_div_cancel_left₀ _ e.ne',Finset.sum_sub_distrib]
   rw[Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card]
 have b:f.vo / z.n=f.y - 2*z.fold:=by
   obtain⟨j,a,w⟩:=xh5 f.b9
   have d:=(q5 w).1
   have q:=phnat (α:=ℝ) (z.u8 d)
   apply ((pd (R5 w (λ t=>t.2.v)) q).eq_iff (ps (R5 w (λ t=>t.2.y))
     (pm (rep_std j (2:ℝ)) (R5 d (λ t=>t.fold))))).mpr
   exact ((plt (pz j) q).mp p).mono λ i e=>mul_div_cancel_left₀ _ e.ne'
 have m:Ceiling.Mod (hcard z.Pod:Hy ℝ):=(z.pod_small .high).mod
 have g:Ceiling.Tiny z.fold:=by
   rw[z.weather.2.2.1]
   have d:=K36.inv z.f115
   apply Grow.trans_much _ d
   apply Grow.of_abs_le
   rw[abs_pow]
   exact pow_le_of_le_one (abs_nonneg _) (by rw[abs_of_pos (inv_pos.mpr (zero_lt_one.trans_le z.wax.1))];exact inv_le_one_of_one_le₀ z.wax.1) (by decide)
 have v:Ceiling.Tiny (2*z.fold):=by rw[mul_comm];exact Scale.Tiny.mul_mod g (B35.twoMod _)
 rw[a,b]
 constructor
 · change Ceiling.Tiny (f.total-hcard z.Pod*(2*z.fold)-f.total)
   rw[sub_right_comm,sub_self,zero_sub,mul_comm]
   exact Scale.Tiny.neg (Scale.Tiny.mul_mod v m)
 · change Ceiling.Tiny (f.y-2*z.fold-f.y)
   rw[sub_right_comm,sub_self,zero_sub]
   exact Scale.Tiny.neg v
variable {f}
omit [z.OffBook] in
lemma Fit.regional (h:f.Fit):
   f.s.Mod StageSize.R∧StageSize.R.Mod f.y:=by
 have m:StageSize.R.Mod z.master:=z.upper.2.1.pow 2
 exact ⟨⟨m.of_between f.s.a_pos.le (f.s.lt.le.trans h.span.2.2.2.1),
   m.of_between (inv_pos.mpr f.s.a_pos).le h.span.2.2.2.2,
   m.of_between f.s.t_pos.le h.span.2.2.1⟩,m.of_between h.span.1 h.span.2.1⟩
omit [z.OffBook] in
lemma Fit.normal (h:f.Fit):
   f.s.Mod Ceiling∧Ceiling.Mod f.y∧Ceiling.Mod f.total∧Ceiling.Mod f.earn:=by
 obtain⟨⟨a,b,c⟩,d⟩:=h.regional
 exact ⟨⟨a.mono Playhouse.h9,b.mono Playhouse.h9,c.mono Playhouse.h9⟩,
   d.mono Playhouse.h9,h.earnings.1.mono (View.range .mid).2,h.earnings.2.mono (View.range .mid).2⟩
end Advert
end
-- OAI.NumberTheory.EllipticRank.Ambient.Offers.Dues
section
namespace Advert
variable {z:Playhouse}(f:Advert z)
def entry:(Hy ℝ):=(m5 (p5 (z.p) (λ P=>Flyer P.toScenery) (f) (by first | rfl | simp only[mc5,mk5,mi5])) (λ ρ=>ρ.2.entry))
def due (t:(Hy ℝ)):(Hy ℝ):=(m5 (z5 (p5 (z.p) (λ P=>Flyer P.toScenery) (f) (by first | rfl | simp only[mc5,mk5,mi5])) (t)) (λ ρ=>ρ.1.2.due ρ.2))
def factor:(Hy ℝ):=(m5 (p5 (z.p) (λ P=>Flyer P.toScenery) (f) (by first | rfl | simp only[mc5,mk5,mi5])) (λ ρ=>Sharp.discFactor (ρ.2.s.m ρ.1.n)))
def fare (t:(Hy ℝ)):=
 t*f.s.nu+z.coeff*f.s.self+f.s.t*f.s.nu*(f.factor*(z.k.rd/2))
open ShelfModel Transfer.Prog
lemma mult:1≤ f.factor∧f.factor≤4:=by
 obtain⟨j,a,h⟩:=xh5 f.b9
 have d:=R5 h (λ t=>Sharp.discFactor (t.2.s.m t.1.n))
 exact ⟨(ple (po _) d).mpr (ef5 λ _=>(Sharp.Protocols.disc _).1),
   (ple d (rep_std j (4:ℝ))).mpr (ef5 λ _=>(Sharp.Protocols.disc _).2)⟩
lemma exact_factor (h:z.high.Dyad f.s):f.factor=1:=by
 obtain⟨k,hk⟩:=h
 obtain⟨j,t,w⟩:=xh5 (z5 f.b9 k)
 obtain⟨r,e⟩:=pr9 w
 have d:=Lift.rep_map₂ Stamp.m (R5 r (λ t=>t.2.s)) (z.u8 (q5 r).1)
 apply ((R5 r (λ t=>Sharp.discFactor (t.2.s.m t.1.n))).eq_iff (po _)).mpr
 refine ((d.eq_iff (ppow (rep_std j (2:ℕ)) e)).mp hk).mono λ i p=>?_
 exact if_pos ⟨_,p⟩
private lemma u3:StageSize.R.Mod (f.factor*(z.k.rd/2)):=by
 have a:=B35.twoMod StageSize.R
 have b:StageSize.R.Mod (4:Hy ℝ):=by convert a.add a using 1;norm_num
 exact (b.of_between (zero_le_one.trans f.mult.1) f.mult.2).mul
   (z.disc.2.of_between (div_nonneg z.disc.1 zero_le_two) (half_le_self z.disc.1))
variable {f}
lemma Fit.mild (h:f.Fit) {t}(q:StageSize.R.Mod t):
   StageSize.R.Mod (f.fare t):=by
 obtain⟨⟨_,a,b⟩,_⟩:=h.regional
 have n:StageSize.R.Mod f.s.nu:=by
   apply (b.mul a).of_between f.s.nu_pos.le
   refine f.s.nu_bounds.2.trans ?_
   rw[div_eq_mul_inv]
   exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right f.s.t_pos.le f.s.ell_lt.le)
     (inv_pos.mpr f.s.a_pos).le
 have l:StageSize.R.Mod f.s.self:=by
   refine (b.mul ((b.mul (B35.twoMod _)).mul a)).of_between f.s.self_pos.le ?_
   rw[←div_eq_mul_inv]
   exact f.s.self_bounds.2
 have c:StageSize.R.Mod z.coeff:=z.coefficient.weaken
 exact ((q.mul n).add (c.mul l)).add ((b.mul n).mul f.u3)
variable [z.OffBook]
lemma Fit.entry (h:f.Fit):(qE5 Ceiling.v (f.entry / z.n) f.earn):=by
 have e:f.entry=f.vsum+f.vo - z.tax f.s z.k.dg -
     2*(z.k.dg*hexp (-z.fader)):=by
   obtain⟨j,t,w⟩:=xh5 f.b9
   have a:=(q5 w).1
   have k:Rep j z.k (λ i=>(t i).1.toStationField):=rep_read _ _ _ _ _ _ _ (e9 (R5 a (λ p=>p.toScenery)))
   have d:=Lift.rep_map (λ k:StationField=>(Module.finrank ℚ k.K:ℝ)) k
   have u:=R5 w (λ t=>t.2.s)
   have m:=phnat (α:=ℝ) (Lift.rep_map₂ Stamp.m u (z.u8 a))
   have l:=Lift.rep_map Band.ell (Lift.rep_map Stamp.toBand u)
   have x:=Lift.rep_map Real.exp (pn (R5 a (λ p=>(p.N:ℝ))))
   have b:=pa (pm m l) (pm (pm d m) x)
   apply ((R5 w (λ t=>t.2.entry)).eq_iff (ps (ps (pa (R5 w (λ t=>∑ i,t.2.u i))
     (R5 w (λ t=>t.2.v))) b) (pm (rep_std j (2:ℝ)) (pm d x)))).mpr
   exact ef5 λ i=>by rw[mul_left_comm (2:ℝ)];rfl
 rw[e,sub_div,sub_div,add_div]
 have a:=z.tax_value f.s h.normal.1 (D:=z.k.dg) (abs_of_nonneg (zero_le_one.trans z.k.dg_ge)).le
 have b:=AlmostEq.sub (AlmostEq.add f.units.1 f.units.2) a
 have t:Ceiling.Tiny (2*(z.k.dg*hexp (-z.fader))/(z.n:Hy ℝ)):=by
   rw[div_eq_mul_inv,mul_comm 2]
   exact Scale.Tiny.mul_mod (Scale.Tiny.mul_mod z.glitter_decay (B35.twoMod _)) (Scale.Tiny.mod (K36.inv z.nv))
 unfold qE5
 rw[sub_right_comm]
 rw[sub_eq_add_neg _ (_ / _)]
 exact Scale.Tiny.add b (Scale.Tiny.neg t)
private lemma u6 {x:Params} {j:jj5} {K:Sample->StationField}
   (k:Rep j x.k K) {U:∀i,Square.Kit (K i).K} (u:Rep j x.kit U):
   Rep j x.overhead (λ i=>Square.Kit.surcharge (U i)):=by
 let e:=models_push (Σ _:Unit,StationField) (λ t=>Square.Kit t.2.K)
    _ _ x.kit (λ i=>⟨(),K i⟩) U (e9 k) u
 let R:=rep_read (Σ t:Σ _:Unit,StationField,Square.Kit t.2.K) (λ _=>ℝ)
   (λ t=>Square.Kit.surcharge t.2) _ (fixed ℝ) (by
      exact fits _ _ _ _ _ _ e (rep_std j ℝ)) _ e
 exact R
set_option maxHeartbeats 840000 in
lemma Fit.due (h:f.Fit) {t}(q:Ceiling.Mod t):
   (qE5 Ceiling.v (f.due t / (z.n:(Hy ℝ))^2) (f.fare t)):=by
 let w:=z.high.overhead+(z.n*t+2*z.high.overhead+hlog (hcard z.Pod+1:(Hy ℝ))
   + z.fader+10)
 have e:f.due t=z.due f.s w (f.factor*(z.k.rd / 2)):=by
   obtain⟨j,y,E⟩:=xh5 (z5 f.b9 t)
   obtain⟨W,T⟩:=pr9 E
   have a:=(q5 W).1
   have m:=e9 (R5 a (λ p=>p.toScenery))
   have k:Rep j z.k (λ i=>(y i).1.1.toStationField):=rep_read _ _ _ _ _ _ _ m
   have kit:Rep j z.kit (λ i=>(y i).1.1.kit):=rep_read _ _ _ _ _ _ _ m
   have o:Rep j z.high.overhead (λ i=>(y i).1.1.kit.surcharge):=u6 (x:=z.high) (K:=λ i=>(y i).1.1.toStationField) (U:=λ i=>(y i).1.1.kit) k kit
   have r:=Lift.rep_map (λ k:StationField=>rdLog k.K) k
   have u:=R5 W (λ t=>t.2.s)
   have N:=z.u8 a
   have M:=phnat (α:=ℝ) (Lift.rep_map₂ Stamp.m u N)
   have l:=Lift.rep_map Band.ell (Lift.rep_map Stamp.toBand u)
   have A:=ps (Lift.rep_map Inv.inv (Lift.rep_map Band.a (Lift.rep_map Stamp.toBand u)))
     (Lift.rep_map Inv.inv (Lift.rep_map Band.b (Lift.rep_map Stamp.toBand u)))
   have d:=R5 W (λ t=>Sharp.discFactor (t.2.s.m t.1.n))
   have g:=R5 a (λ p=>(p.N:ℝ))
   have C:=R5 a (λ p=>p.coeff)
   have H:Rep j z.Pod (λ i=>(y i).1.1.Pad):=R5 a (λ p=>p.Pad)
   have b:=rep_std j (2:ℝ)
   have R:Rep j w _:=pa o (pa (pa (pa (pa (pm (phnat N) T) (pm b o))
     (Lift.rep_map Real.log (pa (phnat (rep_hcard H)) (po _)))) g) (rep_std j (10:ℝ)))
   exact (R5 E (λ t=>t.1.2.due t.2)).unique (pm (pm M A) (pa
     (pa R (pm M (pa (pm d (pd r b)) (pm C (Lift.rep_map Real.log (pd b l))))))
     (pd (pm C (pnp 6 g)) l)))
 rw[e]
 refine z.due_value f.s h.normal.1 (f.u3.mono Playhouse.h9) q ?_
 have m:Ceiling.Mod (hcard z.Pod:Hy ℝ):=(z.pod_small .high).mod
 have l:Ceiling.Mod (hlog (hcard z.Pod+1:Hy ℝ)):=by
   obtain⟨j,t,e⟩:=xh5 (hcard z.Pod)
   have a:=pa (phnat (α:=ℝ) e) (po j)
   exact (m.add Ceiling.mod_one).of_between ((ple (pz j) (Lift.rep_map Real.log a)).mpr
     (ef5 λ i=>Real.log_nonneg (by simp)))
     ((ple (Lift.rep_map Real.log a) a).mpr (ef5 λ i=>Real.log_le_self (by positivity)))
 have ten:Ceiling.Mod (10:Hy ℝ):=by
   have b:=B35.twoMod Ceiling
   convert ((b.mul b).mul b).add b using 1
   norm_num
 have sm:Ceiling.Tiny (z.fader/z.n):=by
   apply Grow.trans_much _ z.wax.2
   apply Grow.of_abs_le
   have p:=zero_lt_one.trans_le z.wax.1
   rw[abs_of_pos (div_pos p z.np),abs_of_pos (div_pos (pow_pos p _) z.np)]
   exact div_le_div_of_nonneg_right (le_self_pow₀ z.wax.1 (by decide)) z.np.le
 change Ceiling.Tiny (w/z.n-t)
 rw[show w/z.n-t=(z.n:Hy ℝ)⁻¹*(z.high.overhead+2*z.high.overhead+
   hlog (hcard z.Pod+1:Hy ℝ)+10)+z.fader/z.n by unfold w;field_simp[z.np.ne'];ring]
 have a:=z.upper.2.2.2
 exact Scale.Tiny.add (Scale.Tiny.mul_mod (K36.inv z.nv) (((a.add ((B35.twoMod _).mul a)).add l).add ten)) sm
end Advert
end
-- OAI.NumberTheory.EllipticRank.Ambient.Gallery.Feed
section
open Gate Gems FQ HX
open scoped OAI.NumberTheory.EllipticRank.FQ
namespace Run
variable (z:Run) {R S T:z.Reg}
open NSA.Transfer NSA.Transfer.Prog NSA.Pin21 NSA.ShelfModel
private lemma aR.{u,v}{A:Type u}{s:Hy A}(F:A->Type v)
 {I:NSA.Obj.{v}}{x:I}{j:j7}{a:Sample->A}{b:∀i,F (a i)}
 (h:Rep j s a)(k:Rep j x b):
 Rep j (p5 s F x (payload_inj (k.type.trans (R5 h F).symm)))
  (λ i=>(⟨a i,b i⟩:Sigma F)):=
 b5 _ _ h k
private lemma rBy.{u,v}{A:Type u}{s:Hy A}{j:j7}
 {a:Sample->A}(h:Rep j s a)(F:A->Type v)(f:∀a,F a)
 {I:NSA.Obj.{v}}(k:Rep j I (λ i=>F (a i))):
 Rep j (WdB115.r5 s F f (payload_inj (k.trans (R5 h F).symm))) (λ i=>f (a i)):=
 WdB115.rr5 F f _ h
private lemma dT.{u,v}{J:j7}{Γ:Type u}{A:Γ->Type v}{f:∀t,A t}
 {e:NSA.Transfer.Prog.Env Γ}{I:NSA.Obj.{v}}{h:NSA.Transfer.Prog.Fits Γ A f e I}
 {s:Sample->Γ}{T:Sample->Type v}{y:∀i,T i}
 (t:Models J e s)(eq:GermKit.pay J (λ i=>f (s i))=GermKit.pay J y):
 Rep J (NSA.Transfer.Prog.read Γ A f e I h) y:=
 (rep_read _ _ _ _ _ h _ t).trans eq
private lemma tTL.{u,v}{J:j7}{Γ:Type u}{A:Γ->Type v}{e:NSA.Transfer.Prog.Env Γ}
 {s:Sample->Γ}{T:Sample->Type v}
 (t:Models J e s)(eq:(λ i=>A (s i))=T):Rep J (readType Γ A e) T:=by
 subst T
 exact rep_readType _ _ _ _ t
private lemma poT {z:Run}{j:j7}{a:Sample->Production}
  {R:z.feed.sig.Wire}{u:∀i,(a i).Shape}(hp:Rep j z.p a)(hr:Rep j R.val u):
  Rep j (z.Pool R) (λ i=>(a i).Ore (u i)):=by
 have hf:Rep j z.feed.f (λ i=>(a i).frame):=R5 hp (λ P=>P.frame)
 apply tTL
 · solve_by_elim (maxDepth:=15) only [models_push,models_empty,hf,hr]
 · rfl
private lemma viT {z:Run}{j:j7}{a:Sample->Production}
  {R S:z.feed.sig.Wire}{u v:∀i,(a i).Shape}(hp:Rep j z.p a)
  (hr:Rep j R.val u)(hs:Rep j S.val v):
  Rep j (z.feed.Map R S) (λ i=>(u i).Hom (v i)):=by
 have hf:Rep j z.feed.f (λ i=>(a i).frame):=R5 hp (λ P=>P.frame)
 apply tTL
 · exact p7 (models_push _ _ _ _ _ _ _
    (p7 models_empty hf) hr) hs
 · rfl
def Cue (x:z.Pool R):Prop:=(Truth (m5 (p5 (p5 (z.p) (λ P=>P.Shape) (R.val) (z.s9)) (λ ρ=>ρ.1.Ore ρ.2) (x) ((by apply eqU;intro j q h;exact poT (R:=R) (pf9 h) (psU h)))) (λ ρ=>ρ.1.1.Cue ρ.2)))
structure Feed (x:z.Pool R):Prop where
 fine:z.feed.Fine x
 cue:z.Cue x
abbrev rc (x:z.Pool R):z.C.Zone R:=z.press.ingot x
abbrev combine (x:z.Pool R) (y:z.Pool S):z.Pool (Knobs.prod (K:=z.feed.knobs) R S):=
 z.feed.prodOre x y
theorem legal_combine:Legal (@combine z):=by
 refine legal_fun λ _ _ a=>plot_fun λ _ t _ b=>plot_fun λ _ u _ l=>plot_fun λ J v _ e=>?_
 have x:=((a.reindex t).reindex u).reindex v
 have y:=(b.reindex u).reindex v
 exact plot_read _ _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _
   (legal_auto _ J) (plot_val x)) (plot_val y)) (l.reindex v)) e)
private lemma u4 {j:jj5} {a:Sample->Production}
   {S:∀i,(a i).Shape} {X:∀i,(a i).Ore (S i)} {x:z.Pool R}
   (p:Rep j z.p a) (q:Rep j R.1 S) (r:Rep j x X):
   Tr j (z.Cue x) (λ i=>(a i).Cue (X i)):=
 rep_truth (R5 (aR (λ t=>t.1.Ore t.2) (aR (λ t:Production=>t.Shape) p q) r)
   (λ t=>t.1.1.Cue t.2))
lemma feed_lot (k):z.Feed (z.lot k):=by
 refine ⟨z.lot_fine k,?_⟩
 obtain⟨j,t,g⟩:=xh5 (z.t2 k)
 have h:Rep j z.t9 (λ i=>(t i).1):=(q5 g).1
 have w:Rep j (z.lot k) (λ i=>(t i).1.2.lot (t i).2):=by
   unfold lot
   exact WdB115.rr5 _ _ _ g
 refine (z.u4 (R:=z.Sock) (x:=z.lot k) (a:=λ i=>(t i).1.1.1)
   (S:=λ i=>(t i).1.2.Sock) (X:=λ i=>(t i).1.2.lot (t i).2)
   (z.k9 h) (z.sr9 h) w).mpr ?_
 exact ef5 λ i=>(t i).1.1.1.cue_lot (t i).1.2 (t i).2
def Projects (x:z.Pool R) (y:z.Pool S) (f:z.Via R S):Prop:=
 readProp _ (λ t=>FQ.Projects t.1.1.2 t.1.2 t.2)
   (Prog.push _ (λ t=>Shape.Hom t.1.1.1.2 t.1.1.2) (z.feed.Map R S)
   (Prog.push _ (λ t=>Bundle t.1.1.1.2.C t.1.2) (z.feed.Ore S)
   (Prog.push _ (λ t=>Bundle t.1.1.2.C t.1.2) (z.feed.Ore R)
   (Prog.push _ (λ t=>Shape t.1.2.g) z.feed.shapes
   (Prog.push _ (λ t=>Shape t.2.g) z.feed.shapes
   (Prog.push Unit (λ _=>Frame) (fixed Frame) Prog.empty z.feed.f) R.1) S.1) x) y) f)
section
open Filter NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog
variable {z:Run}{j:j7}{a:Sample->Production}
 {R S T:z.feed.sig.Wire}{u v w:∀i,(a i).Shape}
 (hp:Rep j z.p a)(hu:Rep j R.val u)(hv:Rep j S.val v)
include hp hu
private lemma u2:
 Rep j (@Knobs.id z.feed.knobs R) (λ i=>(LinearMap.id:(u i).Hom (u i))):=by
 have f₀:Rep j z.feed.f (λ i=>(a i).frame):=R5 hp (λ t=>t.frame)
 apply dT
 · exact (p7 (p7 models_empty f₀) hu)
 · rfl
include hv
private lemma p9:
 Rep j (@Knobs.prod z.feed.knobs R S).val (λ i=>(u i).prod (v i)):=by
 have f₀:Rep j z.feed.f (λ i=>(a i).frame):=R5 hp (λ t=>t.frame)
 apply dT
 · exact (p7 (p7 (p7 models_empty f₀) hu) hv)
 · rfl
private lemma v9:
 Rep j (@Knobs.fst z.feed.knobs R S) (λ i=>LinearMap.fst (Gems.Grid.𝕜 (a i).frame.g) (u i).Sig (v i).Sig):=by
 have f₀:Rep j z.feed.f (λ i=>(a i).frame):=R5 hp (λ t=>t.frame)
 apply dT
 · exact (p7 (p7 (p7 models_empty f₀) hu) hv)
 · rfl
private lemma v7:
 Rep j (@Knobs.snd z.feed.knobs R S) (λ i=>LinearMap.snd (Gems.Grid.𝕜 (a i).frame.g) (u i).Sig (v i).Sig):=by
 have f₀:Rep j z.feed.f (λ i=>(a i).frame):=R5 hp (λ t=>t.frame)
 apply dT
 · exact (p7 (p7 (p7 models_empty f₀) hu) hv)
 · rfl
private lemma c9 {f:z.Via R S}{g:z.Via S T}
 {F:∀i,(u i).Hom (v i)}{G:∀i,(v i).Hom (w i)}
 (hw:Rep j T.val w)(hg:Rep j g G)(hf:Rep j f F):
 Rep j (g.comp f) (λ i=>(G i).comp (F i)):=by
 have f₀:Rep j z.feed.f (λ i=>(a i).frame):=R5 hp (λ t=>t.frame)
 apply dT
 · exact (p7 (p7 (p7 (p7 (p7 (p7 models_empty f₀) hu) hv) hw) hg) hf)
 · rfl
variable {x:z.Pool R}{y:z.Pool S}{X:∀i,(a i).Ore (u i)}{Y:∀i,(a i).Ore (v i)}
 (hx:Rep j x X) (hy:Rep j y Y)
include hx hy
private lemma v5:Rep j (z.combine x y) (λ i=>(X i).prod (Y i)):=by
 have k:Rep j z.feed.f (λ i=>(a i).frame):=R5 hp Production.frame
 apply dT
 · exact p7 (p7 (p7 (p7 (p7 models_empty k) hu) hv) hx) hy
 · rfl
private lemma v8 {f:z.Via R S}{F:∀i,(u i).Hom (v i)}(hf:Rep j f F):
   Tr j (z.Projects x y f) (λ i=>FQ.Projects (X i) (Y i) (F i)):=by
 have k:Rep j z.feed.f (λ i=>(a i).frame):=R5 hp Production.frame
 exact tr_readProp _ _ _ _ (p7 (p7 (p7 (p7 (p7 (p7 models_empty k) hu) hv) hx) hy) hf)
end
private lemma duo5 (x:z.Pool R)(y:z.Pool S):
   ∃(j:j7)(a:Sample->Production)(u v:∀i,(a i).Shape)
     (X:∀i,(a i).Ore (u i))(Y:∀i,(a i).Ore (v i)),
     Rep j z.p a∧Rep j R.val u∧Rep j S.val v∧Rep j x X∧Rep j y Y:=by
 obtain⟨j,t,r⟩:=xh5 (p5 (p5 z.p (λ P=>P.Shape) R.val z.s9)
   (λ q=>q.1.Ore q.2) x (by apply eqU; intro j q h;exact poT (R:=R) (pf9 h) (psU h)))
 have p:=pf9 (pf9 r)
 have d:Rep j z.feed.shapes (λ i=>(t i).1.1.Shape):=z.s9 ▸ R5 p (λ P=>P.Shape)
 obtain⟨u,b,h⟩:=d.exists_rep S.val
 obtain⟨v,c,g⟩:=(poT (R:=S) (p.ri u) h).exists_rep y
 exact ⟨_,_,_,_,_,_,(p.ri u).ri v,((psU (pf9 r)).ri u).ri v,h.ri v,
   ((psU r).ri u).ri v,g⟩
lemma projects_id (x:z.Pool R):z.Projects x x (Knobs.id (K:=z.feed.knobs) R):=by
 obtain⟨j,t,u,v,X,Y,p,q,r,g,h⟩:=z.duo5 x x
 exact (v8 p q q g g (u2 p q)).mpr (ef5 λ i=>FQ.Projects.refl (X i))
lemma projects_fst (x:z.Pool R)(y:z.Pool S):
   z.Projects (z.combine x y) x (Knobs.fst (K:=z.feed.knobs) ..):=by
 obtain⟨j,t,u,v,X,Y,p,q,r,g,h⟩:=z.duo5 x y
 exact (v8 p (p9 p q r) q (v5 p q r g h) g (v9 p q r)).mpr
   (ef5 λ i=>FQ.Projects.fst (X i) (Y i))
lemma projects_snd (x:z.Pool R)(y:z.Pool S):
   z.Projects (z.combine x y) y (Knobs.snd (K:=z.feed.knobs) ..):=by
 obtain⟨j,t,u,v,X,Y,p,q,r,g,h⟩:=z.duo5 x y
 exact (v8 p (p9 p q r) r (v5 p q r g h) h (v7 p q r)).mpr
   (ef5 λ i=>FQ.Projects.snd (X i) (Y i))
section
variable {z} {x:z.Pool R} {y:z.Pool S}
lemma Feed.combine (h:z.Feed x) (g:z.Feed y):z.Feed (z.combine x y):=by
 refine ⟨z.feed.fine_prodOre h.fine g.fine,?_⟩
 obtain⟨j,t,u,v,X,Y,p,q,r,e,f⟩:=z.duo5 x y
 refine (z.u4 p (p9 p q r) (v5 p q r e f)).mpr ?_
 exact ((z.u4 p q e).mp h.cue).mp ((z.u4 p r f).mp g.cue |>.mono λ i b a=>(t i).cue_prod a b)
lemma Projects.trans {w:z.Pool T} {f g}
   (a:z.Projects x y f) (b:z.Projects y w g):
   z.Projects x w (g.comp f):=by
 obtain⟨j,t,u,v,X,Y,p,q,r,e,d⟩:=z.duo5 x y
 have A:Rep j z.feed.shapes (λ i=>(t i).Shape):=z.s9 ▸ R5 p (λ P=>P.Shape)
 obtain⟨i,U,k⟩:=A.exists_rep T.val
 obtain⟨l,W,m⟩:=(poT (R:=T) (p.ri i) k).exists_rep w
 obtain⟨s,F,n⟩:=(viT (R:=R) (S:=S) ((p.ri i).ri l) ((q.ri i).ri l)
   ((r.ri i).ri l)).exists_rep f
 obtain⟨o,G,h⟩:=(viT (R:=S) (S:=T) (((p.ri i).ri l).ri s)
   (((r.ri i).ri l).ri s) ((k.ri l).ri s)).exists_rep g
 have P:=(((p.ri i).ri l).ri s).ri o
 have Q:=(((q.ri i).ri l).ri s).ri o
 have D:=(((r.ri i).ri l).ri s).ri o
 have E:=(((e.ri i).ri l).ri s).ri o
 have Y':=(((d.ri i).ri l).ri s).ri o
 have K:=((k.ri l).ri s).ri o
 have M:=(m.ri s).ri o
 have N:=n.ri o
 apply (v8 P Q K E M (c9 P Q D K h N)).mpr
 exact (((v8 P Q D E Y' N).mp a).and ((v8 P D K Y' M h).mp b)).mono
   λ _ u=>FQ.Projects.trans u.1 u.2
variable (z)
lemma rc_combine (h:z.Feed x)(g:z.Feed y):
   z.rc (z.combine x y)=(z.rc x).prod (z.rc y):=
 z.press.prod_ingot h.fine g.fine
lemma project {f}(h:z.Feed x)(a:z.Projects x y f):
   (z.rc x).image f=z.rc y:=
 z.press.proj_ingot h.fine f a
end
open Flux.Blend
section
open Filter Classical
universe u v
variable {j b:j7} {p:Prop} {G:Type u} {A:G->Type v} {I:NSA.Obj.{v}} {e:Prog.Env G}
variable {s:Sample->G} {y: ∀i,A (s i)} {x:I} {f: ∀t,A t}
private abbrev Y {B:Unit->Type v} {w:Sample->B ()}:=@models_push j Unit B I Prog.empty x (λ _=>()) w models_empty
private abbrev Z:=@models_push j G A I e x s y
private abbrev O:=@rep_readType j G A e s
private abbrev zr {h:Fits G A f e I}:=@rep_read j G A f e I h s
private abbrev rr5 {C:Sample->Type v} {w: ∀i,C i}:=@Rep.reidx j I C x w
variable {u5:FQ.Input}
variable {I:NSA.Obj.{0}} {W:I->u5.Reg}
variable [u5.G.Small I]
section
variable {j:j7} {F:Sample->Frame} {A:Sample->Type} {B:∀i,A i->Shape (F i).g}
private lemma os67 (f:Rep j u5.f F):Rep j u5.shapes (λ i=>Shape (F i).g):=O (Y f)
private lemma ow67 (hw:Legal W)(f:Rep j u5.f F)(p:Rep j I A)(w:Rep j (u5.skeleton W) B)
 {k:I} {v:∀i,A i} (l:Rep j k v):Rep j (W k).1 (λ i=>B i (v i)):=by
 letI:=Scale.Small.testable u5.G I
 rw[←u5.skeleton_apply W hw k]
 exact rep_ieval p (os67 f) w l
private lemma ob67 {a:u5.Reg} {S:∀i,Shape (F i).g}(f:Rep j u5.f F)(l:Rep j a.1 S):
 Rep j (u5.Ore a) (λ i=>Bundle (F i).C (S i)):=O (Z (Y f) l)
private lemma v3 (x:∀i,u5.Ore (W i))(hw:Legal W)(hx:Legal x)
 (f:Rep j u5.f F) (p:Rep j I A) (w:Rep j (u5.skeleton W) B)
 {D:∀i,A i->GermKit.D.{1}} (l:Rep j (box x) D):
 ∀ᶠ i in NSA.base j,∀k,(D i k).type=Bundle (F i).C (B i k):=by
 letI:=Scale.Small.testable u5.G I
 refine (tr_all _ _ (λ k=>Dyn.type (box x k)=u5.Ore (W k))
  (λ i k=>(D i k).type=Bundle (F i).C (B i k)) p ?_).mp ?_
 · intro k s v e
   exact (rep_dyn (rep_ieval (rr5 p s) (rep_std _ GermKit.D) (rr5 l s) e)).eq_iff
     (ob67 (a:=W k) (rr5 f s) (ow67 hw (rr5 f s) (rr5 p s) (rr5 w s) e))
 · intro k
   unfold box
   rw[opack_apply hx.boxed,Dyn.type_ibox]
end
section
variable {j:j7} {F:Sample->Frame} {A:Sample->Type} {B:∀i,A i->Shape (F i).g}
private lemma v6 (hw:Legal W)(f:Rep j u5.f F)(p:Rep j I A)
 (w:Rep j (u5.skeleton W) B) (k:∀i,Finite (A i)):
 Rep j (u5.many W).1 (λ i=>letI:=k i;Shape.pi (B i)):=by
 rw[u5.many_base W hw]
 have d:Rep j (u5.pi₀ (u5.skeleton W)) (λ i=>if _:Finite (A i) then
  Shape.pi (B i) else Shape.empty (F i).g):=zr (Z (Z (Y f) p) w)
 convert d using 1
 funext i
 simp only[dif_pos (k i)]
set_option maxHeartbeats 1000000 in
private lemma v4 (x:∀i,u5.Ore (W i))(hw:Legal W)(hx:Legal x)
 (f:Rep j u5.f F) (p:Rep j I A) (w:Rep j (u5.skeleton W) B)
 {D:∀i,∀k:A i,Bundle (F i).C (B i k)}
 (l:Rep j (box x) (λ i k=>GermKit.D.mk _ (D i k)))
 {k:I} {v:∀i,A i} (e:Rep j k v):Rep j (x k) (λ i=>D i (v i)):=by
 letI:=Scale.Small.testable u5.G I
 have q:=rep_ieval p (rep_std _ GermKit.D.{1}) l e
 have m:=ob67 (a:=W k) f (ow67 hw f p w e)
 obtain⟨y,u⟩:=m.exists_represented (λ i=>D i (v i))
 have e':ibox (x k)=ibox y:=(opack_apply hx.boxed k).symm.trans (Rep.unique q (rep_ibox m u))
 rw[ibox_inj e']
 exact u
private lemma v2 (x:∀i,u5.Ore (W i))(hw:Legal W)(hx:Legal x)
 (f:Rep j u5.f F) (p:Rep j I A) (w:Rep j (u5.skeleton W) B)
 {D:∀i,∀k:A i,Bundle (F i).C (B i k)}
 (l:Rep j (box x) (λ i k=>GermKit.D.mk _ (D i k))) (k:∀i,Finite (A i)):
 Rep j (orePi x hw hx) (λ i=>letI:=k i;letI:=Fintype.ofFinite (A i);Bundle.pi (D i)):=by
 have m:=v6 hw f p w k
 apply dT
 · exact models_assumeProof _ _ _ _ _ _ (λ i=>⟨k i,rfl⟩)
    (models_assumeProof _ _ _ _ _ _ (λ _ _=>rfl) (Z (Z (Z (Z (Y f) p) w) l) m))
 · rfl
end
private lemma os5 (z:Run) {I:NSA.Obj.{0}} [z.G.Small I] {W:I->z.Reg}(x:∀i,z.Pool (W i))(hw:Legal W)(hx:Legal x):
 ∃(j:j7) (P:Sample->Production) (A:Sample->Type) (B:∀i,A i->Shape (P i).frame.g)
  (D:∀i,∀k:A i,Bundle (P i).frame.C (B i k)),
  Rep j z.p P∧Rep j I A∧Rep j (z.feed.skeleton W) B ∧
  Rep j (box x) (λ i k=>GermKit.D.mk _ (D i k))∧(∀i,Finite (A i)):=by
 obtain⟨j,P,A,hp,p⟩:=pair_rep_hy z.p I
 let F:=λ i=>(P i).frame
 have f:Rep j z.feed.f F:=R5 hp Production.frame
 obtain⟨s,B,w⟩:=(rep_arr p (os67 f)).exists_rep (z.feed.skeleton W)
 obtain⟨u,D,l⟩:=(rep_arr (rr5 p s) (rep_std _ GermKit.D.{1})).exists_rep (box x)
 have H:=rr5 (rr5 f s) u
 have I':=rr5 (rr5 p s) u
 have v:=rr5 w u
 obtain⟨r,_,e⟩:=reindex_of_eventually ((v3 x hw hx H I' v l).and
  ((rep_finite I').mp (z.G.small_hFinite I).out))
 have pick (i:Sample) (k:A (s (u (r i)))):
   ∃y:Bundle (F (s (u (r i)))).C (B (u (r i)) k),GermKit.D.mk _ y=D (r i) k:=by
  rw[← (e i).1 k]
  exact ⟨_,rfl⟩
 choose d eq using pick
 refine ⟨r.stage,_,_,_,d,((hp.ri s).ri u).ri r,rr5 I' r,rr5 v r,?_,λ i=>(e i).2⟩
 have eq':(λ i k=>GermKit.D.mk _ (d i k))=(λ i=>D (r i)):=funext λ i=>funext (eq i)
 rw[eq']
 exact rr5 l r
end
variable {I:NSA.Obj.{0}} [z.G.Small I] {W:I->z.Reg}
open Flux.Blend
abbrev gather (x:∀i,z.Pool (W i))
   (hw:Legal W:=by solve_by_elim [legal_auto,Legal.app,legal_fun,Legal.map,Plot.app]) (hx:Legal x:=by solve_by_elim [legal_auto,Legal.app,legal_fun,Legal.map,Plot.app]):
   z.Pool (Knobs.pi (K:=z.feed.knobs) W):=
 orePi x hw hx
theorem legal_gather:
   Legal (λ (W:I->z.Reg) (x:∀i,z.Pool (W i)) (hW:Legal W) (hx:Legal x)=>
     z.gather x hW hx):=
 legal_orePi
lemma projects_eval (x:∀i,z.Pool (W i))(i)
   (hw:Legal W:=by solve_by_elim [legal_auto,Legal.app,legal_fun,Legal.map,Plot.app]) (hx:Legal x:=by solve_by_elim [legal_auto,Legal.app,legal_fun,Legal.map,Plot.app]):
   z.Projects (z.gather x hw hx) (x i) (Knobs.eval (K:=z.feed.knobs) W i):=by
 exact proj x i hw hx
variable {x:∀i,z.Pool (W i)}
lemma feed_gather (h:∀i,z.Feed (x i))
   (hw:Legal W:=by solve_by_elim [legal_auto,Legal.app,legal_fun,Legal.map,Plot.app]) (hx:Legal x:=by solve_by_elim [legal_auto,Legal.app,legal_fun,Legal.map,Plot.app]):
   z.Feed (z.gather x hw hx):=by
 refine ⟨fine x (λ i=>(h i).fine) hw hx,?_⟩
 obtain⟨j,P,A,B,D,p,q,w,l,k⟩:=z.os5 x hw hx
 have f:Rep j z.feed.f (λ i=>(P i).frame):=R5 p Production.frame
 letI:=Scale.Small.testable z.G I
 have u:=v6 hw f q w k
 have e:=v2 x hw hx f q w l k
 apply (z.u4 (R:=z.feed.many W) p u e).mpr
 have c:∀ᶠ i in NSA.base j,∀t,(P i).Cue (D i t):=by
   refine (tr_all _ _ (λ i=>z.Cue (x i)) _ q ?_).mp (λ i=>(h i).cue)
   intro i g y b
   exact z.u4 (R:=W i) (p.ri g) (ow67 hw (f.ri g) (q.ri g) (w.ri g) b)
     (v4 x hw hx (f.ri g) (q.ri g) (w.ri g) (l.ri g) b)
 exact c.mono λ i hi=>by
   letI:=k i
   letI:=Fintype.ofFinite (A i)
   exact (P i).cue_pi hi
lemma rc_gather (h:∀i,z.Feed (x i))
   (hw:Legal W:=by solve_by_elim [legal_auto,Legal.app,legal_fun,Legal.map,Plot.app]) (hx:Legal x:=by solve_by_elim [legal_auto,Legal.app,legal_fun,Legal.map,Plot.app]):
   z.rc (z.gather x hw hx)=Zone.pi (λ i=>z.rc (x i)):=
 ingot x z.press.toMill (λ i=>(h i).fine) hw hx
end Run
end
-- OAI.NumberTheory.EllipticRank.Ambient.Gallery.Listener
section
open Gate Gems FQ HX
namespace Run
variable (z:Run) {R T:z.Reg}
open Filter NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog
def heard (x:z.Pool R) (f:z.Via R T):(Hy ℝ):=(m5 (p5 (p5 (p5 (p5 (z.p) (λ P=>P.Shape) (R.val) z.s9) (λ ρ=>ρ.1.Ore ρ.2) (x) ((by apply eqU;intro j q h;exact poT (R:=R) (pf9 h) (psU h)))) (λ ρ=>ρ.1.1.Shape) (T.val) ((by apply eqU;intro j q h;exact z.s9 ▸ R5 (pf9 (pf9 h)) (λ P:Production=>P.Shape)))) (λ ρ=>ρ.1.1.2.Hom ρ.2) (f) ((by apply eqU;intro j q h;exact viT (R:=R) (S:=T) (pf9 (pf9 (pf9 h))) (psU (pf9 (pf9 h))) (psU h)))) (λ ρ=>ρ.1.1.1.1.heardEnt ρ.1.1.2 ρ.2))
private def w9 {z:Run} {R:z.feed.sig.Wire} (x:z.Pool R):Prop:=
 (Truth (m5 (p5 (p5 (z.p) (λ P=>P.Shape) (R.val) z.s9) (λ ρ=>ρ.1.Ore ρ.2) (x) ((by apply eqU;intro j q h;exact poT (R:=R) (pf9 h) (psU h)))) (λ ρ=>ρ.1.1.Plain ρ.2)))
section
open Filter NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog
variable {z:Run}{j:j7}{a:Sample->Production}{R S:z.feed.sig.Wire}
 {u v:∀i,(a i).Shape}{x:z.Pool R}{y:∀i,(a i).Ore (u i)}
 {w:Oracle.Worlds}{W:Sample->Oracle.World}
 (P:Rep j z.p a)(U:Rep j R.val u)(Y:Rep j x y)
include P
private lemma w7 (l:Rep j w W):Tr j (z.feed.Good w) (λ i=>(a i).frame.Good (W i)):=by
 have k:Rep j z.feed.f (λ i=>(a i).frame):=R5 P Production.frame
 exact tr_readProp _ _ _ _ (p7 (p7 models_empty k) l)
include U
include Y
private lemma w5:Tr j (w9 x) (λ i=>(a i).Plain (y i)):=by
 have h:=aR (λ t:Production=>t.Shape) P U
 have k:=aR (λ t=>t.1.Ore t.2) h Y
 exact rep_truth (R5 k (λ t=>t.1.1.Plain t.2))
private lemma w8 {f:z.Via R S}{G:∀i,(u i).Hom (v i)}(V:Rep j S.val v)(F:Rep j f G):
 Rep j (z.heard x f) (λ i=>(a i).heardEnt (y i) (G i)):=by
 have h:=aR (λ t:Production=>t.Shape) P U
 have k:=aR (λ t=>t.1.Ore t.2) h Y
 have l:=aR (λ t=>t.1.1.Shape) k V
 have m:=aR (λ t=>t.1.1.2.Hom t.2) l F
 exact R5 m (λ t=>t.1.1.1.1.heardEnt t.1.1.2 t.2)
end
variable {x:z.Pool R}
lemma Feed.plain {z:Run} {R:z.Reg} {x:z.Pool R} (h:z.Feed x):w9 x:=by
 obtain⟨j,t,u,_,X,_,p,q,_,e,_⟩:=z.duo5 x x
 have l:z.feed.countOre x≤ z.feed.M:=(p67large h.fine z.feed.g_size.1 z.feed.g_large).trans z.feed.g_size.2.2
 have f:Rep j z.feed.f (λ i=>(t i).frame):=R5 p Production.frame
 have c:=u9 (u:=z.feed) (a:=R) (x:=x) (X:=X) f q e
 have b:=(ple c (Lift.rep_map (λ F:Frame=>(F.s.M:ℝ)) f)).mp l
 apply (w5 p q e).mpr
 filter_upwards [b,(z.u4 p q e).mp h.cue] with i a r
 refine ⟨r,le_trans ?_ (Nat.le_self_pow (by decide:5≠0) _)⟩
 exact_mod_cast a
lemma listen (ω:Oracle.Eye) {F:Oracle.Read} {v}(b:Oracle.Bounded F)
   (e:∀w,z.feed.Good w->F w=v):
   (qE5 z.G.v (ω.eval F) v):=by
 obtain⟨w,d,l⟩:=z.feed.optimistic ω b
 obtain⟨w',d',l'⟩:=z.feed.pessimistic ω b
 rw[e w d] at l
 rw[e w' d'] at l'
 exact AlmostLE.antisymm l l'
lemma size_image (h:z.Feed x)(f:z.Via R T):
   (qE5 z.G.v (((z.rc x).image f).dim.val) (z.heard x f)):=by
 refine AlmostEq.trans (AlmostEq.symm (z.press.fee_ingot h.fine f)) ?_
 refine z.listen _ (z.feed.feeMap_bounded x f) ?_
 intro w hw
 obtain⟨j,t,u,_,X,_,p,q,_,e,_⟩:=z.duo5 x x
 have A:Rep j z.feed.shapes (λ i=>(t i).Shape):=z.s9 ▸ R5 p (λ P=>P.Shape)
 obtain⟨i,v,b⟩:=A.exists_rep T.val
 obtain⟨k,F,c⟩:=(viT (R:=R) (S:=T) (p.ri i) (q.ri i) b).exists_rep f
 obtain⟨l,W,d⟩:=(rep_std k.stage Oracle.World).exists_rep w
 have P:=((p.ri i).ri k).ri l
 have U:=((q.ri i).ri k).ri l
 have V:=(b.ri k).ri l
 have Y:=((e.ri i).ri k).ri l
 have G:=c.ri l
 have J:Rep l.stage z.feed.f (λ n=>(t (i (k (l n)))).frame):=R5 P Production.frame
 have r:Rep l.stage (z.feed.feeMap x f) (λ n=>(t (i (k (l n)))).frame.feeMap (X (i (k (l n)))) (F (l n))):=by
   apply dT
   · exact p7 (p7 (p7 (p7 (p7 models_empty J) U) V) Y) G
   · rfl
 apply ((rep_ieval (rep_std _ Oracle.World) (rep_std _ ℝ) r d).eq_iff (w8 P U Y V G)).mpr
 filter_upwards [(w5 P U Y).mp h.plain,(w7 P d).mp hw] with n a g
 exact (t (i (k (l n)))).cold_heard a g _
end Run
end
-- OAI.NumberTheory.EllipticRank.Ambient.Foyer.Splice
section
open HX
namespace Run
variable (z:Run)
open Gems FQ NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog
section
variable {j:j7}{a:Sample->Production}(p:Rep j z.p a)
include p
private lemma pd5:Rep j z.view.padWire.val (λ i=>(a i).Stereo (a i).shard):=by
 apply dT
 · exact p7 models_empty p
 · rfl
private lemma rm5:Rep j z.view.rawWire.val (λ i=>(a i).Rim):=by
 apply dT
 · exact p7 models_empty p
 · rfl
private lemma st5:Rep j z.view.pairWire.val (λ i=>(a i).Satchel):=
 p9 p (z.pd5 p) (z.pd5 p)
private lemma pz5:Rep j (0:z.view.Pad) (λ i=>(0:(a i).Pad)):=
 WdB115.rr5 (λ P:Production=>P.Pad) (λ P=>0) rfl p
private lemma pk5:Rep j (z.view.pick 0) (λ i=>(a i).toScenery.pick (a i).shard 0):=by
 apply dT
 · exact p7 (p7 models_empty p) (z.pz5 p)
 · rfl
end
section
variable {z:Run} {j:j7} {a:Sample->Production} {R S:z.Reg} {u v:∀i,(a i).Shape}
 (p:Rep j z.p a)(q:Rep j R.val u)(r:Rep j S.val v)
 {f g:z.Via R S} {F H:∀i,(u i).Hom (v i)} (m:Rep j f F)
include p q r m
private lemma pr5 (n:Rep j g H):Rep j (f.pair g) (λ i=>(F i).prod (H i)):=by
 have k:Rep j z.feed.f (λ i=>(a i).frame):=R5 p Production.frame
 apply dT
 · exact p7 (p7 (p7 (p7 (p7 (p7 models_empty k) q) r) r) m) n
 · rfl
private lemma dr5:Rep j (f.prod f) (λ i=>((F i).comp (LinearMap.fst (a i).frame.g.𝕜 (u i).Sig (u i).Sig)).prod
   ((F i).comp (LinearMap.snd (a i).frame.g.𝕜 (u i).Sig (u i).Sig))):=
 pr5 p (p9 p q q) r (c9 p (p9 p q q) q r m (v9 p q q))
   (c9 p (p9 p q q) q r m (v7 p q q))
end
private abbrev idx5 (i:z.Voices):=p5 z.t9 (λ q=>q.2.T) i rfl
def splice (i:z.Voices):z.Via z.Sock z.view.pairWire:=
 WdB115.r5 (z.idx5 i) (λ q=>q.1.2.Sock.Hom q.1.1.1.Satchel) (λ q=>q.1.2.pocket q.2)
   (by apply eqU;intro j a g;have p:=z.k9 (pf9 g)
       exact viT (R:=z.Sock) (S:=z.view.pairWire) p (z.sr9 (pf9 g)) (z.st5 p))
def spliceEar (i:z.Voices):z.Via z.String z.view.rawWire:=
 WdB115.r5 (z.idx5 i) (λ q=>q.1.1.2.Hom q.1.1.1.Rim) (λ q=>q.1.2.ear q.2)
   (by apply eqU;intro j a g;have p:=z.k9 (pf9 g)
       exact viT (R:=z.String) (S:=z.view.rawWire) p (psU (pf9 (pf9 g))) (z.rm5 p))
abbrev slotPin:z.Via z.view.pairWire (Knobs.prod z.view.rawWire z.view.rawWire):=
 (z.view.pick 0).prod (z.view.pick 0)
section
variable {j:j7}{t:Sample->tw9}(h:Rep j z.t9 t)
 {i:z.Voices}{b:∀k,(t k).2.T}(e:Rep j i b)
include h
private lemma sp5 {x:z.Path}{X:∀k,(t k).1.1.Path}(u:Rep j x X):
   Rep j (z.spool x) (λ k=>(t k).2.spool (X k)):=by
 exact rBy (aR (λ q=>q.1.1.Path) h u) (λ q=>q.1.2.Sock.Hom q.1.1.2) (λ q=>q.1.2.spool q.2)
   (viT (R:=z.Sock) (S:=z.String) (z.k9 h) (z.sr9 h) (psU (pf9 h)))
include e
private lemma sc5:Rep j (z.splice i) (λ k=>(t k).2.pocket (b k)):=by
 exact rBy (aR (λ q=>q.2.T) h e) (λ q=>q.1.2.Sock.Hom q.1.1.1.Satchel) (λ q=>q.1.2.pocket q.2)
   (viT (R:=z.Sock) (S:=z.view.pairWire) (z.k9 h) (z.sr9 h) (z.st5 (z.k9 h)))
private lemma se5:Rep j (z.spliceEar i) (λ k=>(t k).2.ear (b k)):=by
 exact rBy (aR (λ q=>q.2.T) h e) (λ q=>q.1.1.2.Hom q.1.1.1.Rim) (λ q=>q.1.2.ear q.2)
   (viT (R:=z.String) (S:=z.view.rawWire) (z.k9 h) (psU (pf9 h)) (z.rm5 (z.k9 h)))
end
theorem splice_cable (k i):
   (z.cable k).image (z.splice i)=z.traceMask z.v k:=by
 apply z.press.proj_ingot (y:=z.view.note (z.view.mask k)) (z.lot_fine k)
 obtain⟨j,t,g⟩:=xh5 (z.idx5 i)
 have h:=pf9 g
 have p:=z.k9 h
 obtain⟨r,K,u⟩:=(R5 p (λ P=>P.U)).exists_rep k
 have l:Rep r.stage (z.lot k) (λ n=>(t (r n)).1.2.lot (K n)):=by
   unfold lot
   exact WdB115.rr5 _ _ _ (aR (λ q=>q.1.1.U) (h.ri r) u)
 have d:Rep r.stage (z.view.mask k) (λ n=>(.mask (some (K n)):(t (r n)).1.1.1.script.Mark)):=by
   apply dT
   · exact p7 (p7 models_empty (p.ri r)) u
   · rfl
 have m:Rep r.stage (z.view.note (z.view.mask k)) (λ n=>(t (r n)).1.1.1.masked (K n)):=by
   apply dT
   · exact p7 (p7 models_empty (p.ri r)) d
   · rfl
 exact (v8 (p.ri r) ((z.sr9 h).ri r) ((z.st5 p).ri r) l m
   ((z.sc5 h (psU g)).ri r)).mpr (ef5 λ n=>(t (r n)).1.2.projects_pocket _ _)
lemma spliceEar_both (i):
   ((z.spliceEar i).prod (z.spliceEar i)).comp z.both=z.slotPin.comp (z.splice i):=by
 obtain⟨j,t,g⟩:=xh5 (z.idx5 i)
 have h:=pf9 g
 have p:=z.k9 h
 have q:Rep j z.String.val (λ k=>(t k).1.1.2):=psU (pf9 h)
 have r:=z.rm5 p
 have u:=z.sr9 h
 have v:=z.st5 p
 have w:=z.sc5 h (psU g)
 have e:=z.se5 h (psU g)
 have A:Rep j z.here (λ k=>(.inl 0:(t k).1.1.1.Path)):=by
   unfold Playhouse.here Playhouse.stepIn
   exact WdB115.rr5 _ _ _ (aR (λ P:Production=>P.Pad) p (z.pz5 p))
 have D:=dr5 p (z.pd5 p) r (z.pk5 p)
 have R:=p9 p r r
 have B:Rep j z.there (λ k=>(.inr 0:(t k).1.1.1.Path)):=by
   unfold Playhouse.there Playhouse.stepOut
   exact WdB115.rr5 _ _ _ (aR (λ P:Production=>P.Pad) p (z.pz5 p))
 have T:=p9 p q q
 have F:=pr5 p u q (z.sp5 h A) (z.sp5 h B)
 apply ((c9 p u T R (dr5 p q r e) F).eq_iff (c9 p u v R D w)).mpr
 exact ef5 λ k=>by
   apply DFunLike.ext;intro x
   exact Prod.ext ((t k).1.2.spool_ear (.inl 0) (t k).2 x) ((t k).1.2.spool_ear (.inr 0) (t k).2 x)
lemma spliceEar_pull (i):
   (z.spliceEar i).comp z.pull =
     ((Knobs.fst ..).comp z.slotPin).comp (z.splice i):=by
 obtain⟨j,t,g⟩:=xh5 (z.idx5 i)
 have h:=pf9 g
 have p:=z.k9 h
 have q:Rep j z.String.val (λ k=>(t k).1.1.2):=psU (pf9 h)
 have r:=z.rm5 p
 have u:=z.sr9 h
 have v:=z.st5 p
 have w:=z.sc5 h (psU g)
 have e:=z.se5 h (psU g)
 have A:Rep j z.here (λ k=>(.inl 0:(t k).1.1.1.Path)):=by
   unfold Playhouse.here Playhouse.stepIn
   exact WdB115.rr5 _ _ _ (aR (λ P:Production=>P.Pad) p (z.pz5 p))
 have D:=dr5 p (z.pd5 p) r (z.pk5 p)
 have R:=p9 p r r
 have F:=c9 p v R r (v9 p r r) D
 apply ((c9 p u q r e (z.sp5 h A)).eq_iff (c9 p u v r F w)).mpr
 exact ef5 λ k=>DFunLike.ext _ _ λ x=>(t k).1.2.spool_ear (.inl 0) (t k).2 x
theorem splice_pins (k i):
   ((z.cable k).image z.both).image ((z.spliceEar i).prod (z.spliceEar i))=z.pins z.v k:=by
 rw[← Zone.image_comp,spliceEar_both,Zone.image_comp,splice_cable]
theorem splice_pin (k i):
   ((z.cable k).image z.pull).image (z.spliceEar i)=z.pin z.v k:=by
 rw[← Zone.image_comp,spliceEar_pull,Zone.image_comp,splice_cable,Zone.image_comp]
end Run
namespace Playhouse
open Run NSA.ShelfModel Gems FQ Filter NSA.Transfer.Prog
variable (z:Playhouse)(v:View)
abbrev gala (r:Rack):Run:=⟨z,v,r⟩
private lemma so5 {j:j7}{P:Sample->Production}(h:Rep j z.p P):
   Rep j (z.gala v .solo).t9 (λ i=>(⟨⟨P i,(P i).Rim⟩,(P i).soloPanel⟩:tw9)):=by
 let y:=z.gala v .solo
 have p:=aR (λ P:Production=>P.Shape) h (y.rm5 h)
 have e:Rep j y.panel (λ i=>(P i).soloPanel):=by
   exact rBy h (λ P=>P.Panel P.Rim) (λ P=>P.soloPanel) (R5 p pl9)
 exact aR pl9 p e
def viola:(z.gala v .solo).Voices:=
 WdB115.r5 z.p (λ P=>P.soloPanel.T) (λ P=>()) (by
   apply eqU;intro j t p;exact (z.gala v .solo).s4 (z.so5 v p))
private lemma vo5 {j:j7}{P:Sample->Production}(h:Rep j z.p P):
   Rep j (z.viola v) (λ _=>()):=by
 unfold viola
 exact WdB115.rr5 _ _ _ h
lemma spliceEar_solo:(z.gala v .solo).spliceEar (z.viola v)=Knobs.id _:=by
 obtain⟨j,t,p⟩:=xh5 z.p
 let y:=z.gala v .solo
 exact ((y.se5 (z.so5 v p) (z.vo5 v p)).eq_iff (u2 (z:=y) p (y.rm5 p))).mpr
   (Eventually.of_forall λ _=>DFunLike.ext _ _ λ _=>rfl)
def resonate:(z.gala v .solo).Via (z.showing v).pairWire (z.gala v .solo).Sock:=
 WdB115.r5 z.p (λ P=>P.Satchel.Hom P.soloPanel.Sock) (λ P=>LinearMap.pi λ _:Unit=>LinearMap.id)
   (by apply eqU;intro j t p;let y:=z.gala v .solo
       exact viT (z:=y) (R:=y.view.pairWire) (S:=y.Sock) p (y.st5 p) (y.sr9 (z.so5 v p)))
theorem resonate_trace (k):
   (z.traceMask v k).image (z.resonate v)=(z.gala v .solo).cable k:=by
 have e:(z.resonate v).comp ((z.gala v .solo).splice (z.viola v))=Knobs.id _:=by
   obtain⟨j,t,p⟩:=xh5 z.p
   let y:=z.gala v .solo
   have q:=y.sr9 (z.so5 v p)
   have m:Rep j (z.resonate v) (λ i=>(LinearMap.pi λ _:Unit=>LinearMap.id:(t i).Satchel.Hom (t i).soloPanel.Sock)):=by
     unfold resonate
     exact WdB115.rr5 _ _ _ p
   have c:=c9 (z:=y) (R:=y.Sock) (S:=y.view.pairWire) (T:=y.Sock) (g:=z.resonate v) p q (y.st5 p) q m (y.sc5 (z.so5 v p) (z.vo5 v p))
   exact (c.eq_iff (u2 (z:=y) (R:=y.Sock) p q)).mpr (Eventually.of_forall λ _=>DFunLike.ext _ _ λ _=>rfl)
 rw[← (z.gala v .solo).splice_cable k (z.viola v),← Zone.image_comp,e,Zone.image_id]
theorem solo_pins (k):
   ((z.gala v .solo).cable k).image (z.gala v .solo).both=z.pins v k:=by
 have h:=(z.gala v .solo).splice_pins k (z.viola v)
 have e:
     ((z.gala v .solo).spliceEar (z.viola v)).prod ((z.gala v .solo).spliceEar (z.viola v)) =
       Knobs.id _:=by
   obtain⟨j,t,p⟩:=xh5 z.p
   let y:=z.gala v .solo
   have m:=y.rm5 p
   exact ((dr5 (z:=y) p m m (y.se5 (z.so5 v p) (z.vo5 v p))).eq_iff
     (u2 (z:=y) p (p9 (z:=y) p m m))).mpr
       (Eventually.of_forall λ _=>DFunLike.ext _ _ λ _=>rfl)
 rwa [e,Zone.image_id] at h
theorem solo_pin (k):
   ((z.gala v .solo).cable k).image (z.gala v .solo).pull=z.pin v k:=by
 have h:=(z.gala v .solo).splice_pin k (z.viola v)
 rwa [spliceEar_solo,Zone.image_id] at h
private lemma sub5.{u} {A:Type u} {s:Hy A}(P:A->Prop)(h:m5 s P=std True)
 {j:jj5} {t:Sample->A} (g:Rep j s t) (b:∀i,P (t i)):
 Rep j (cutH s P h) (λ i=>(⟨t i,b i⟩:Subtype P)):=by
 let y:=λ i=>(⟨t i,b i⟩:Subtype P)
 let x:=cutH s P h
 have e:m5 x Subtype.val=s:=(ce5 s P h).choose_spec
 have d:GermKit.G.map Subtype.val (germEquiv _ x)=GermKit.G.map Subtype.val (GermKit.g j y):=by
  change GermKit.G.map Subtype.val (germEquiv _ x)=GermKit.g j t
  rw[←rep_hy.mp g]
  exact (Equiv.apply_symm_apply (germEquiv _) _).symm.trans (congrArg (germEquiv _) e)
 apply rep_hy.mpr
 change germEquiv _ x=GermKit.g j y
 obtain⟨k,a,c,u,v⟩:=GermKit.pair_surj (germEquiv _ x) (GermKit.g j y)
 rw[←u,←v] at d ⊢
 have l:GermKit.g k (λ i=>(a i).val)=GermKit.g k (λ i=>(c i).val):=d
 exact GermKit.geq.mpr ((GermKit.geq.mp l).mono λ _ f=>Subtype.ext f)
private def prj5 (q:Subtype (λ x:(Σ P:Production,P.Shape)×Type=>
   ∃_:Finite x.2,x.1.2=Shape.pi (λ _:x.2=>x.1.1.Rim))):pl9 q.1.1:=
 letI:=q.2.choose
 Eq.mp (congrArg (λ S=>q.1.1.1.Panel S) q.2.choose_spec.symm) (q.1.1.1.piPanel q.1.2)
set_option maxHeartbeats 1300000 in
lemma spliceEar_big (j:Chorus):∃i,(z.gala v .big).spliceEar i=z.ear v j:=by
 let y:=z.gala v .big
 obtain⟨n,P,N,a,b⟩:=pair_rep_hy z.p (EjN 12)
 have d:=rep_hfin b
 have r:=y.rm5 a
 have f:Rep n y.feed.f (λ i=>(P i).frame):=R5 a Production.frame
 have c:=opack_rep Chorus y.feed.shapes (λ _=>y.view.rawWire.1) _ _
   (λ i _=>(P i).Rim) d r.type (λ _ s _ _=>r.ri s)
 have h:=v6 (W:=λ _:Chorus=>y.view.rawWire) (legal_fun λ j _ _=>legal_auto y.view.rawWire j)
   f d c (λ _=>inferInstance)
 have w:=aR (λ t:Production=>t.Shape) a h
 have t:=q8 w d
 have l:=sub5 _ ((std_truth _).symm.trans (congrArg std (eq_true (piPresent z v)))) t (λ _=>⟨inferInstance,rfl⟩)
 have u:Rep n y.t9 (λ i=>(⟨⟨P i,Shape.pi λ _:Fin (N i)=>(P i).Rim⟩,(P i).piPanel (Fin (N i))⟩:tw9)):=
   aR pl9 w (rBy l (λ q=>pl9 q.1.1) prj5 (R5 w pl9))
 obtain⟨g,J,e⟩:=d.exists_rep j
 obtain⟨i,k⟩:=((y.s4 u).ri g).exists_represented J
 have E:Rep g.stage (z.ear v j) (λ i=>((P (g i)).piPanel (Fin (N (g i)))).ear (J i)):=by
   apply dT
   · exact p7 (p7 (p7 (p7 (p7 (p7 models_empty (f.ri g)) (h.ri g))
       (r.ri g)) (d.ri g)) (c.ri g)) e
   · exact GermKit.pay_eq.mpr (Eventually.of_forall λ _=>Input.want_self _ _)
 exact ⟨i,((y.se5 (u.ri g) k).eq_iff E).mpr
   (Eventually.of_forall λ _=>DFunLike.ext _ _ λ _=>rfl)⟩
theorem big_pins (k j):
   (((z.gala v .big).cable k).image (z.gala v .big).both).image
     ((z.ear v j).prod (z.ear v j))=z.pins v k:=by
 obtain⟨i,e⟩:=z.spliceEar_big v j;rw[← e];exact Run.splice_pins ..
theorem big_pin (k j):
   (((z.gala v .big).cable k).image (z.gala v .big).pull).image (z.ear v j) =
     z.pin v k:=by
 obtain⟨i,e⟩:=z.spliceEar_big v j;rw[← e];exact Run.splice_pin ..
end Playhouse
end
-- OAI.NumberTheory.EllipticRank.Ambient.Gallery.Tapped
section
open Gate Gems FQ HX
namespace Run
variable (z:Run)
open NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog Filter
private abbrev spF5 {k:Gems.Grid}{a b:Shape k}{I:Type}(f:I->a.Hom b):Prop:=
 ∃d:(I->b.Sig) →ₗ[k.𝕜] a.Sig,d.comp (LinearMap.pi f)=LinearMap.id
private abbrev spl5 {t:Input}{I:NSA.Obj.{0}}{R S:t.Reg}(f:Arr I (t.Map R S)):Prop:=
 readProp _ (λ q=>spF5 q.2)
   (Prog.push _ (λ q=>q.2->q.1.1.2.Hom q.1.2) (Arr I (t.Map R S))
   (Prog.push _ (λ _=>Type) (fixed Type)
   (Prog.push _ (λ q=>Shape q.1.2.g) t.shapes
   (Prog.push _ (λ q=>Shape q.2.g) t.shapes
   (Prog.push Unit (λ _=>Frame) (fixed Frame) Prog.empty t.f) R.val) S.val) I) f)
section
variable {t:Input}{I:NSA.Obj.{0}}[t.G.Small I]{R S:t.Reg}{j:j7}{A:Sample->Frame}
 {B C:∀i,Shape (A i).g}{N:Sample->Type}{f:Arr I (t.Map R S)}
 {F:∀i,N i->(B i).Hom (C i)}(p:Rep j t.f A)(b:Rep j R.val B)(c:Rep j S.val C)(n:Rep j I N)(u:Rep j f F)
include p b c n u
private lemma spT5:Tr j (spl5 f) (λ i=>∃d:(N i->(C i).Sig) →ₗ[(A i).g.𝕜](B i).Sig,
   d.comp (LinearMap.pi (F i))=LinearMap.id):=
 tr_readProp _ _ _ _ (p7 (p7 (p7 (p7 (p7 models_empty p) b) c) n) u)
set_option maxHeartbeats 460000 in
private lemma w3 (l:spl5 f):
   ∃g:t.Map (t.many λ _:I=>S) R,t.knobs.compCore g (t.tuple (w:=λ _=>S) (a:=R) (λ i=>f i))=t.knobs.idCore R:=by
 classical
 obtain⟨r,_,h⟩:=reindex_of_eventually (((spT5 p b c n u).mp l).and
   ((rep_finite n).mp (t.G.small_hFinite I).out))
 let V:=λ i=>N (r i)
 letI:∀i,Finite (V i):=λ i=>(h i).2
 let W:I->t.Reg:=λ _=>S
 have e:=p.ri r
 have a:=b.ri r
 have y:=c.ri r
 have m:=n.ri r
 have d:=opack_rep I t.shapes (λ _=>S.val) _ _ (λ i _=>C (r i)) m y.type (λ _ g _ _=>y.ri g)
 have o:=v6 (W:=W) (legal_fun λ J _ _=>legal_auto S J) e m d (λ i=>(h i).2)
 have k:Rep r.stage (t.Map R S) (λ i=>(B (r i)).Hom (C (r i))):=by
   apply tTL
   · exact p7 (p7 (p7 models_empty e) a) y
   · rfl
 have D:=opack_rep I (fixed GermKit.D) (λ i=>ibox (f i)) _ _ (λ i j=>⟨_,F (r i) j⟩) m
   (rep_std _ GermKit.D) (λ i g j q=>rep_ibox (k.ri g)
     (rep_ieval (m.ri g) (k.ri g) ((u.ri r).ri g) q))
 let P:=λ i=>Shape.pi (λ _:V i=>C (r i))
 have E:Rep r.stage (t.tuple (w:=W) (a:=R) (λ i=>f i))
     (λ i=>(LinearMap.pi (F (r i)):(B (r i)).Hom (P i))):=by
   apply dT
   · exact p7 (p7 (p7 (p7 (p7 (p7 models_empty e) a) o) m) d) D
   · apply GermKit.pay_eq.mpr
     refine Eventually.of_forall λ i=>(Input.want_self _ _).trans ?_
     apply DFunLike.ext;intro x;funext v
     exact congrArg (λ g:(B (r i)).Hom (C (r i))=>g x) (Input.want_self _ (F (r i) v))
 have w:Rep r.stage (t.Map (t.many W) R) (λ i=>(P i).Hom (B (r i))):=by
   apply tTL
   · exact p7 (p7 (p7 models_empty e) o) a
   · rfl
 obtain⟨g,bg⟩:=w.exists_represented (λ i=>(h i).1.choose)
 have X:Rep r.stage (t.knobs.compCore g (t.tuple (w:=W) (a:=R) (λ i=>f i)))
     (λ i=>(h i).1.choose.comp (LinearMap.pi (F (r i)))):=by
   apply dT
   · exact p7 (p7 (p7 (p7 (p7 (p7 models_empty e) a) o) a) bg) E
   · rfl
 have Y:Rep r.stage (t.knobs.idCore R) (λ i=>(LinearMap.id:(B (r i)).Hom (B (r i)))):=by
   apply dT
   · exact p7 (p7 models_empty e) a
   · rfl
 exact ⟨g,(X.eq_iff Y).mpr (Eventually.of_forall λ i=>(h i).1.choose_spec)⟩
end
lemma tap_pin {t:FQ.Input}{I:NSA.Obj.{0}}[t.G.Small I]{R S:t.sig.Wire}
   (f:Arr I (t.Map R S)) (split:spl5 f)
   {H:HX t.G t.sig}{x:H.Pin ⊤ R}(h:∀i,H.act (f i) x=0):x=0:=by
 obtain⟨j,A,N,p,n⟩:=pair_rep_hy t.f I
 obtain⟨g,B,b⟩:=(os67 p).exists_rep R.val
 obtain⟨l,C,c⟩:=(os67 (p.ri g)).exists_rep S.val
 have e:=(p.ri g).ri l
 have m:=(n.ri g).ri l
 have q:Rep l.stage (t.Map R S) (λ i=>(B (l i)).Hom (C i)):=by
   apply tTL
   · exact p7 (p7 (p7 models_empty e) (b.ri l)) c
   · rfl
 obtain⟨r,F,u⟩:=(rep_arr m q).exists_rep f
 obtain⟨g,e⟩:=w3 (e.ri r) ((b.ri l).ri r) (c.ri r) (m.ri r) u split
 have:H.act (Knobs.tuple (W:=λ _=>S) (λ i=>f i)) x=0:=
   by
     have hw:Legal (λ _:I=>S):=legal_fun λ J _ _=>legal_auto S J
     refine Pin.pi_ext (λ a=>?_) hw
     rw[Pin.eval_act_tuple hw (legal_ieval_const f),h]
     simp
 change @Knobs.Arr.comp t.sig.toKnobs R (t.many λ _:I=>S) R g (Knobs.tuple (W:=λ _:I=>S) (λ i=>f i))=@Knobs.id t.sig.toKnobs R at e
 rw[← H.act_id x,←e];erw[HX.act_comp,this];exact HX.act_zero _
private abbrev ar5 (z:Run):Arr z.Path (z.feed.Map z.Sock z.String):=
 WdB115.r5 z.t9 (λ q=>q.1.1.Path->q.2.Sock.Hom q.1.2) (λ q=>q.2.spool)
   (by
     apply eqU;intro j t h
     exact rep_arr (R5 (z.k9 h) (λ P=>P.Path))
       (viT (R:=z.Sock) (S:=z.String) (z.k9 h) (z.sr9 h) (psU (pf9 h))))
lemma spool_pin {B:HX z.G z.feed.sig}{x:B.Pin ⊤ z.Sock}
   (h:∀a,B.act (z.spool a) x=0):x=0:=by
 refine tap_pin (t:=z.feed) (I:=z.Path) (R:=z.Sock) (S:=z.String) z.ar5 ?_ ?_
 · obtain⟨j,t,g⟩:=xh5 z.t9
   have U:Rep j z.ar5 (λ i=>(t i).2.spool):=by unfold ar5;exact WdB115.rr5 _ _ _ g
   apply (spT5 (t:=z.feed) (I:=z.Path) (f:=z.ar5) (R:=z.Sock) (S:=z.String) (z.t7 g) (z.sr9 g) (psU (pf9 g))
     (R5 (z.k9 g) (λ P=>P.Path)) U).mpr
   refine Eventually.of_forall λ i=>?_
   letI: AddCommMonoid (t i).2.Sock.Sig:=(t i).2.Sock.add.toAddCommMonoid
   letI: Module (t i).1.1.frame.g.𝕜 (t i).2.Sock.Sig:=(t i).2.Sock.mod
   letI: AddCommMonoid (t i).1.2.Sig:=(t i).1.2.add.toAddCommMonoid
   letI: Module (t i).1.1.frame.g.𝕜 (t i).1.2.Sig:=(t i).1.2.mod
   exact ⟨(t i).2.tape.symm.toLinearMap,DFunLike.ext _ _ λ x=>(t i).2.tape.symm_apply_apply x⟩
 · intro a
   obtain⟨j,t,u⟩:=xh5 (z.t4 a)
   have g:=pf9 u
   have U:Rep j z.ar5 (λ i=>(t i).1.2.spool):=by unfold ar5;exact WdB115.rr5 _ _ _ g
   have e:z.ar5 a=z.spool a:=(rep_ieval (psU u).type (viT (R:=z.Sock) (S:=z.String)
     (z.k9 g) (z.sr9 g) (psU (pf9 g))) U (psU u)).unique (z.sp5 g (psU u))
   rw[e];exact h a
variable {A:z.feed.sig.Wire}
def Tapped {B:HX z.G z.feed.sig} (U:B.Zone z.Sock) (f:z.Via z.Sock A):=
 ∀a,U.image (z.spool a)=⊥∨∃g:z.Via A z.String,z.spool a=g.comp f
variable {z} {f:z.Via z.Sock A}
lemma Tapped.dim {B:HX z.G z.feed.sig} {U:B.Zone z.Sock}
   (h:z.Tapped U f):(U.image f).dim=U.dim:=by
 refine Zone.dim_image_of_inj λ x hx e=>z.spool_pin λ a=>?_
 rcases h a with l | ⟨g,r⟩
 · simpa only [l,Zone.mem_bot] using Zone.act_mem_image (z.spool a) hx
 · rw[r,HX.act_comp,e];simp
variable {U:z.C.Zone z.Sock}
lemma Tapped.red (h:z.Tapped U f) (p):z.Tapped (z.base.red₂ p U) f:=by
 intro a
 rcases h a with l | r
 · left;refine eq_bot_iff.mpr ((z.base.Q.image_red_le p U _).trans ?_)
   rw[l,QBar.red_bot]
 · right;exact r
lemma Tapped.redImage (h:z.Tapped U f)(p):
   z.base.red₂ p (U.image f)=(z.base.red₂ p U).image f:=by
 refine (Zone.eq_of_le_of_dim_ge (z.base.Q.image_red_le ..) ?_).symm
 rw[(h.red p).dim,QBar.dim_red,QBar.dim_red,h.dim]
variable (z)
lemma tapped_pull (h:∀a,a≠z.here->U.image (z.spool a)=⊥):
   z.Tapped U z.pull:=by
 intro a;by_cases eq:a=z.here
 · subst a;right
   refine ⟨Knobs.id (K:=z.feed.sig.toKnobs) _,?_⟩
   obtain⟨j,t,u⟩:=xh5 (z.t4 z.here)
   have g:=pf9 u
   have f:=z.sp5 g (psU u)
   have p:=z.k9 g
   have q:Rep j z.String.val (λ i=>(t i).1.1.2):=psU (pf9 g)
   exact (f.eq_iff (c9 p (z.sr9 g) q q (u2 p q) f)).mpr
     (Eventually.of_forall λ _=>DFunLike.ext _ _ λ _=>rfl)
 · left;exact h a eq
end Run
end
end OAI.NumberTheory.EllipticRank.Casting
end
-- OAI.NumberTheory.EllipticRank.ANG.Shaded
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG
open Wind
variable {ι:Type} [Fintype ι] {E:Studio ι}
variable {A B D:Type}
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open LEX.Env Filter
variable {k:Sector ι} {m:ℕ} [NeZero m]
open Spectrum
variable {τ:E.lex.Trace} {X:Exact E.Ω}
lemma fee_add [Add A](g:τ.Good X) {x y:E.Ω->A}
   (h:τ.Live X x) (j:τ.Live X y):
   τ.H X (x+y)≤τ.H X x+τ.H X y:=
 (g.H_mono (h.pair j) (λ _ _=>congrArg (λ z:A × A=>z.1+z.2))).trans (g.H_pair h j)
lemma live_const {x:E.Ω->A} (e:∀u v,x u=x v):τ.Live X x:=
 .le (Flow.Test.exact_le.mpr λ _ _ _=>e _ _)
variable {T:SKU E.K A} {r r' s s' b b':ℝ}
   {x y u v:E.Ω->A->ℤ}
   {f g:E.Ω->A->ZMod m}
lemma Clear.mono (h:Clear k T r s x)(hr:r≤ r')(hs:s≤ s'):
   Clear k T r' s' x where
 lit:=h.lit.mono λ _ m=>m.mono hr
 typed:=h.typed
 fits u i:=(h.fits u i).trans (mul_le_mul_of_nonneg_right hs (Real.exp_pos _).le)
namespace Shade
lemma mono (h:Shade τ X k T r s b f x u)
   (hr:r≤ r') (hs:s≤ s') (hb:b≤ b'):
   Shade τ X k T r' s' b' f x u:=
 {h with
   fits:=λ u i=>(h.fits u i).trans (mul_le_mul_of_nonneg_right hs (Real.exp_pos _).le)
   wash:=h.wash.mono λ _ m=>m.mono hr
   price:=h.price.trans hb }
lemma ghost_color (h:Shade τ X k T r s b f x u)(i:A):
   Colorful (λ t=>castLetter m u t i):=
 h.colorful.map λ z=>(z i:ZMod m)
lemma diff_holds [Finite A]
   (h:Shade τ X k T r s b f x u)
   {R:Realm E} {p} (e:R.Holds u p):
   R.Holds (f - castLetter _ x) p:=
 Realm.Holds.pi λ i=>(h.tracks i).symm.holds (proj_holds k (h.ghost_color i)
   (e.map λ z=>(z i:ZMod m)))
lemma zero (good:τ.Good X):
   Shade τ X k T r 0 0 (0:E.Ω->A->ZMod m) 0 0 where
 typed:=.zero
 fits _ _:=by simp
 colorful:=.zero
 live:=live_const λ _ _=>rfl
 ghost:=live_const λ _ _=>rfl
 price:=(good.H_zero λ _ _=>rfl).le
 wash:=.of_forall λ _=>Wash.zero
 tracks i:=by
   simp only[castLetter,Pi.zero_apply,Int.cast_zero,sub_zero]
   exact (agree_zero.mpr (proj_black (x:=(0:E.Ω->ZMod m)) k .zero .zero)).symm
lemma neg (h:Shade τ X k T r s b f x u)
   (good:τ.Good X):
   Shade τ X k T r s b (-f) (-x) (-u) where
 typed:=h.typed.neg
 fits z i:=by simpa using h.fits z i
 colorful:=h.colorful.neg
 live:=h.live.map (-·)
 ghost:=h.ghost.map (-·)
 price:=(good.H_mono h.ghost (λ _ _=>congrArg (-·))).trans h.price
 wash:=h.wash.mono λ _ m=>m.neg
 tracks i:=by
   simp only[castLetter,Pi.neg_apply,Int.cast_neg,show ∀x y:ZMod m,-x - -y=-(x-y) from λ _ _=>by abel]
   exact (h.tracks i).neg.trans (proj_neg _ (h.ghost_color i)).symm
lemma add (h:Shade τ X k T r s b f x u)
   (j:Shade τ X k T r s' b' g y v)
   (good:τ.Good X):
   Shade τ X k T r (s+s') (b+b') (f+g) (x+y) (u+v) where
 typed:=h.typed.add j.typed
 fits z i:=by
   simp only[Pi.add_apply,Int.cast_add,add_mul]
   exact (abs_add_le ..).trans (add_le_add (h.fits z i) (j.fits z i))
 colorful:=h.colorful.add j.colorful
 live:=h.live.map₂ j.live (·+·)
 ghost:=h.ghost.map₂ j.ghost (·+·)
 price:=(fee_add good h.ghost j.ghost).trans (add_le_add h.price j.price)
 wash:=(h.wash.and j.wash).mono λ _ m=>m.1.add m.2
 tracks i:=by
   simp only[castLetter,Pi.add_apply,Int.cast_add,← sub_add_sub_comm]
   exact ((h.tracks i).add (j.tracks i)).trans (proj_add _ (h.ghost_color i) (j.ghost_color i)).symm
end Shade
lemma Clear.shade [PrismAPI] [IsGalois ℚ E.K]
   (h:Clear k T r s x) (good:τ.Good X) (l:τ.Live X x):
   Shade τ X k T r s 0 (castLetter m x) x 0 where
 typed:=h.typed
 fits:=h.fits
 colorful:=.zero
 live:=l
 ghost:=live_const λ _ _=>rfl
 price:=(good.H_zero λ _ _=>rfl).le
 wash:=h.lit.mono λ _ q=>q.wash
 tracks i:=by
   simp only[castLetter,Pi.zero_apply,Int.cast_zero,sub_self]
   exact (agree_zero.mpr (proj_black (x:=(0:E.Ω->ZMod m)) k .zero .zero)).symm
namespace Shaded
lemma mono (h:Shaded τ X k T r s b f)
   (hr:r≤ r') (hs:s≤ s') (hb:b≤ b'):
   Shaded τ X k T r' s' b' f:=by
 obtain⟨_,_,a⟩:=h;exact ⟨_,_,a.mono hr hs hb⟩
lemma zero (good:τ.Good X):
   Shaded τ X k T r 0 0 (0:E.Ω->A->ZMod m):=
 ⟨_,_,Shade.zero good⟩
lemma neg (h:Shaded τ X k T r s b f)(good:τ.Good X):
   Shaded τ X k T r s b (-f):=by
 obtain⟨_,_,a⟩:=h;exact ⟨_,_,a.neg good⟩
lemma add (h:Shaded τ X k T r s b f)
   (j:Shaded τ X k T r s' b' g) (good:τ.Good X):
   Shaded τ X k T r (s+s') (b+b') (f+g):=by
 obtain⟨_,_,a⟩:=h
 obtain⟨_,_,c⟩:=j
 exact ⟨_,_,a.add c good⟩
lemma sum {I:Type*}(good:τ.Good X)(w:Finset I)
   (s b:I->ℝ) (f:I->E.Ω->A->ZMod m)
   (h:∀i ∈ w,Shaded τ X k T r (s i) (b i) (f i)):
   Shaded τ X k T r (∑ i ∈ w,s i) (∑ i ∈ w,b i) (∑ i ∈ w,f i):=by
 classical
 induction w using Finset.induction_on with
 | empty=>simpa using zero good
 | @insert i w n ih=>
   simp only[Finset.sum_insert n]
   exact (h _ (by simp)).add (ih λ _ a=>h _ (Finset.mem_insert_of_mem a)) good
lemma finsum {I:Type*} [Finite I](good:τ.Good X)
   (f:I->E.Ω->A->ZMod m)
   (h:∀i,Shaded τ X k T r s b (f i)):
   Shaded τ X k T r (Nat.card I*s) (Nat.card I*b) (∑ᶠ i,f i):=by
 have:=Fintype.ofFinite I
 rw[finsum_eq_sum_of_fintype,Nat.card_eq_fintype_card]
 simpa using sum good Finset.univ (λ _=>s) (λ _=>b) f (λ i _=>h i)
end Shaded
end OAI.NumberTheory.EllipticRank.ANG
end
end
-- OAI.NumberTheory.EllipticRank.ANG.Paint.Pmix
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG
open OAI.NumberTheory.RankCircuits Spectrum DeskTheory Wind
open scoped NumberField
variable {S:Scene} {K:Type} [Field K] [NumberField K] {P:Setup K S}
variable {α β A:Type} {p:Nat.Primes}
variable {ι:Type} [Fintype ι] {a:Chart S ι} {k:Sector ι}
variable {w:World S p α} {U:Set (Space ι)}
variable {F:Frame S}
abbrev iproj (w:World S p α)(F:Frame S)(U:Set F.M)
   (x:α->ℤ):=w.proj F U (λ u=>(x u:Ainf p))
def Bare (w:World S p α) (F:Frame S) (U:Set F.M) (x:α->ℤ):Prop:=
 iproj w F U x=0
lemma bare_zero {U:Set F.M}:Bare w F U 0:=by
 unfold Bare iproj
 rw[show (λ u=>((0:α->ℤ) u:Ainf p))=0 from funext λ _=>Int.cast_zero,map_zero]
lemma Bare.sub {U:Set F.M} {x y:α->ℤ}
   (h:Bare w F U x) (j:Bare w F U y):
   Bare w F U (x-y):=by
 unfold Bare iproj at *
 rw[show (λ u=>((x-y) u:Ainf p))=(λ u=>(x u:Ainf p)) - (λ u=>(y u:Ainf p))
   from funext λ _=>Int.cast_sub ..,map_sub,h,j,sub_self]
lemma bare_form {U:Set F.M} [Finite A] {x:α->A->ℤ}
   (h:∀i,Bare w F U (λ u=>x u i)) (φ:(A->ℤ) →+ ℤ):
   Bare w F U (φ ∘ x):=by
 classical
 let:=Fintype.ofFinite A
 have e:φ ∘ x=∑ i:A,φ (Pi.single i 1) • (λ u=>x u i):=by
   funext u
   simp only[Function.comp_apply,Finset.sum_apply,Pi.smul_apply]
   calc φ (x u)=φ (∑ i:A,x u i • Pi.single i 1):=by
                     congr 1;ext;simp[Pi.single_apply]
        _=_:=by simp only[map_sum,map_zsmul,smul_eq_mul,mul_comm]
 let M:AddSubgroup (α->ℤ):={
   carrier:={x | Bare w F U x}
   zero_mem':=bare_zero
   ,add_mem':=λ {x y} hx hy=>by simpa using Bare.sub hx (Bare.sub bare_zero hy)
   neg_mem':=λ {x} hx=>by simpa using Bare.sub bare_zero hx }
 rw[e]
 exact M.sum_mem (λ i _=>M.zsmul_mem (h i) _)
lemma haze_form [Finite A] {x:α->A->ℤ}
   (h:∀i,HazeAt a k w (λ u=>x u i)) (φ:(A->ℤ) →+ ℤ):
   HazeAt a k w (φ ∘ x):=
 λ U c b g=>bare_form (λ i=>h i U c b g) φ
lemma bare_form_oe {U:Set F.M} [Finite A] {x:α->A->ℤ}
   (h:∀i,Bare w F U (λ u=>x u i)) (φ:(A->ℤ) →+ 𝓞 K):
   w.M.oe F U (w.signal (φ ∘ x))=0:=by
 let B:=Module.Free.chooseBasis ℤ (𝓞 K)
 apply Over.ext B
 intro i
 erw[Model.coord_oe,World.coord_signal,map_zero]
 exact bare_form h ((B.coord i).toAddMonoidHom.comp φ)
variable [IsGalois ℚ K] [PrismAPI]
lemma oe_branch {v:FinEmb K p} {n}
   {M:Model S (Cp p)} {x:Over K (W p M.A)}
   (h:x ∈ W.branch v 0 ^ n) (U:Set F.M):
   M.oe F U x ∈ W.branch v 0 ^ n:=by
 obtain⟨P,_⟩:=PrismAPI.fine v 0 1 one_pos
 let j:WPrism.Shift 0:=⟨0,le_rfl⟩
 obtain⟨z,hz⟩:=(P.mem_branch_self j n _).mp h
 apply (P.mem_branch_self j n _).mpr
 rw[hz,← map_pow,P.overMap_eq,M.oe_scalar_mul]
 exact dvd_mul_right _ _
variable {x:α->A->ℤ} {y:α->ℤ} {l z:Sector ι} {δ:ℝ} {j:Band}
abbrev mix (x:α->A->ℤ) (y:α->ℤ):=λ u i=>x u i*y u
lemma pmix [Finite A] {φ:(A->ℤ) →+ 𝓞 K} {v:FinEmb K p} {n} {i:Band}
   (hw:w.Forward)
   (hx:∀d,HazeAt a k w (λ u=>x u d)) (hy:HazeAt a l w y)
   (tx:w.Tag (frame a) ((frame a).slab i) v n (φ ∘ x))
   (h:Grazes k l z δ) (s:Shim δ i j)
   (cell:IsCell U) (band:U ⊆ (frame a).slab j)
   (inCone:∀q ∈ U,mom ι q ∈ z.cone):
   w.Tag (frame a) U v n (φ ∘ mix x y):=by
 unfold World.Tag
 have e:w.M.oe (frame a) U (w.signal (φ ∘ mix x y)) =
     w.M.oe (frame a) U (Over.ofL K (sig w y) *
       w.M.oe (frame a) ((frame a).slab i) (w.signal (φ ∘ x))):=by
   let B:=Module.Free.chooseBasis ℤ (𝓞 K)
   apply Over.ext B
   intro d
   erw[Model.coord_oe,World.coord_signal,Model.coord_oe,
     Over.coord_ofL_mul,Model.coord_oe,World.coord_signal]
   let f:=(B.coord d).toAddMonoidHom.comp φ
   change w.M.wact.e (frame a) U (sig w (f ∘ mix x y))=_
   rw[mul_comm,show sig w (f ∘ mix x y)=sig w (f ∘ x)*sig w y from ?_]
   · exact trim_signal hw (haze_form hx f) hy h s cell band inCone
   unfold sig
   rw[← map_mul]
   apply congrArg
   funext u
   rw[Pi.mul_apply,Function.comp_apply,show mix x y u=y u • x u by ext d;simp[mix,mul_comm],
       map_zsmul,smul_eq_mul,Int.cast_mul,mul_comm,Function.comp_apply]
 rw[e]
 exact oe_branch (Ideal.mul_mem_left _ _ tx) _
omit [NumberField K] [IsGalois ℚ K] [PrismAPI] in
lemma shim_inside {c:Stripe K A} {r:ℝ}
   (ij:SKU.In c (r+2*δ) j) (hn:0≤δ) (hs:δ≤1/2):
   ∃i,SKU.In c r i∧Shim δ i j:=by
 have e:1≤(1-δ)*Real.exp (2*δ):=calc
   1≤(1-δ)*(2*δ+1):=by nlinarith
   _≤_:=mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by linarith)
 have m:=mul_pos c.band.pos (Real.exp_pos r)
 have l:c.band.a*Real.exp r < (1-δ)*j.a:=calc
   _≤(c.band.a*Real.exp r)*((1-δ)*Real.exp (2*δ)):=le_mul_of_one_le_right m.le e
   _=(1-δ)*(c.band.a*Real.exp (r+2*δ)):=by rw[Real.exp_add];ring
   _ < _:=mul_lt_mul_of_pos_left ij.1 (by linarith)
 obtain⟨a,u,v⟩:=exists_between l
 obtain⟨b,p,q⟩:=exists_between ij.2
 have lt:=v.trans ((mul_le_of_le_one_left j.pos.le (by linarith:1-δ≤1)).trans_lt (j.lt.trans p))
 exact ⟨⟨a,b,m.trans u,lt⟩,⟨u,q⟩,⟨by linarith,v,p⟩⟩
def Inky (a:Chart S ι)(z:Sector ι)(T:SKU K A)(trim:ℝ)(d:Desk P α)
   (x:α->A->ℤ):Prop:=
 ∀v,∀c ∈ T.stripes,∀j,SKU.In c trim j →
   ∀U:Set (Space ι),IsCell U->U ⊆ (frame a).slab j →
   (∀q ∈ U,mom ι q ∈ z.cone) →
     (d.world v).Tag (frame a) U (v.2.comp c.emb) c.m (c.form ∘ x)
lemma pmix_inky [Finite A] {T:SKU K A} {r:ℝ} {d:Desk P α}
   (hw:∀v,(d.world v).Forward)
   (hx:Lit a k T r d x) (hy:Haze a l d y)
   (h:Grazes k l z δ) (hn:0≤δ) (hs:δ≤1/2):
   Inky a z T (r+2*δ) d (mix x y):=by
 intro v c m j ij U cell band g
 obtain⟨i,ii,s⟩:=shim_inside ij hn hs
 exact pmix (hw v) (λ u=>hx.2 u v) (hy v) (hx.1 v c m _ i ii) h s cell band g
end OAI.NumberTheory.EllipticRank.ANG
end
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA
open ShelfModel Transfer Transfer.Prog
universe u v
variable {j b:Stage} {p:Prop} {G:Type u} {A:G->Type v} {I:Obj.{v}} {e:Prog.Env G}
variable {s:Sample->G} {y: ∀i,A (s i)} {x:I} {f: ∀t,A t}
open OAI.NumberTheory.EllipticRank.Casting.Run (Y Z O)
open OAI.NumberTheory.EllipticRank.Casting.Run
private abbrev zj:=@Models.reidx j G e s
private abbrev zf:=@Prog.fits j G A f e I s
private abbrev zd (w:I) (a:Sample->Type v):=@discharge j b p I w a
private abbrev zx (w:I) (a:Type v):=@dischargeFixed j b p I w a
private abbrev zb:=doneBase j p
private abbrev zc:=doneClose b p
private abbrev zs {C:Type u}:=@rep_std j C
private abbrev T {C:Sample->Type v} {w: ∀i,C i}:=@Rep.reidx j I C x w
private abbrev zu (u:Prog.Env G) (F:G->Type v) {J:Obj.{v}} (w:J):=Prog.push G F J u w
private abbrev zv (u:Prog.Env G)(A:G->Type v)(f: ∀t,A t)(I:Obj.{v})
   (h:Prog.Fits G A f u I):=Prog.read G A f u I h
private abbrev zn (u:Prog.Env G) (F:G->Type v):=Prog.readType G F u
end
noncomputable section
open OAI.NumberTheory.EllipticRank in
private abbrev zF (z:FQ.Input):=zu OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog.empty (λ _=>FQ.Frame) z.2
end
-- OAI.NumberTheory.EllipticRank.Desk.Order
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Desk
open OAI.NumberTheory.RankCircuits NSA Growth ScaleSeq HX Casting Square
namespace Roost
open FQ
variable (z:Roost) {x y:(Hy ℝ)} {s:Slot}
open Flux Gems NSA.Transfer.Prog NSA.Pin35 Casting.Run
local instance:z.H.G.Light z.H.primes:=(z.raw .high).g_small
local instance:(z.input .high).G.Light (z.input .high).marks:=(z.input .high).marks_light
lemma mesh:MeshLaw z.M.toParams:=
 MeshParameters.law z.ready.watered.rooted.mesh
variable {c:Quote} {f:z.M.Cart}
lemma cash_bound (h:z.M.Client c):
   z.M.cashBound c≤2*Slack 580000000:=by
 linarith [z.mesh.slack h,(z.mesh.floor h).2,(z.mesh.target h).2,
   Slack_positive 580000000]
lemma cash_abs (h:z.M.Client c):
   |z.M.cashBound c|≤2*Slack 580000000:=by
 rw[abs_of_nonneg]
 · exact z.cash_bound h
 ·
   unfold Params.cashBound
   exact add_nonneg (mul_nonneg (h.wide rfl).2.1.1 c.s.nu_pos.le)
     (mul_nonneg (div_nonneg (zero_le_one.trans z.M.bound_K0.1) (by norm_num)) c.s.self_pos.le)
private abbrev cf5 (p:Soundstage) (v w:View) (a:(p.raw v).Cart):(p.raw w).Cart:=a
private lemma ff5 (p:Soundstage)(v w:View) {a:(p.raw v).Cart}:
   (p.raw v).Filled c a->(p.raw w).Filled c (cf5 p v w a):=id
private abbrev fc5 (a:z.M.Cart):z.H.Cart:=cf5 z.sound .mid .high a
private lemma cb5 (p:Soundstage)(v w:View)(a:Quote):
   (p.raw v).cashBound a=(p.raw w).cashBound a:=rfl
lemma upper_sale (h:z.M.Client c)(hf:z.M.Filled c f):
   z.H.costCart c (z.fc5 f) ⊥≤ z.H.G.res (z.M.cashBound c):=by
 erw[cb5 z.sound .mid .high c,← mul_one (z.H.G.res _)]
 exact z.ready.sale .high .solo (z.upstairs h) (ff5 z.sound .mid .high hf)
abbrev padWire:=
 @Knobs.prod z.H.sigX.toKnobs (Knobs.pi λ _:Quota=>z.H.w) z.H.w
def stencil (a:(z.showing .high).U):z.pool.Paint z.padWire where
 src:=(z.paint a).src
 batch:=(z.paint a).batch
 trap:=(z.paint a).trap
 out:=z.t.out
 lock:=(z.paint a).lock
 fine:=(z.paint a).fine
 allowed:=(z.paint a).allowed
lemma read_stencil (a):
   (z.stencil a).read z.high=(z.traceMask .high a).image z.t.out:=by
 let t:=z.traceMask .high a
 have e:t.ker (0:z.H.sigX.Arr _ (z.showing .high).pairWire)=t:=by
   apply Zone.ext;intro x;simp[Zone.mem_ker]
 exact congrArg (·.image z.t.out) e
lemma mask_cost (h:z.M.Client c)(hf:z.M.Filled c f):
   z.H.costCart c (z.fc5 f) ⊥=z.high.ht ((z.stencil (z.t.cart c (z.fc5 f))).read z.high):=by
 rw[read_stencil,← z.signed.mask (z.upstairs h) (ff5 z.sound .mid .high hf)]
 have hb:(z.H.X c.s).hull ⊥=⊥:=by
   apply Obj.Sub.zone_injective;simp[Obj.hull]
 rw[Plates.costCart,hb];rfl
abbrev oracle:=(prediction z.high z.pool).choose
set_option maxHeartbeats 600000 in
def assess {u:Input}
   (p:zn (zF u) (λ q=>∀B:Shape q.2.g,Dye q.2 B->ℝ))
   (B s:u.Reg) (x:u.Ore s) (t:u.Reg) (f:u.Map s B) (g:u.Map s t):(Hy ℝ):=
 let f5:=f
 let g5:=g
 (zv (zu (zu (zu (zu (zu (zu (zu (zF u) (λ R=>∀B₀:Shape (R.2.g),(Flux.Dye R.2 B₀)->ℝ) p) (λ R=>Shape (R.1.2.g)) B.1) (λ R=>Shape (R.1.1.2.g)) s.val) (λ R=>Bundle (R.1.1.1.2.C) R.2) x) (λ R=>Shape (R.1.1.1.1.2.g)) t.val) (λ R=>Shape.Hom R.1.1.2 R.1.1.1.2) f) (λ R=>Shape.Hom R.1.1.1.2 R.1.2) g) (λ R=>ℝ) (λ R=>R.1.1.1.1.1.1.2 R.1.1.1.1.1.2 (Flux.Dye.mk R.1.1.1.1.2 R.1.1.1.2 R.1.1.2 R.1.2 R.2)) (fixed ℝ) (zc (λ _=>zx u.2 _ (zs Frame) (λ _ a=>zd B.1 _ (O (Y a)) (λ b _ c=>zd s.val _ (O (Y (T a b))) (λ e _ f=>zd x _ (O (Z (Y (T (T a b) e)) f)) (λ g _ h=>zd t.val _ (O (Y (T (T (T a b) e) g))) (λ i _ j=>zd f5 _ (O (zj (zj (Z (Z (Y (T (T a b) e)) f) (T c e)) g) i)) (λ k _ l=>zd g5 _ (O (zj (Z (zj (zj (Z (Y (T (T a b) e)) f) g) i) j) k)) (λ m _ n=>zd p _ (O (Y (T (T (T (T (T (T a b) e) g) i) k) m))) (λ o _ q=>zb (zf (Z (Z (Z (Z (Z (Z (Z (Y (T (T (T (T (T (T (T a b) e) g) i) k) m) o)) q) (T (T (T (T (T (T c e) g) i) k) m) o)) (T (T (T (T (T f g) i) k) m) o)) (T (T (T (T h i) k) m) o)) (T (T (T j k) m) o)) (T (T l m) o)) (T n o)) (zs ℝ)))))))))))))
def amount (a:(z.showing .high).U):(Hy ℝ):=
 assess z.oracle z.padWire (z.showing .high).pairWire
   ((z.showing .high).note ((z.showing .high).mask a))
   (z.showing .high).pairWire z.t.out 0
def chart:(NSA.Arr ((z.showing .high).U) ((fixed ℝ))):=opack z.amount
open NSA.Transfer NSA.ShelfModel
private lemma ip5 {A B:NSA.Obj.{0}} {j:Stage} {a b:Sample->Type}
  (ha:Rep j A a) (hb:Rep j B b) {f:A->B} (g:∀i,a i->b i)
  (h:∀(u:A)(r:Reidx j)(x:∀i,a (r i)),Rep r.stage u x->Rep r.stage (f u) (λ i=>g (r i) (x i))) (u:A):
  opack f u=f u:=by
 obtain⟨r,x,p⟩:=ha.exists_rep u
 exact Rep.unique (rep_ieval (ha.ri r) (hb.ri r) ((opack_rep _ _ _ _ _ _ ha hb h).ri r) p) (h u r x p)
private abbrev rd5.{u,v} {j:Stage}{G:Type u}{A:G->Type v}{e:Prog.Env G}{s:Sample->G}
  {I:NSA.Obj.{v}}{f:∀g,A g}{h:Prog.Fits G A f e I}:=@rep_read j G A f e I h s
private lemma prw5 (u:FQ.Input)(a:u.Reg) {j:Stage} {v:Sample->FQ.Frame}
 {b:∀i,Gems.Shape (v i).g} (p:Rep j u.f v) (q:Rep j a.val b):
 Rep j (u.pair a a).val (λ i=>Gems.Shape.prod (b i) (b i)):=by
 change Rep j (u.pairShape a.val a.val) _
 unfold Input.pairShape
 exact rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
 (models_push _ _ _ _ _ _ _ (Y (B:=λ _=>FQ.Frame) (I:=fixed FQ.Frame) p) q) q)
set_option maxHeartbeats 950000 in
lemma chart_ok (a):z.chart a=z.amount a:=by
 obtain⟨j,P,h⟩:=xh5 z.p
 have U:Rep j (z.showing .high).U (λ i=>(P i).U):=R5 h (λ p=>p.U)
 have F:Rep j (z.input .high).f (λ i=>(P i).frame):=R5 h Production.frame
 have S:Rep j (z.showing .high).padWire.val (λ i=>(P i).Stereo (P i).shard):=rd5 (Y h)
 have T:Rep j (z.showing .high).pairWire.val (λ i=>Shape.prod ((P i).Stereo (P i).shard) ((P i).Stereo (P i).shard)):=
   prw5 (z.input .high) (z.showing .high).padWire (v:=λ i=>(P i).frame) (b:=λ i=>(P i).Stereo (P i).shard) F S
 have I:Rep j (z.input .high).shapes (λ i=>Shape (P i).frame.g):=O (Y F)
 obtain⟨r,b,B⟩:=I.exists_rep z.padWire.val
 have H:Rep r.stage ((z.input .high).Map (z.showing .high).pairWire z.padWire)
     (λ i=>(Shape.prod ((P (r i)).Stereo (P (r i)).shard) ((P (r i)).Stereo (P (r i)).shard)).Hom (b i)):=by
   apply Casting.Run.tTL
   · exact Z (Z (Y (F.ri r)) (T.ri r)) B
   · rfl
 obtain⟨s,d,D⟩:=H.exists_rep z.t.out
 have G:Rep j ((z.input .high).Map (z.showing .high).pairWire (z.showing .high).pairWire)
     (λ i=>(Shape.prod ((P i).Stereo (P i).shard) ((P i).Stereo (P i).shard)).Hom (Shape.prod ((P i).Stereo (P i).shard) ((P i).Stereo (P i).shard))):=by
   apply Casting.Run.tTL
   · exact Z (Z (Y F) T) T
   · rfl
 obtain⟨t,e,E⟩:=((G.ri r).ri s).exists_rep 0
 have L:Rep j (zn (zF (z.input .high)) (λ q=>∀B:Shape q.2.g,Dye q.2 B->ℝ))
    (λ i=>∀B:Shape (P i).frame.g,Dye (P i).frame B->ℝ):=O (Y F)
 obtain⟨v,p,Q⟩:=(((L.ri r).ri s).ri t).exists_rep z.oracle
 let w:=(r.comp s).comp t
 refine ip5 ((U.ri w).ri v) (rep_std _ ℝ)
   (λ i x=>p i (b (s (t (v i)))) (Dye.mk _ ((P (w (v i))).script.note (P (w (v i))).shard (.mask (some x))) _ (d (t (v i))) (e (v i)))) ?_ a
 intro u l x R
 have C:=((h.ri w).ri v).ri l
 have M:Rep l.stage ((z.showing .high).mask u) (λ i=>(.mask (some (x i)):(P (w (v (l i)))).script.Mark)):=rd5 (Z (Y C) R)
 have N:Rep l.stage ((z.showing .high).note ((z.showing .high).mask u))
   (λ i=>(P (w (v (l i)))).script.note (P (w (v (l i)))).shard (.mask (some (x i)))):=rd5 (Z (Y C) M)
 have W:=((T.ri w).ri v).ri l
 apply Casting.Run.dT
 · exact Z (Z (Z (Z (Z (Z (Z (Y (((F.ri w).ri v).ri l)) (Q.ri l))
   ((((B.ri s).ri t).ri v).ri l)) W) N) W) (((D.ri t).ri v).ri l)) ((E.ri v).ri l)
 · rfl
def guess (c:Quote) (f:z.M.Cart):=z.chart (z.t.cart c (z.fc5 f))
lemma guess_quality (h:z.M.Client c)(hf:z.M.Filled c f):
   z.H.G.Mod (z.guess c f) ∧
   z.H.costCart c (z.fc5 f) ⊥≤ z.H.G.res (z.guess c f) ∧
   z.H.G.res (z.guess c f)≤(1+z.high.δ)*z.H.costCart c (z.fc5 f) ⊥:=by
 rw[z.mask_cost h hf,guess,z.chart_ok]
 exact (prediction z.high z.pool).choose_spec _ (z.stencil (z.t.cart c (z.fc5 f)))
private lemma sc5 {i j:ℕ}(h:i<j):EjS i≤ EjS j:=
 le_of_lt λ k=>Ej_gap h (((EjS_cmp j).2.change k).change (EjS_cmp i).1)
private lemma ep5 (i:ℕ):0<Ej i:=zero_lt_two.trans_le (Ej_two_le i)
private lemma gap5 {i j:ℕ} (h:i<j): (EjS i).Tiny (Ej j)⁻¹:=
 K36.inv (λ k=>Ej_gap h (k.change (EjS_cmp _).1))
private lemma ca5 {G:Scale}(h:EjS 17≤ G) {x:G.R} {u:Hy ℝ}
   (p:0≤ x) (q:x≤ G.res u) (m:|u|≤2*Slack 580000000):(EjS 1).Mod x.val:=by
 have l:EjS 1≤ G:=(sc5 (by decide:1<17)).trans h
 have a:= (Slack_growth 580000000).2.2.1
 rw[Slack_zero,← Ej_zero] at a
 have b:(EjS 1).Mod u:=Grow.trans (Grow.of_abs_le (m.trans (le_abs_self _))) ((B35.twoMod _).mul
  (B35.down (EjS_cmp 1).2 (Slack_positive _).le (a.trans (Ej_trigger 1).1)))
 have t:=Scale.R.le_iff.mp p
 rw[Scale.R.val_zero] at t
 exact B35.bounded (Scale.mod_zero _) (B35.resMod l b) (B35.weaken l t)
  (B35.weaken l (Scale.R.le_iff.mp q))
private lemma qa5 {G:Scale}(h:EjS 17≤ G) {x:G.R} {u:Hy ℝ}
   (m:G.Mod u) (a:x≤ G.res u) (b:G.res u≤(1+G.res (Ej 15)⁻¹)*x)
   (p:(EjS 1).Mod x.val):qE5 (Ej 13) u x.val:=by
 have l:EjS 13≤ G:=(sc5 (by decide:13<17)).trans h
 have k:G.Mod (Ej 15)⁻¹:=(gap5 (by decide:13<15)).mod.mono l
 have g:=Scale.R.le_iff.mp b
 rw[add_mul,one_mul,Scale.R.val_add,Scale.R.val_mul] at g
 have t:(EjS 13).Tiny ((G.res (Ej 15)⁻¹).val*x.val):=by
  refine Scale.Tiny.mul_mod ?_ (p.mono (sc5 (by decide)))
  have v:=(gap5 (by decide:13<15)).sub (Scale.Tiny.mono (Scale.res_approx k) l)
  rwa [sub_sub_cancel] at v
 have r:qE5 (EjS 13).v u x.val:=AlmostLE.antisymm
  (B35.seq (B35.weaken l (AlmostEq.le (Scale.res_approx m)))
   (B35.seq (B35.weaken l g) (B35.bound t (by simp))))
  (B35.weaken l (B35.seq (Scale.R.le_iff.mp a) (AlmostEq.le (AlmostEq.symm (Scale.res_approx m)))))
 exact λ e=>r (Grow.change e (EjS_cmp _).2)
private lemma qa6 {x y w:Hy ℝ}(m:(EjS 1).Mod y)(a:qE5 (Ej 13) x y)
  (b:qE5 (EjS 17).v (Ej 12*y) w):qE5 (Ej 12) (Ej 12*x) w∧|Ej 12*x|≤ Ej 13:=by
 have l:=(sc5 (by decide:12<13))
 have t:(EjS 12).Tiny (x-y):=Scale.Tiny.mono (show (EjS 13).Tiny (x-y) from
  λ e=>a (Grow.change e (EjS_cmp _).1)) l
 have r:=(EjS_cmp 12).2
 have c:=(show (EjS 12).Mod x from B35.approx t (m.mono (sc5 (by decide))))
 refine ⟨?_,(K36.cap (Grow.change (Scale.Mod.mul r c).abs (EjS_cmp _).1) (Ej_gap (by decide:12<13)) (ep5 _)).le⟩
 have q:qE5 (EjS 12).v (Ej 12*x) w:=AlmostEq.trans (AlmostEq.mul_left t r)
   (Scale.Tiny.mono b (sc5 (by decide:12<17)))
 exact λ e=>q (Grow.change e (EjS_cmp _).2)
private lemma gap6:2*Ej 13<(EjN 14:Hy ℝ)*(Ej 13)⁻¹:=by
 rw[EjN_cast,←div_eq_mul_inv,lt_div_iff₀ (ep5 _)]
 have a:(EjS 13).Mod (Ej 13):=(EjS_cmp _).2
 exact K36.cap (Grow.change (((B35.twoMod _).mul a).mul a) (EjS_cmp _).1)
  (Ej_gap (by decide:13<14)) (ep5 _)
lemma upper_size (h:z.M.Client c)(hf:z.M.Filled c f):
   (EjS 1).Mod (z.H.costCart c (z.fc5 f) ⊥).val:=
 ca5 (View.range .high).1 (z.H.Q.ht_isWeight.nonneg _) (z.upper_sale h hf) (z.cash_abs h)
lemma guess_close (h:z.M.Client c)(hf:z.M.Filled c f):
   qE5 (Ej 13) (z.guess c f) (z.H.costCart c (z.fc5 f) ⊥).val:=by
 obtain⟨m,l,r⟩:=z.guess_quality h hf
 have d:z.high.δ=z.H.G.res ((Ej 15)⁻¹):=z.toPlayhouse.δ .high
 rw[d] at r
 exact qa5 (View.range .high).1 m l r (z.upper_size h hf)
def bid (c:Quote) (f:z.M.Cart):=Ej 12*z.guess c f
private lemma bb5 (h:z.M.Client c)(hf:z.M.Filled c f):
   qE5 (Ej 12) (z.bid c f) (z.M.costCart c f ⊥).val∧|z.bid c f|≤ Ej 13:=
 qa6 (z.upper_size h hf) (z.guess_close h hf) (z.transfer_cash h hf)
lemma bid_close (h:z.M.Client c)(hf:z.M.Filled c f):
   qE5 (Ej 12) (z.bid c f) (z.M.costCart c f ⊥).val:=(z.bb5 h hf).1
lemma bid_bound (h:z.M.Client c) (hf:z.M.Filled c f):|z.bid c f|≤ Ej 13:=(z.bb5 h hf).2
private lemma market {B:Type}(zero:B)(ok:B->Prop)(hz:ok zero)
   (n:ℕ) (s:(Fin n->B)->ℝ) {L δ:ℝ}
   (bd:∀f,(∀i,ok (f i))→|s f|≤ L) (gap:2*L < n*δ):
   ∃f,(∀i,ok (f i)) ∧
     ∃i,f i=zero∧∀b,ok b->s (Function.update f i b)≤ s f+δ:=by
 by_contra! h
 have make (k:ℕ) (hk:k≤ n):
     ∃f,(∀i,ok (f i))∧(∀i:Fin n,k≤ i.val->f i=zero) ∧
     -L+k*δ≤ s f:=by
   induction k with
   | zero=>exact ⟨_,λ _=>hz,λ _ _=>rfl,
       by simpa using (abs_le.mp (bd (λ _=>zero) (λ _=>hz))).1⟩
   | succ k ih=>
     obtain⟨f,hf,free,lo⟩:=ih (by omega)
     let i:Fin n:=⟨k,hk⟩
     obtain⟨b,hb,better⟩:=h f hf i (free i le_rfl)
     refine ⟨Function.update f i b,?_,?_,by push_cast;linarith⟩
     · intro j;by_cases e:j=i <;> simp[e,hb,hf]
     · intro j hj
       rw[Function.update_of_ne (by rintro rfl;exact Nat.not_succ_le_self _ hj),free j (by omega)]
 obtain⟨f,hf,_,lo⟩:=make n le_rfl
 linarith [(abs_le.mp (bd f hf)).2]
def Best (c:Quote) (f:z.M.Cart):Prop:=
 z.M.Filled c f∧∃i:Quota,f i=0∧∀a,z.M.Buys c a →
   z.bid c (z.M.replace f i a)≤ z.bid c f+(Ej 13)⁻¹
private lemma rep5 (p:Params)(f:p.Cart)(i:Quota)(a:p.branch):
   p.replace f i a=MW.replace f i a:=by
 classical
 unfold Params.replace
 rw[←opack_arr (MW.replace f i a)]
 congr 1
 funext j
 by_cases e:j=i
 · subst j;rw[Function.update_self,MW.replace_here]
 · rw[Function.update_of_ne e,MW.replace_other f a e]
theorem replace_filled (hf:z.M.Filled c f)(i:Quota) {a}(ha:z.M.Buys c a):
   z.M.Filled c (z.M.replace f i a):=by
 rw[rep5]
 intro j
 by_cases e:j=i
 · subst j;rwa [MW.replace_here]
 · rw[MW.replace_other f a e];exact hf j
theorem best_sat (h:z.M.Client c) (b:z.Best c f):z.M.Saturated c f:=by
 obtain⟨hf,i,zero,hb⟩:=b
 refine ⟨hf,i,zero,λ a ha=>?_⟩
 refine AlmostLE.trans (AlmostEq.le (AlmostEq.symm (z.bid_close h (z.replace_filled hf i ha))))
   (AlmostLE.trans ?_ (AlmostEq.le (z.bid_close h hf)))
 have q:qL5 (EjS 12).v (z.bid c (z.M.replace f i a)) (z.bid c f):=
   B35.bound (gap5 (by decide:12<13)) (by linarith only [hb a ha])
 exact λ e=>q (Grow.change e (EjS_cmp _).2)
open NF NSA.Lift
open FlightRep
private lemma arr5 (p:Params):
   (∃V:NSA.Arr p.branch p.branch,∀a,V a=p.booked a) ∧
   (∃h:NSA.Arr p.branch (fixed ℝ),∀a,h a=p.htB a) ∧
   (∃o:NSA.Arr p.branch (fixed Prop),∀a,(o a=std True)↔p.OkB a):=by
  obtain⟨j,k,l,d,_,g,u,v,_,w⟩:=getB p (p.vert (p.natMat p.bookingNum)) 0
  have a:=rep_arr (rep_Gal g) (rep_mat g u u)
  refine ⟨⟨opack p.booked,ip5 a a (λ i y=>letI:=w i;letI:=Fintype.ofFinite (l i);d i*y) ?_⟩,?_,?_⟩
  · intro x t y h
    exact mulB (g.ri t) (u.ri t) (v.ri t) h p.finite.out (λ i=>w (t i))
  · obtain⟨s,n,N⟩:=(rep_std j ℕ).exists_rep p.n
    refine ⟨opack p.htB,ip5 (a.ri s) (rep_std _ ℝ) (λ i y=>(⨆σ,rowHt (y σ))/(n i:ℝ)) ?_⟩
    intro x t y h
    exact pd (rep_heightAll ((g.ri s).ri t) ((u.ri s).ri t) h) (phnat (N.ri t))
  · let f:=λ x=>truthData (p.OkB x)
    have e:∀x,opack f x=f x:=by
      refine ip5 a (rep_std _ Prop) (λ i y=>∀σ,Integral (y σ)) ?_
      intro x t y h
      have G:=g.ri t
      have U:=u.ri t
      exact rep_truthData _ _ (tr_all _ _ (λ σ=>p.OK (x σ)) (λ i σ=>Integral (y i σ)) (rep_Gal G)
        (λ _ r _ b=>rep_OK (G.ri r) (U.ri r) (U.ri r)
          (rep_ieval ((rep_Gal G).ri r) ((rep_mat G U U).ri r) (h.ri r) b)))
    refine ⟨opack f,λ x=>?_⟩
    rw [e];unfold f;simp [truthData,std_inj]
private lemma dy5 (p:Params):∃h:IPred Quotes,∀c:Quote,c∈h↔p.Dyad c.s:=by
  refine (ask (ad start p.n) _).use ?_
  rintro ⟨_,n⟩
  exact ⟨λ c=>∃k:ℕ,c.s.m n=2^k,λ _=>Iff.rfl⟩
private lemma par5 {A B:NSA.Obj.{0}} {j:Stage} {a b:Sample→Type}
   (ha:Rep j A a) (hb:Rep j B b) (f:A→B→Prop) (g:∀i,a i→b i→Prop)
   (h:∀(x:A)(r:Reidx j)(u:∀i,a (r i)),Rep r.stage x u→
     ∀(y:B)(t:Reidx r.stage)(v:∀i,b (r (t i))),Rep t.stage y v→
       Tr t.stage (f x y) (λ i=>g (r (t i)) (u (t i)) (v i))):
   ∃o:NSA.Arr A (IPred B),∀x y,y∈o x↔f x y:=by
 let u:=λ x y=>truthData (f x y)
 let l:=λ x=>opack (u x)
 have e:∀x (r:Reidx j) (z:∀i,a (r i)),Rep r.stage x z→
     Rep r.stage (l x) (λ i=>g (r i) (z i)):=λ x r z t=>
   opack_rep _ _ _ _ _ _ (hb.ri r) (rep_std _ Prop)
     (λ y k v q=>rep_truthData _ _ (h x r z t y k v q))
 refine ⟨opack l,λ x y=>?_⟩
 have d:opack l x=l x:=ip5 ha (rep_arr hb (rep_std _ Prop)) g e x
 obtain⟨r,z,bx⟩:=ha.exists_rep x
 have k:l x y=u x y:=ip5 (hb.ri r) (rep_std _ Prop) (λ i=>g (r i) (z i))
    (λ y k v q=>rep_truthData _ _ (h x r z bx y k v q)) y
 change Truth (opack l x y)↔_
 rw [d,k];exact truth_std _
set_option maxHeartbeats 420000 in
private lemma pred5 {A:NSA.Obj.{0}} (v:A) (V:NSA.Arr A A) (h:NSA.Arr A (fixed ℝ))
    (o:NSA.Arr A (fixed Prop)) (p:IPred Quotes) (l k:fixed ℝ):
  ∃u:NSA.Arr Quotes (IPred A),∀(c:Quote) (a:A),a∈u c↔
    a=v∨∃b,a=V b∧c∈p∧o b=std True∧c.x+h b+l+k≤c.y:=by
  obtain⟨j₀,U,hA⟩:=exists_rep_hy A
  obtain⟨i₀,d₁,q₁⟩:=(rep_arr (rep_std j₀ QuoteData) (rep_std j₀ Prop)).exists_rep p
  have a₁:=hA.ri i₀
  obtain⟨i,b₀,b₁⟩:=a₁.exists_rep v
  obtain⟨h₀,e₀,e₁⟩:=((rep_arr a₁ a₁).ri i).exists_rep V
  let u₁:=i.comp h₀
  obtain⟨f₂,f₀,f₁⟩:=((rep_arr a₁ (rep_std _ ℝ)).ri u₁).exists_rep h
  obtain⟨y,m₀,m₁⟩:=((rep_arr a₁ (rep_std _ Prop)).ri (u₁.comp f₂)).exists_rep o
  obtain⟨i₁,r₀,r₁⟩:=(rep_std y.stage ℝ).exists_rep l
  obtain⟨i₂,t₀,t⟩:=(rep_std i₁.stage ℝ).exists_rep k
  let n:=i₁.comp i₂
  let w₁:=y.comp n
  let w₂:=f₂.comp w₁
  let w₃:=h₀.comp w₂
  let w₄:=i.comp w₃
  have a:=a₁.ri w₄
  have b:=b₁.ri w₃
  have e:=e₁.ri w₂
  have f:=f₁.ri w₁
  have m:=m₁.ri n
  have q:=q₁.ri w₄
  have r:=r₁.ri i₂
  refine par5 (rep_std i₂.stage QuoteData) a
    (λ c x=>x=v∨∃y,x=V y∧c∈p∧o y=std True∧Quote.x c+h y+l+k≤Quote.y c)
    (λ i (c:QuoteData) x=>x=b₀ (w₃ i)∨
      ∃y,x=e₀ (w₂ i) y∧d₁ (w₄ i) c∧m₀ (n i) y=True∧
      c.x+f₀ (w₁ i) y+r₀ (i₂ i)+t₀ i≤c.y) ?_
  intro c u C G x z X H
  let w:=u.comp z
  refine tr_or _ _ _ _ (H.eq_iff (b.ri w)) (tr_ex _ _ _ _ (a.ri w) ?_)
  intro y i Y J
  let D:=w.comp i
  have A':=a.ri D
  have P:=rep_std i.stage Prop
  have R:=rep_std i.stage ℝ
  have N:=(G.ri z).ri i
  exact tr_and _ _ _ _ ((H.ri i).eq_iff (rep_ieval A' A' (e.ri D) J)) (tr_and _ _ _ _
    (rep_truth (rep_ieval (rep_std _ QuoteData) P (q.ri D) N)) (tr_and _ _ _ _
      ((rep_ieval A' P (m.ri D) J).eq_iff (rep_std _ True))
      (ple (pa (pa (pa (rep_map QuoteData.x N) (rep_ieval A' R (f.ri D) J))
             (r.ri D)) (t.ri D)) (rep_map QuoteData.y N))))
private lemma ok5 (p:Params):∃u:NSA.Arr Quotes (IPred p.branch),∀(c:Quote) a,a∈u c↔p.Buys c a:=by
  obtain⟨⟨V,i⟩,⟨h,j⟩,⟨o,k⟩⟩:=arr5 p
  obtain⟨d,l⟩:=dy5 p
  obtain⟨u,r⟩:=pred5 0 V h o d (p.logSize p.bookingNum) (Ej 0)⁻¹
  exact ⟨u,λ c a=>by rw [r];simp only [i,j,k,l,Params.Buys]⟩
section
variable {A:NSA.Obj.{0}} {n:fixed ℕ} (o:IPred A) (s:NSA.Arr (NSA.Arr (HFin n) A) (fixed ℝ))
   (v:A) (L:fixed ℝ)
private def bq5 (f:NSA.Arr (HFin n) A):Prop:=
 (∀i,f i∈o) ∧ ∃i,f i=v∧∀a,a∈o→s (MW.replace f i a)≤ s f+L⁻¹
open NSA.Lift
set_option maxHeartbeats 200000 in
private lemma scb5 {W B:NSA.Obj.{0}} (T:NSA.Arr Quotes (NSA.Arr B W)) (C:NSA.Arr W (fixed ℝ)) (x:Hy ℝ):
   ∃u:NSA.Arr Quotes (NSA.Arr B (fixed ℝ)),∀c f,u c f=x*C (T c f):=by
  refine (ask (ad (ad (ad (ad (ad start W) B) T) C) x) _).use ?_
  rintro ⟨⟨⟨⟨⟨_,W⟩,B⟩,T⟩,C⟩,x⟩
  exact ⟨λ c f=>x*C (T c f),λ _ _=>rfl⟩
private lemma full5 {j:Stage} {U:Sample→Type} {N:Sample→ℕ} {O:∀i,U i→Prop}
  {f:NSA.Arr (HFin n) A} {F:∀i,Fin (N i)→U i}
  (a:Rep j A U) (b:Rep j n N) (e:Rep j o O) (g:Rep j f F):
  Tr j (∀i,f i∈o) (λ i=>∀m,O i (F i m)):=
 tr_all _ _ _ _ (rep_hfin b) (λ _ t _ q=>rep_truth (rep_ieval (a.ri t) (rep_std _ Prop)
   (e.ri t) (rep_ieval ((rep_hfin b).ri t) (a.ri t) (g.ri t) q)))
private def opt5 {A:Type} {n:ℕ} (o:A→Prop) (s:(Fin n→A)→ℝ) (v:A) (L:ℝ) (f:Fin n→A):Prop:=
 (∀i,o (f i))∧∃i,f i=v∧∀x,o x→s (Function.update f i x)≤ s f+L⁻¹
open Classical in
set_option maxHeartbeats 500000 in
private lemma rp5 {I J:NSA.Obj.{0}} {k:Stage} {A B:Sample→Type}{a:NSA.Arr I J}{i:I}{j:J}
  {f: ∀n,A n→B n}{b: ∀n,A n}{c: ∀n,B n}
  (hi:Rep k I A)(hj:Rep k J B)(hf:Rep k a f)(hb:Rep k i b)(hc:Rep k j c):
  Rep k (MW.replace a i j) (λ n=>Function.update (f n) (b n) (c n)):=by
 unfold MW.replace
 exact rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
  (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
  (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty hi) hj) hf) hb) hc)
private lemma tb5 {j:Stage} {U:Sample→Type} {N:Sample→ℕ} {O:∀i,U i→Prop}
  {S:∀i,(Fin (N i)→U i)→ℝ} {V:∀i,U i} {l:Sample→ℝ}
  {f:NSA.Arr (HFin n) A} {F:∀i,Fin (N i)→U i}
  (a:Rep j A U) (b:Rep j n N) (e:Rep j o O) (r:Rep j s S)
  (w:Rep j v V) (p:Rep j L l) (g:Rep j f F):
  Tr j (bq5 o s v L f) (λ i=>opt5 (O i) (S i) (V i) (l i) (F i)):=by
  have I:=rep_hfin b
  have B:=rep_arr I a
  refine tr_and _ _ _ _ (full5 _ a b e g) (tr_ex _ _ _ _ I ?_)
  intro m t W G
  refine tr_and _ _ _ _ ((rep_ieval (I.ri t) (a.ri t) (g.ri t) G).eq_iff (w.ri t))
    (tr_all _ _ _ _ (a.ri t) ?_)
  intro q h Q H
  let d:=t.comp h
  have K:=a.ri d
  have Y:=I.ri d
  have R:=rep_std h.stage ℝ
  have C:=B.ri d
  have T:=r.ri d
  refine tr_arrow _ _ _ _ (rep_truth (rep_ieval K (rep_std _ Prop) (e.ri d) H))
    (ple (rep_ieval C R T ?_) (pa (rep_ieval C R T (g.ri d)) (rep_map Inv.inv (p.ri d))))
  have M:=rp5 Y K (g.ri d) (G.ri h) H
  refine M.trans (congrArg (GermKit.pay d.stage) ?_)
  funext j
  congr 1
  exact Subsingleton.elim _ _
end
open NSA.Lift
private lemma pick5 {A:NSA.Obj.{0}} {n:fixed ℕ} (v:A) (L:fixed ℝ)
    (o:NSA.Arr Quotes (IPred A)) (s:NSA.Arr Quotes (NSA.Arr (NSA.Arr (HFin n) A) (fixed ℝ)))
    (g:2*L<(n:fixed ℝ)*L⁻¹):
    ∃f:NSA.Arr Quotes (NSA.Arr (HFin n) A),∀c,v∈o c→
      (∀x:NSA.Arr (HFin n) A,(∀i,x i∈o c)→|s c x|≤ L)→bq5 (o c) (s c) v L (f c):=by
  obtain⟨j,X,N,a,b⟩:=pair_rep_hy A n
  have R:=rep_std j QuoteData
  have P:=rep_std j Prop
  have T:=rep_std j ℝ
  have B:=rep_arr (rep_hfin b) a
  obtain⟨u,V,w⟩:=a.exists_rep v
  obtain⟨y,l,p⟩:=(T.ri u).exists_rep L
  let h:=u.comp y
  obtain⟨t,O,e⟩:=((rep_arr R (rep_arr a P)).ri h).exists_rep o
  obtain⟨r,S,m⟩:=((rep_arr R (rep_arr B T)).ri (h.comp t)).exists_rep s
  let d:=t.comp r
  let z:=h.comp d
  have i:=a.ri z
  have k:=b.ri z
  have q:=R.ri z
  have W:=w.ri (y.comp d)
  have D:=p.ri d
  have E:=e.ri r
  have C:=B.ri z
  have gap:=(plt (pm (rep_std r.stage (2:ℝ)) D) (pm (phnat k) (rep_map Inv.inv D))).mp g
  refine (tr_ex _ _ _ (λ j f=>∀c,O (r j) c (V (y (d j)))→
    (∀x,(∀m,O (r j) c (x m))→|S j c x|≤l (d j))→
    opt5 (O (r j) c) (S j c) (V (y (d j))) (l (d j)) (f c)) (rep_arr q C) ?_).mpr ?_
  · intro f x F H
    refine tr_all _ _ _ _ (q.ri x) ?_
    intro c y Y G
    let t:=x.comp y
    have U:=i.ri t
    have I:=C.ri t
    have Q:=q.ri t
    have R:=rep_std y.stage ℝ
    have K:=k.ri t
    have L:=D.ri t
    have A:=W.ri t
    have o':=rep_ieval Q (rep_arr U (rep_std _ Prop)) (E.ri t) G
    have s':=rep_ieval Q (rep_arr I R) (m.ri t) G
    refine tr_arrow _ _ _ _ (rep_truth (rep_ieval U (rep_std _ Prop) o' A))
      (tr_arrow _ _ _ _ (tr_all _ _ _ _ I ?_) (tb5 _ _ _ _ U K o' s' A L (rep_ieval Q I (H.ri y) G)))
    intro f u X F
    rw [internal_abs]
    exact tr_arrow _ _ _ _ (full5 _ (U.ri u) (K.ri u) (o'.ri u) F)
      (ple (rep_map abs (rep_ieval (I.ri u) (R.ri u) (s'.ri u) F)) (L.ri u))
  · filter_upwards [gap] with j g
    refine Classical.axiomOfChoice (r:=λ c f=>O (r j) c (V (y (d j)))→
     (∀x,(∀m,O (r j) c (x m))→|S j c x|≤l (d j))→
     opt5 (O (r j) c) (S j c) (V (y (d j))) (l (d j)) f) ?_
    intro c
    classical
    by_cases a:O (r j) c (V (y (d j))) ∧ ∀x,(∀m,O (r j) c (x m))→|S j c x|≤l (d j)
    · obtain⟨f,k⟩:=market _ _ a.1 _ _ a.2 g
      exact ⟨f,λ _ _=>k⟩
    exact ⟨λ _=>V (y (d j)),λ h b=>False.elim (a ⟨h,b⟩)⟩
private lemma bv5 (p:Soundstage)(v w:View){W:NSA.Obj.{0}}
 (t:NSA.Arr Quotes (NSA.Arr (p.raw w).Cart W))(C:NSA.Arr W (fixed ℝ)):
 ∃s:NSA.Arr Quotes (NSA.Arr (p.raw v).Cart (fixed ℝ)),∀c f,s c f=Ej 12*C (t c (cf5 p v w f)):=
 scb5 t C (Ej 12)
private lemma bi5:∃s:NSA.Arr Quotes (NSA.Arr z.M.Cart (fixed ℝ)),∀c f,s c f=z.bid c f:=
 bv5 z.sound .mid .high z.t.cart z.chart
private lemma shop5:∃u:NSA.Arr Quotes z.M.Cart,∀c,z.M.Client c→z.Best c (u c):=by
  obtain⟨o,i⟩:=ok5 z.M.toParams
  obtain⟨s,g⟩:=z.bi5
  obtain⟨f,h⟩:=pick5 0 (Ej 13) o s gap6
  refine ⟨f,λ c hc=>?_⟩
  have b:=h c ((i _ _).mpr (.inl rfl)) (by
    intro a ha
    rw [g]
    exact z.bid_bound hc (λ j=>(i _ _).mp (ha j)))
  simpa only [bq5,Best,Params.Filled,rep5,i,g] using b
theorem exists_best (h:z.M.Client c):∃f,z.Best c f:=
  ⟨_,z.shop5.choose_spec c h⟩
def sheet := z.mesh.exists_net.choose
theorem net : z.M.Net z.sheet := z.mesh.exists_net.choose_spec
abbrev Tests := z.sheet.J
abbrev quote (j : z.Tests) : Quote := z.sheet.ask j
theorem client (j : z.Tests) : z.M.Client (z.quote j) := z.net.1 j
lemma shopping : ∃u : (NSA.Arr (z.Tests) (z.M.Cart)),∀j,z.Best (z.quote j) (u j) := by
  refine ⟨icomp z.shop5.choose z.sheet.ask,λ j=>?_⟩
  rw [icomp_apply]
  exact z.shop5.choose_spec _ (z.client j)
def order := z.shopping.choose
lemma saturated (j : z.Tests) : z.M.Saturated (z.quote j) (z.order j) :=
  z.best_sat (z.client j) (z.shopping.choose_spec j)
set_option synthInstance.maxSize 2048 in
lemma filled (j : z.Tests) : z.M.Filled (z.quote j) (z.order j) := (z.saturated j).1
end Roost
end OAI.NumberTheory.EllipticRank.Desk
end
end
end
