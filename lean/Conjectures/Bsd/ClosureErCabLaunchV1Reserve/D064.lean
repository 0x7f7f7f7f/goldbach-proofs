import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D061
import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D063
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Bisque
open Square Igneous NSA Growth ScaleSeq HX HX.Obj Archive Tally
variable {z:Archive}
open Igneous.Radio Ramp
open scoped Rack
variable [z.Ukulele] [z.Paver] [z.PaverOK]
variable {E:EC.Env}
variable {I:NSA.Obj.{0}}
namespace Pad
variable (p:Pad z I)
theorem d_show (x y):
 (p.showreel x).d (p.showreel y)^2=
  ravg fun i=>(p.value (x i)).d (p.value (y i))^2:=Pile.d _ _
theorem tail_show (x y a):
 (p.showreel x).tail (p.showreel y) a^2=
  ravg fun i=>(p.value (x i)).tail (p.value (y i)) a^2:=Pile.tail _ _ _
theorem pair_show (x y):
 (p.showreel x).pair (p.showreel y)=
  ravg fun i=>(p.value (x i)).pair (p.value (y i)):=Pile.pair _ _
theorem tail_dab (x y a):
 (p.dab x).tail (p.dab y) a^2=
  ravg fun i=>(p.value (x i)).tail (p.value (y i)) a^2:=Spot.tail _ _ _
theorem pair_dab (x y):
 (p.dab x).pair (p.dab y)=
  ravg fun i=>(p.value (x i)).pair (p.value (y i)):=Spot.pair _ _
end Pad
open NSA.Transfer NSA.Transfer.Prog NSA.ShelfModel Filter
private theorem sndInt {A B:NSA.Obj.{0}}:IsInternal (@isnd A B):=by
 obtain ⟨j,U,a⟩:=exists_rep_hy A
 obtain ⟨r,V,b⟩:=(rep_std j Type).exists_rep B
 have c:=rep_prod (a.reidx r) b
 obtain ⟨f,h⟩:=(rep_arr c b).exists_represented (fun _=>Prod.snd)
 refine ⟨f,funext fun i=>?_⟩
 obtain ⟨w,Y,e⟩:=c.exists_rep i
 exact ((rep_isnd ((a.reidx r).reidx w) (b.reidx w) e).eq_iff
  (rep_ieval (c.reidx w) (b.reidx w) (h.reidx w) e)).mpr (Eventually.of_forall fun _=>rfl)
set_option synthInstance.maxSize 2048 in
def printFilm (x:(NSA.Arr (Actor E) (I))):Film E I:=
 icomp x (ipack isnd)
@[simp] theorem print_eval (x:(NSA.Arr (Actor E) (I))) (i):
 printFilm x i=x (isnd i):=by rw [printFilm,icomp_apply,ipack_apply_of_internal sndInt]
theorem uniform_print (x:(NSA.Arr (Actor E) (I))):Uniform (printFilm x):=by
 intro i j e; rw [print_eval,print_eval,e]
namespace Plate
variable (p:Plate z)
theorem show_box (v):(p.pad.showreel v).box visor:=
 Pile.plant_box _ 999 (by decide) fun i=>p.box (v i)
theorem show_gobo {J:NSA.Obj.{0}} (v:Film z.E (Ramp.Ink z.E)) (tag:(NSA.Arr (Span z.E) (J)))
  (h: ∀ i j,tag i=tag j→v i=v j):
  z.Gobo tag (p.pad.showreel v):=
 (p.pad.pile v).gobo tag
  (fun i j e=>by rw [Pad.grain,Pad.grain,h i j e]) fun i=>p.box (v i)
theorem d_print (x y):
  (p.pad.showreel (printFilm x)).d (p.pad.showreel (printFilm y))^2=
   ravg fun a=>(p.pad.value (x a)).d (p.pad.value (y a))^2:=by
 have l:Legal (fun i=> (p.pad.value (printFilm x i)).d (p.pad.value (printFilm y i))^2):=
  legal_fun fun _ _ a=> (Scale.legal_pow 2).map
   (((Arena.Pt.legal_d.app (legal_auto z.Z)).map
    (p.pad.legal_value.map ((legal_ieval_const (printFilm x)).map a))).app
     (p.pad.legal_value.map ((legal_ieval_const (printFilm y)).map a)))
 rw [Pad.d_show,ravg_prod l]
 simp
end Plate
end OAI.NumberTheory.RankCircuits.Bisque
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Bisque
open Square Igneous NSA Growth ScaleSeq HX HX.Obj Archive Tally
variable {z:Archive}
open Igneous.Radio Ramp
open scoped Rack
namespace Needle
variable [z.Ukulele] [z.Paver] [z.PaverOK]
variable (n:Needle z)
set_option synthInstance.maxSize 2048 in
def tune (v:Temp z.E):Spot z:=
 ⟨fun i=>⟨n.flake v i,fun t=>PaverOK.pinned (n.clean v i t)⟩,
   legal_fun fun _ b i=> plot_subtype_mk
    (p:=fun _ (x:Dust z)=> ∀ t,z.Pinned (x.val.cut t))
    (h:=fun j t=> PaverOK.pinned (n.clean v (b j) t))
    ((n.legal_flake.app (legal_auto v)).map i)⟩
set_option synthInstance.maxSize 2048 in
theorem legal_tune:Legal n.tune:=by
 exact legal_fun fun _ u a=> plot_subtype_mk (plot_fun fun _ r b i=>
  plot_subtype_mk
   (p:=fun _ (x:Dust z)=> ∀ t,z.Pinned (x.val.cut t))
   (h:=fun j t=> PaverOK.pinned (n.clean (u (r j)) (b j) t))
   ((n.legal_flake.map (a.reindex r)).app i))
set_option synthInstance.maxSize 2048 in
def air (v):=(n.tune v).play
theorem legal_air:Legal n.air:=by
 exact legal_fun fun _ _ a=> Spot.legal_play.map (n.legal_tune.map a)
theorem mute:n.air (silence z.E)=0:=
 Pile.blank _ fun i=> n.flake_silence (listen i)
variable {v w:Temp z.E}
open OAI.NumberTheory.RankCircuits.Normal Arena.Pt
set_option maxHeartbeats 750000 in
theorem tail_air (mv:Audible v) (mw:Audible w) (a):
  (n.air v).tail (n.air w) a=rtail (topS.res (volume v w)) a:=by
 apply (sq_eq_sq₀ (Arena.Pt.tail_nonneg ..) (rtail_nonneg ..)).mp
 have m:=vol_mod mv mw
 have e:=res_tail m a.mod
 rw [Scale.res_val] at e
 have k:topS.Mod (Normal.htail (volume v w) a.val):=
  (m.abs.add a.mod.abs).of_between (Normal.htail_bounds _ _).1 (Normal.htail_bounds _ _).2
 rw [← e,← Scale.res_pow k]
 have h:(OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (topS.v) (((n.stem v).profile (n.stem w) (z.main.G.res a.val)).val) (((n.air v).tail (n.air w) a^2).val)):=(n.tune v).profile (n.tune w) a
 have t:=n.profile_stem mv mw a.val a.mod
 exact (Scale.res_val _).symm.trans
  ((Scale.res_eq_iff ((n.air v).tail (n.air w) a^2).mod (k.pow 2)).mpr
   (AlmostEq.trans (AlmostEq.symm h) t))
theorem d_air (mv:Audible v) (mw:Audible w):
  (n.air v).d (n.air w)=topS.res (volume v w):=by
 have nn:0≤ topS.res (volume v w):=by
  rw [← topS.res_zero]
  exact (Scale.res_le_iff topS.mod_zero (vol_mod mv mw)).mpr (AlmostLE.of_le (vol_nn v w))
 apply (sq_eq_sq₀ (Arena.Pt.d_nonneg ..) nn).mp
 have h:=Arena.Pt.tail_sum (n.air v) (n.air w) 0
 rw [shift_zero,neg_zero] at h
 rw [← h,n.tail_air mv mw,n.tail_air mw mv,vol_comm w v]
 simpa using rtail_sum (topS.res (volume v w)) 0
private theorem turn (p:HPerm (Ear z.E)) (e:tooth w=tooth v)
  (h:XTR.precision.Tiny (Signal.rate (fun i=>n.book.flag w (p i)) (n.book.flag v)).val):
  action z p (n.air v)=n.air w:=by
 have q:=(n.tune w).act_shift p
 rw [Spot.agree ((n.tune w).shift p) (n.tune v) (n.transpose p e h)] at q
 exact q
theorem spin (p) (mv:Audible v):
  action z (XTR.relay (XTR.sew p)) (n.air v)=n.air (XTR.spin p v):=
 n.turn _ (by unfold tooth Soft; simp only [spin_loud]) (n.book.cov (coord mv) p)
theorem keep_red (s) (g:HPerm (Blob z.E)) (b:Broad g) (k:XTR.Preserves g s):
  action z (XTR.relay g) (n.air (red s))=n.air (red s):=
 n.turn _ rfl (n.book.keep_pos s g (ticket_wants _ g b) k)
theorem keep_blue (s) (g:HPerm (Blob z.E)) (b:Broad g) (k:XTR.Preserves g (XTR.oppSet s)):
  action z (XTR.relay g) (n.air (blue s))=n.air (blue s):=
 n.turn _ rfl (n.book.keep_neg s g (ticket_wants _ g b) k)
theorem click {p} (t:topS.Tiny (touched p)) (v):
 action z p (n.air v)=n.air v:=(n.tune v).click t
end Needle
end OAI.NumberTheory.RankCircuits.Bisque
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Geo
open Filter Topology Real OAI.NumberTheory.Transcendence.Tensor
open Knot
open scoped Classical
variable {J:Type} {t:ℝ} {length h:J→ ℝ}
def Drift (t:ℝ) (length h:J→ ℝ) (bias:Grid J→ ℝ):Prop:=
 ∀ z j i,bias z= bias (Function.update z j i)+
  (coord t (z j)- coord t i)* (length j* h j)
lemma Drift.zero (t:ℝ) (length:J→ ℝ):Drift t length 0 0:=by
 simp [Drift]
private lemma Drift.shave_eq {bias:Grid J→ ℝ} (hb:Drift t length h bias)
  {m:ℝ} (hm:0≤ m) (f:Grid J→ ℝ) (j:J) (c:ℝ) (i:Knot):
  shave t (fun z=> m* (bias z+ f z)) j (length j* (m*h j)+ m*c) i=
    fun z=> m* (bias z+ shave t f j c i z):=by
 funext z
 unfold shave
 rw [← min_add_add_left,mul_min_of_nonneg _ _ hm]
 congr 1
 rw [hb z j i]
 ring
private def Proof (t:ℝ) (length:J→ ℝ) (b:ℝ) (f:Grid J→ ℝ):Prop:=
 ∃ N:ℝ,0≤ N∧ ∀ m:ℝ,1≤ m→ ∀ C:ℝ,0≤ C→
  ∃ D:ℝ,0≤ D∧
   ∀ {S K:Type} [Fintype S] [Field K] {v:AbsoluteValue K ℝ} {na:Bool} {k:ℝ}
    (p:QPrice S v na k) (site:J→ Knot→ S)
    (η:ℝ) (h:J→ ℝ) (bias:Grid J→ ℝ),0≤ η→
    (∀ j,Near p.dist (site j) t (length j) (h j) η)→
    Drift t length h bias→
    Controls p site (fun j=> m* (C+ |h j|))
     (fun z=> m* (bias z+ f z))
     (m* (bias (fun _=> M)+ b)+ N* toll p+ D* η)
private lemma near_mul {S:Type} {d:S→ S→ ℝ} {site:Knot→ S}
  {ℓ x η m:ℝ} (hn:Near d site t ℓ x η) (hm:1≤ m):
  Near d site t ℓ (m*x) (m*η):=by
 intro i j
 have m0:=zero_le_one.trans hm
 rw [abs_mul m,abs_of_nonneg m0]
 refine le_trans ?_ (mul_le_mul_of_nonneg_left (hn i j) m0)
 rw [mul_left_comm m,mul_add m,mul_one]
 gcongr
variable {b:ℝ} {f:Grid J→ ℝ}
private lemma proof_start (hf:f (fun _=> M)< b):Proof t length b f:=by
 refine ⟨0,le_rfl,fun m hm _ _=> ⟨0,le_rfl, ?_⟩⟩
 intro S K _ _ v na k p site η h bias _ _ _ A _ _ N _ T r hT
 refine (hT _).trans (WithBot.coe_le_coe.mpr ?_)
 simp only [zero_mul,add_zero]
 have:=zero_le_one.trans hm
 gcongr
private lemma proof_step (ht:t∈ Set.Icc 0 1) (hl: ∀ j,0≤ length j)
   {j:J} {c:ℝ}
   (hL:Proof t length b (shave t f j c L))
   (hR:Proof t length b (shave t f j c R)):
   Proof t length b f:=by
 obtain ⟨NL,nL,hL⟩:=hL
 obtain ⟨NR,nR,hR⟩:=hR
 refine ⟨max NL NR+ 1,by positivity, ?_⟩
 intro m hm C hc
 obtain ⟨DL,dL,hL⟩:=hL m hm C hc
 obtain ⟨DR,dR,hR⟩:=hR m hm C hc
 have m0:=zero_le_one.trans hm
 obtain ⟨D,dd,hd⟩:=splice ht (hl j) (mul_nonneg m0 hc) (m*c)
 refine ⟨max DL DR+ D*m,by positivity, ?_⟩
 intro S K _ _ v na k p site η h bias hη hn hb
 have toll0:=toll_nonneg p
 rw [show m* (bias (fun _=> M)+ b)+ (max NL NR+ 1)* toll p+
       (max DL DR+ D*m)* η=
      (m* (bias (fun _=> M)+ b)+ max NL NR* toll p+ max DL DR* η)
       + D* (m*η)+ toll p by ring]
 apply Controls.split (t:=t) (s:=length j* (m*h j)+ m*c) (j:=j)
 · rw [hb.shave_eq m0]
   exact Controls.mono (hL p site η h bias hη hn hb) (by gcongr<;> exact le_max_left ..)
 · rw [hb.shave_eq m0]
   exact Controls.mono (hR p site η h bias hη hn hb) (by gcongr<;> exact le_max_right ..)
 · intro X _ _ hx
   exact hd p (near_mul (hn j) hm)
     (by rwa [abs_mul,abs_of_nonneg m0, ← mul_add])
private lemma lift_vol {S X:Type} [Finite X] [Nonempty X] (N:Layout J X) (j:J) (n:ℕ):
   vol (((N.pow n).map (Sum.inl:J→ J⊕ S)).Leg (.inl j))≤ n* vol (N.Leg j):=by
 refine le_trans (leg_vol_le _ _ (fun x i=> N.coord j (x i)) ?_) ?_
 · intro x y e l el
   have:l= j:=Sum.inl.inj el
   subst l
   exact fun i=> (N.coord_eq_iff ..).mp (congrFun e i)
 · simp [vol,Nat.card_fun,log_pow]
section power
variable {S K X:Type} [Field K] {v:AbsoluteValue K ℝ} {na:Bool} {k:ℝ}
 (p:QPrice S v na k) (site:J→ Knot→ S)
 [Finite X] [Nonempty X]
private lemma lift_amplify {n:ℕ} (hn:0< n) {cap:J→ ℝ}
   (hh:Controls p site (fun j=> n* cap j) (fun z=> n* f z) (n* b))
   (N:Layout J X) (T:X→ K)
   (hcap: ∀ j,vol (N.Leg j)≤ cap j)
   (hf: ∀ z,p.val (N.map (place site z)) T≤ ↑(f z)):
   p.val (N.map (place site (fun _=> M))) T≤ ↑b:=by
 have e (z):(((N.pow n).map Sum.inl).map (sched site z))=
    (N.map (place site z)).pow n:=by
   rw [← Layout.map_comp,Layout.pow,Layout.map_pi]
   rfl
 have aux:=hh ((N.pow n).map Sum.inl)
   (fun j=> (lift_vol N j n).trans (mul_le_mul_of_nonneg_left (hcap j) (by positivity)))
   (tpow T n) 0 (by
    intro z
    dsimp only
    rw [e,p.val_tpow,zero_add, ← nsmul_eq_mul,WithBot.coe_nsmul]
    exact nsmul_le_nsmul_right (hf z) n)
 rw [e,p.val_tpow,zero_add] at aux
 revert aux
 generalize p.val _ T= x
 induction x
 · exact fun _=> bot_le
 rw [← WithBot.coe_nsmul,nsmul_eq_mul,WithBot.coe_le_coe,WithBot.coe_le_coe]
 exact fun h=> le_of_mul_le_mul_right (by rwa [mul_comm _ (n:ℝ),mul_comm b]) (by positivity)
end power
lemma landscape [Fintype J] (ht:t∈ Set.Ioo 0 1) (hl: ∀ j,0≤ length j)
   (hf:(1-t)* f (fun _=> L)+ t* f (fun _=> R)< b) {C:ℝ} (hc:0≤ C):
   ∃ η:ℝ,0< η∧
   ∀ {S K X:Type} [Field K] {v:AbsoluteValue K ℝ} {na:Bool} {k:ℝ}
     (p:QPrice S v na k) (site:J→ Knot→ S) (a:S),
   p.dist a a≤ C→ (∀ j i,p.dist a (site j i)≤ C)→
   ∀ (h:J→ ℝ),(∀ j,Near p.dist (site j) t (length j) (h j) η)→
   ∀ (bias:Grid J→ ℝ),Drift t length h bias→
   ∀ [Finite X] [Nonempty X] (N:Layout J X) (T:X→ K),
     (∀ j,vol (N.Leg j)≤ C+ |h j|)→
     (∀ z,p.val (N.map (place site z)) T≤ ↑(bias z+ f z))→
     p.val (N.map (place site (fun _=> M))) T≤ ↑(bias (fun _=> M)+ b):=by
 obtain ⟨b',hf',hb'⟩:=exists_between hf
 obtain ⟨A,hA,hP⟩:=bootstrap ht (Proof t length b')
   (fun _=> proof_start)
   (fun _ _ _=> proof_step ⟨ht.1.le,ht.2.le⟩ hl)
   f hf'
 let S' :=Option (J× Knot)
 let T₀:=(C+ ∑ _:S',C)* log 2
 obtain ⟨n,hn⟩:=exists_nat_gt (max 0 ((A*T₀+ 1)/ (b-b')))
 rw [max_lt_iff,div_lt_iff₀ (sub_pos.mpr hb')] at hn
 have hn' :0< n:=by exact_mod_cast hn.1
 obtain ⟨D,hD,hB⟩:=hP n (by exact_mod_cast hn') C hc
 obtain ⟨η,hη,hD'⟩: ∃ η:ℝ,0< η∧ D*η≤ 1:=
   ⟨1/(D+1),by positivity,by rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]; linarith⟩
 refine ⟨η,hη, ?_⟩
 intro S K X _ v na k p site a ha hsite h hnear bias hb _ _ N T hcap hp
 let g:S'→ S:=fun x=> Option.elim x a (fun z=> site z.1 z.2)
 let q:=p.pull g
 let site' (j:J) (i:Knot):S' :=some (j,i)
 have htoll:toll q≤ T₀:=by
   apply mul_le_mul_of_nonneg_right _ (log_nonneg (by norm_num))
   have hd (x):q.dist none x≤ C:=by
     rw [show q= p.pull g from rfl,QPrice.pull_dist]
     cases x
     · exact ha
     · exact hsite _ _
   exact (q.width_le_star none _).trans (add_le_add (hd _) (Finset.sum_le_sum (fun _ _=> hd _)))
 have eq (z):p.val (N.map (place site z)) T= q.val (N.map (place site' z)) T:=by
   unfold q; rw [QPrice.pull_val, ← Layout.map_comp]; rfl
 simp_rw [eq] at hp ⊢
 refine lift_amplify q site' hn' ?_ N T hcap hp
 refine Controls.mono (hB q site' η h bias hη.le ?_ hb) ?_
 · intro j i l
   rw [show q= p.pull g from rfl,QPrice.pull_dist]
   exact hnear j i l
 · linarith only [hn.2,hD',mul_le_mul_of_nonneg_left htoll hA]
end OAI.NumberTheory.RankCircuits.Geo
end
end
end
section
-- SPDX-License-Identifier:Apache-2.0
-- Selected terms adapted from Yao Xu,cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostEq → PE86,AlmostLE → PL86,Much → PM86
open OAI.NumberTheory.RankCircuits.Growth renaming Grow → Gr86
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.FQ
open OAI.NumberTheory.RankCircuits NSA Growth HX
variable {z:Input}{r:Zoom z}{m:Mill z}{M:Mill r.high}
namespace Shuttle
variable {c:Chute r m M}
variable {X Y Z T:M.C.Obj}{x y v t:m.C.Obj}
variable {I J:NSA.Obj.{0}} [z.G.Small I][z.G.Small J]
variable (p:Shuttle c X x) (q:Shuttle c Y y) (k:Shuttle c Z v)
variable (R:((HX.Obj.prod (X) (Y))).Sub)
theorem send_dom:
  p.send R.dom=((p.prod q).send R).dom:=by
 simp only [Obj.Sub.dom,Descends.push_eq_image]
 exact (Knot.fst p q).image R
theorem send_range:
  q.send R.range=((p.prod q).send R).range:=by
 simp only [Obj.Sub.range,Descends.push_eq_image]
 exact (Knot.snd p q).image R
theorem send_relImage (U:X.Sub):
  q.send (R.relImage U)=((p.prod q).send R).relImage (p.send U):=by
 simp [Obj.Sub.relImage,send_range p q]
theorem send_relPreimage (V:Y.Sub):
  p.send (R.relPreimage V)=((p.prod q).send R).relPreimage (q.send V):=by
 simp [Obj.Sub.relPreimage,send_dom p q]
private theorem vert_eq {G:Scale}{κ:Sig G}{C:HX G κ}{X Y:C.Obj} (R:((HX.Obj.prod (X) (Y))).Sub):
 R.vert=R.relImage ⊥:=by apply Obj.Sub.ext;intro;simp [Obj.Sub.mem_relImage]
theorem send_vert:q.send R.vert=((p.prod q).send R).vert:=by
 rw [vert_eq,vert_eq,send_relImage p q,send_bot]
theorem graph_ok (h:R.IsGraph ⊤):((p.prod q).send R).IsGraph ⊤:=by
 simp only [Obj.Sub.isGraph_iff,leAt_top] at h ⊢
 rw [←send_dom p q,←send_vert p q,←p.send_top,←q.send_bot]
 exact ⟨p.send_mono h.1,q.send_mono h.2⟩
def run (f:(HX.Hom (X) (Y))):(HX.Hom (x) (y)):=⟨_,p.graph_ok q _ f.isGraph⟩
theorem send_graph (f:(HX.Hom (X) (Y))):
 (p.prod q).send f.graph=(p.run q f).graph:=rfl
theorem send_image (f:(HX.Hom (X) (Y))) (U:X.Sub):
 q.send (f.image U)=(p.run q f).image (p.send U):=p.send_relImage q _ _
theorem send_preimage (f:(HX.Hom (X) (Y))) (V:Y.Sub):
 p.send (f.preimage V)=(p.run q f).preimage (q.send V):=p.send_relPreimage q _ _
private theorem graph_eq {G:Scale}{κ:Sig G}{C:HX G κ}{X Y:C.Obj} (f:(HX.Hom (X) (Y))):
   f.graph=((Hom.id _).pair f).image ⊤:=by
 apply Obj.Sub.ext
 intro x
 rw [Hom.mem_graph,Hom.mem_image]
 constructor
 · intro h
   exact ⟨x.fst,by simp,by simp [h]⟩
 · rintro ⟨w,_,rfl⟩;simp
theorem Knot.run {p:Shuttle c X x}{q:Shuttle c Y y}{f g} (h:p.Knot q f g):
  p.run q f=g:=by
 apply Hom.graph_injective
 rw [←send_graph,graph_eq,graph_eq,((id p).pair h).image,send_top]
private theorem after_eq {G:Scale}{κ:Sig G}{C:HX G κ}{X Y Z:C.Obj}
   (R:((HX.Obj.prod (X) (Y))).Sub) (S:((HX.Obj.prod (Y) (Z))).Sub):
   S.after R=
   ((Hom.fst X _).pair ((Hom.snd Y Z).comp (Hom.snd ..))).image
    (((Hom.fst X _).pair ((Hom.fst Y Z).comp (Hom.snd ..))).preimage R⊓
     (Hom.snd ..).preimage S):=by
 apply Obj.Sub.ext;intro a
 simp [Obj.Sub.mem_after,Hom.mem_image,Hom.mem_preimage,Obj.El.ext_iff]
 constructor
 · rintro ⟨y,hy⟩
   refine ⟨a.fst.pair (y.pair a.snd),?_⟩
   simpa using hy
 · rintro ⟨x,hx,h,h'⟩
   refine ⟨x.snd.fst,?_⟩
   rw [←h,←h',Obj.El.eta]
   exact hx
theorem Knot.preimage {p:Shuttle c X x}{q:Shuttle c Y y}{f g} (h:p.Knot q f g) (V:Y.Sub):
 p.send (f.preimage V)=g.preimage (q.send V):=by rw [send_preimage p q,h.run]
theorem send_after (S:((HX.Obj.prod (Y) (Z))).Sub):
  (p.prod k).send (S.after R)=((q.prod k).send S).after ((p.prod q).send R):=by
 have h:=Knot.snd p (q.prod k)
 have g:=Knot.fst p (q.prod k)
 rw [after_eq,after_eq,(g.pair ((Knot.snd q k).comp h)).image,send_inf,
  (g.pair ((Knot.fst q k).comp h)).preimage,h.preimage]
theorem run_comp (g:(HX.Hom (Y) (Z))) (f:(HX.Hom (X) (Y))):
  p.run k (g.comp f)=(q.run k g).comp (p.run q f):=
 Hom.graph_injective (p.send_after q k _ _)
@[simp] theorem run_id:p.run p (Hom.id _)=Hom.id _:=(Knot.id _).run
@[simp] theorem run_zero:p.run q 0=0:=(Knot.zero ..).run
@[simp] theorem run_fst:(p.prod q).run p (Hom.fst _ _)=Hom.fst _ _:=
 (Knot.fst ..).run
@[simp] theorem run_snd:(p.prod q).run q (Hom.snd _ _)=Hom.snd _ _:=
 (Knot.snd ..).run
@[simp] theorem run_eval (i:I):
   letI:r.high.G.Small I:=show r.scale.Small I from (‹z.G.Small I›).mono r.le
   (p.pow I).run p (Hom.eval (fun _=>X) i)=Hom.eval (fun _=>x) i:=
 by
  have:r.high.G.Small I:=show r.scale.Small I from (‹z.G.Small I›).mono r.le
  have h:(p.pow I).Knot p (Hom.eval (fun _=>X) i) (Hom.eval (fun _=>x) i):=Knot.eval (p:=p) i
  exact h.run
@[simp] theorem run_pair (f:(HX.Hom (X) (Y))) (g:(HX.Hom (X) (Z))):
  p.run (q.prod k) (f.pair g)=(p.run q f).pair (p.run k g):=by
 have h0:=p.run_comp (q.prod k) q (Hom.fst ..) (f.pair g)
 rw [show (Hom.fst ..).comp (f.pair g)=f from Hom.ext fun _=>by simp,run_fst] at h0
 have h1:=p.run_comp (q.prod k) k (Hom.snd ..) (f.pair g)
 rw [show (Hom.snd ..).comp (f.pair g)=g from Hom.ext fun _=>by simp,run_snd] at h1
 rw [h0,h1]
 exact Hom.ext fun _=>by simp
@[simp] theorem run_add (f g:(HX.Hom (X) (Y))):
  p.run q (f+ g)=p.run q f+ p.run q g:=by
 rw [show f+ g=(Hom.fst Y Y+ Hom.snd _ _).comp (f.pair g)
  from Hom.ext fun _=>by simp,
  p.run_comp (q.prod q),
  run_pair,((Knot.fst q q).add (Knot.snd q q)).run]
 exact Hom.ext fun _=>by simp
end Shuttle
end OAI.NumberTheory.EllipticRank.FQ
end
end
noncomputable section
section
namespace OAI.NumberTheory.RankCircuits.Assembly
open NSA Growth HX HX.Obj Square Igneous Freeze VF
variable [PlaceAPI] {z:Archive}
open Param St ScaleSeq Filter
namespace Cab
variable {F:Cab z}
open Collision Pas
variable {k:Steps z}{p:Param}
def toll (z:Archive) (k:Steps z) (i):=
 z.main.G.res (phase 1 (k i))^ 2
def postage (z:Archive) (p:Param) (k:Steps z):=
 z.main.G.ofReal (rate z p)* rexpect (HDist.unif z.Spect) (toll z k)
omit [PlaceAPI] in
private lemma phaseLegal86:Legal (fun j:fixed ℤ=>phase 1 j):=by
 refine legal_fun fun I _ h=>?_
 exact Lift.plot_map₂ (fun x y:ℝ=>x/y)
  (Lift.plot_map₂ (fun x y:ℝ=>x/y) (Lift.plot_map (fun i:ℤ=>(i:ℝ)) h)
   (legal_auto shearBase I)) (legal_auto (hsqrt 1) I)
omit [PlaceAPI] in
private lemma root86:hsqrt 1=1:=by
 have w:=Z37.ss (show (0:Hy ℝ)≤1 by exact zero_le_one)
 nlinarith [(trop_hsqrt 1).1]
omit [PlaceAPI] in
set_option maxHeartbeats 720000 in
private lemma phaseBound86 (j:fixed ℤ) (b:Gr86 pasFuel (j:fixed ℝ) shearBase):
  z.main.G.Mod (phase 1 j):=by
 have h:=b.mul (Grow.refl shearBase⁻¹)
 rw [mul_inv_cancel₀ Pas.K.s.ne',←div_eq_mul_inv] at h
 unfold phase
 rw [root86,div_one]
 exact Grow.change h ((N36.mq (by decide:25000000≤30000000)).mono (pin_G z))
omit [PlaceAPI] in
set_option maxHeartbeats 800000 in
set_option maxRecDepth 3200 in
lemma legal_toll (hk:LoadsRaw k):Legal (toll z k):=by
 have m:=z.main.G.legal_res_of_mod (f:=fun i=>phase 1 (k i))
  (legal_fun fun _ _ h=>phaseLegal86.map ((legal_ieval_const k).map h))
  (fun i=>phaseBound86 (k i) (hk i))
 exact legal_fun fun _ _ h=>(Scale.legal_pow 2).map (m.map h)
def bill (z:Archive) (p:Param) (k:Steps z) (i):=
 z.main.G.ofReal (rate z p)* toll z k i
omit [PlaceAPI] in
lemma bill_postage (hk:LoadsRaw k):(rexpect (HDist.unif z.Spect)) (bill z p k)= postage z p k:=
 reval_mul (HDist.measure (HDist.unif z.Spect)) (z.main.G.ofReal (rate z p)) (legal_toll hk)
def spine (F:Cab z) (p:Param) (k:Steps z):=
 F.torch.mast boot k• F.lamp boot (std p)
def binder (F:Cab z) (p:Param) (k:Steps z) (d:(NSA.Arr (z.Spect) (z.Spect))):=
 F.spine p (icomp k d)
lemma binder_const (F:Cab z) (i):
  F.binder p k (iconst z.Spect i)= F.mastLamp p (k i):=by
 rw [binder,show icomp k (iconst z.Spect i)= iconst _ (k i) by apply arr_ext;intro;simp]
 rfl
lemma binder_id (F:Cab z):
  F.binder p k (iid z.Spect)= F.spine p k:=by
 rw [binder,show icomp k (iid z.Spect)= k by apply arr_ext;intro;simp]
private lemma good86:boot.Good gS:=Slot.good37 boot_good
 (QS_strictMono.monotone (by decide:50000≤1000000))
private lemma u86 (z:Archive):gS≤z.main.u:=
 QS_strictMono.monotone (by decide:1000000≤200000000)
private lemma live86 (z:Archive):z.main.Live boot:=
 z.main.live (Slot.later35 good86.1 (u86 z))
lemma binder_book (F:Cab z) (hk:LoadsRaw k):
   Book gS (z.helm boot) (F.binder p k):=by
 have h:=good86
 have l:File gS (z.helm boot) (F.lamp boot (std p)):=
   ⟨(F.lamp_box _ (ns_std p)).fits (Scale.Mod.mono (QS_cmp 1100).2
     (QS_strictMono.monotone (by decide:1100≤ 1000000))),
     fun _ hP=>F.hears_lamp h (ns_std p) hP⟩
 have load (d:(NSA.Arr (z.Spect) (z.Spect))):LoadsRaw (icomp k d):=
   fun i=>by rw [icomp_apply];exact hk _
 unfold binder spine
 refine l.book.smul (legal_fun fun I _ v=>
   (F.torch.legal_mast.map (legal_auto boot I)).app ?_) ?_
 · open NSA.Transfer.Prog in
     exact plot_read _ _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _
      (plot_push _ _ (legal_all _).plot (legal_auto _ I)) (legal_auto _ I)) (legal_auto _ I)) (legal_auto k I)) v)
 intro d e P hz hf
 exact (F.torch.trio (live86 z)).mast.fits (by unfold LoadsMat;rw [hz];exact Grow.zero _) (load d) (load e) (hf.map k)
set_option maxHeartbeats 950000 in
set_option maxRecDepth 3200 in
def binderFolio (F:Cab z) (hk:LoadsRaw k) {cap:(NSA.fixed ℝ)} (r:Quoin z.main.G cap)
  (hc:gS.Mod cap) (p):
  Laminate.Folio ((z.torque.body boot 0)) gS ((z.main.G.res boot.nu))⁻¹ r.mesh (F.binder p k) (bill z p k) where
 board:=z.helm boot
 venue:={
  toRoom:=(F.venue good86).toRoom
  seats:=⟨C38.rise (gS_G z) z.spect_mod,
   (z.cold_fueled (live86 z)).toCovers.slim⟩
 }
 book:=F.binder_book hk
 free P hz:=by
  have price:z.main.price (z.hawser.map P)= 0:=by
   have m:=z.hawser.price P
   rw [hz,zero_div] at m
   exact le_antisymm m (z.main.price_nonneg _)
  have t:=z.torque.slot_ver_price (s:=boot)
   (Slot.later35 good86.1 (u86 z)) z.main.u.mod_zero z.torque.ready_coat
   (A:=z.hawser.map P) (by rw [price];exact z.main.u.mod_zero)
  rw [price,mul_zero,zero_mul] at t
  exact t.coarsen (u86 z)
 le:=by
  have ur:z.main.u<z.main.r:=lt_of_not_ge fun l=>z.main.on_u.2 (z.main.on_r.2.mono l)
  exact (u86 z).trans (ur.trans z.main.on_h.2).le
 q_ok:=by
  have g:=gS_G z
  have h:=(Slot.nu35 good86.1).mono g
  have t:=Slot.miNu37 good86
  refine ⟨inv_nonneg.mpr (B35.nonneg h boot.nu_pos.le),?_⟩
  have d:=Foam.Matches.of_res z.main.G _ (t.mono g)
  rw [Scale.res_inv h (fun u=>by
   have k:=u.mul_mod (t.mono g)
   rw [mul_inv_cancel₀ boot.nu_pos.ne'] at k
   exact k (Grow.refl _))] at d
  exact (d.iff_grow (Foam.Matches.one _) (Foam.Matches.of_res _ _ ((B35.selfMod gS).mono g))
   (fun p=>p (Grow.refl _))).mpr t
 mesh:=by rw [r.lo,r.hi];exact ⟨hc.neg,hc⟩
 reg:=legal_fun fun I _ v=>(Scale.legal_mul.map (legal_auto (z.main.G.ofReal (rate z p)) I)).app
  ((legal_toll hk).map v)
section
omit [PlaceAPI]
lemma toll_nn (k:Steps z) (i):0≤ toll z k i:=sq_nonneg _
lemma ave_toll_bounds (hk:LoadsRaw k) {u} (h:∀ i,toll z k i≤ u):
   0≤ (rexpect (HDist.unif z.Spect)) (toll z k)∧ (rexpect (HDist.unif z.Spect)) (toll z k)≤ u:=by
 constructor
 · rw [← rexpect_const (HDist.unif z.Spect) (0:z.main.G.R)]
   unfold rexpect
   apply reval_mono
   · exact legal_fun fun I _ _=>legal_auto _ I
   · exact legal_toll hk
   exact toll_nn k
 · rw [← rexpect_const (HDist.unif z.Spect) u]
   unfold rexpect
   apply reval_mono
   · exact legal_toll hk
   · exact legal_fun fun I _ _=>legal_auto _ I
   exact h
lemma boot_floor_rate_nn (p):0< z.main.G.ofReal (rate z p):=
 (cast_lt ..).mpr (rate_pos ..)
lemma incline_pos:0< incline z:=
 (cast_lt ..).mpr (Real.sqrt_pos.2 (b_pos z.rankR_pos))
lemma postage_bdd (hk:LoadsRaw k) {u}
  (hu:(Gr86 (2) (u) (1))) (h:∀ i,toll z k i≤ u):
  (Gr86 (2) (postage z p k) (1)):=by
 unfold postage
 obtain ⟨a,b⟩:=ave_toll_bounds hk h
 have e:=Grow.trans (K36.rise (g:=2) a b) hu
 have t:Grow 2 (z.main.G.ofReal (rate z p)) 1:=by
  apply ((Foam.Matches.of_val _ _).iff_grow (Foam.Matches.one _) (Foam.Matches.ofNat _ 2)
   (fun p=>p (Grow.refl _))).mpr
  rw [Scale.val_ofReal]
  exact grow_std _
 simpa only [one_mul] using t.mul e
end
end Cab
end OAI.NumberTheory.RankCircuits.Assembly
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA
open ShelfModel Transfer Transfer.Prog
universe u v
variable {j b:Stage} {p:Prop} {G:Type u} {A:G→ Type v} {I:Obj.{v}} {e:Prog.Env G}
variable {s:Sample→ G} {y: ∀ i,A (s i)} {x:I} {f: ∀ t,A t}
private abbrev zm84:= @models_empty j
private abbrev zp84:= @models_push j G A I e x s y
private abbrev zt84:= @rep_readType j G A e s
private abbrev zr84 {h:Fits G A f e I}:= @rep_read j G A f e I h s
private abbrev zf84:= @Prog.fits j G A f e I s
private abbrev zd84 (w:I) (a:Sample→ Type v):= @discharge j b p I w a
private abbrev zx84 (w:I) (a:Type v):= @dischargeFixed j b p I w a
private abbrev zb84:=doneBase j p
private abbrev zc84:=doneClose b p
private abbrev zs84 {C:Type u}:= @rep_std j C
private abbrev zi84 {C:Sample→ Type v} {w: ∀ i,C i}:= @Rep.reidx j I C x w
private abbrev zu84 (u:Prog.Env G) (F:G→ Type v) {J:Obj.{v}} (w:J):=Prog.push G F J u w
private abbrev zv84 (u:Prog.Env G) (A:G→ Type v) (f: ∀ t,A t) (I:Obj.{v})
 (h:Prog.Fits G A f u I):=Prog.read G A f u I h
end
section
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth ScaleSeq Square Igneous Freeze HX Pas
open NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog Square.NF in
set_option maxHeartbeats 950000 in
private theorem cancel84 (k:NF) (P Q I:NSA.Obj.{0})
  (x y:Arr P (Arr Q (mat k I I))):x= x-y+y:=by
 obtain ⟨j,ak,hk⟩:=exists_rep_hy k
 obtain ⟨r,aP,hp⟩:=(rep_std j Type).exists_rep P
 obtain ⟨s,aQ,hq⟩:=(rep_std r.stage Type).exists_rep Q
 obtain ⟨t,aI,hi⟩:=(rep_std s.stage Type).exists_rep I
 have e:=rep_arr ((hp.reidx s).reidx t) (rep_arr (hq.reidx t)
  (rep_mat (((hk.reidx r).reidx s).reidx t) hi hi))
 obtain ⟨u,a,hx⟩:=e.exists_rep x
 obtain ⟨v,b,hy⟩:=(e.reidx u).exists_rep y
 have h:=hx.reidx v
 have d:Rep v.stage (x-y) (fun i=>a (v i)- b i):=
  rep_read _ _ _ _ _ _ _
   (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
   (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
   (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty
   (((((hk.reidx r).reidx s).reidx t).reidx u).reidx v))
   ((((hp.reidx s).reidx t).reidx u).reidx v))
   (((hq.reidx t).reidx u).reidx v)) ((hi.reidx u).reidx v)) h) hy)
 have l:Rep v.stage (x-y+y) (fun i=>a (v i)- b i+ b i):=
  rep_read _ _ _ _ _ _ _
   (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
   (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
   (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty
   (((((hk.reidx r).reidx s).reidx t).reidx u).reidx v))
   ((((hp.reidx s).reidx t).reidx u).reidx v))
   (((hq.reidx t).reidx u).reidx v)) ((hi.reidx u).reidx v)) d) hy)
 exact (h.eq_iff l).mpr (Filter.Eventually.of_forall fun i=> (sub_add_cancel _ _).symm)
set_option synthInstance.maxSize 2048 in
lemma Square.Station.MatchDepth.ok {z:Station} {p} {A B:z.localMat p} {e}
  (h:z.MatchDepth e A B) (k:z.OkLocal B):z.OkLocal A:=by
 obtain ⟨C,m,r⟩:=h.dvd
 rw [show A=A-B+B from cancel84 _ _ _ _ A B,r]
 exact .add (.mul (.depth _) m) k
namespace Pas
variable {z:Archive} (T:Torch z) (p:HPrime)
section
open NSA.ShelfModel
variable {p} {j:Stage} {J:Sample→EC.Job z.E} {S:Sample→Type} {P:Sample→Nat.Primes}
private lemma size84 (a:Rep j (job z.E) J):Rep j (masterN z.E) (fun i=>(J i).d):=
 rep_read _ _ _ _ _ _ _ (zp84 zm84 a)
private lemma spin84 (a:Rep j (job z.E) J) (c:Rep j z.Spect S):
  Rep j (Spins z) (fun i=>S i→ Keys.Pad (J i)):=
 rep_arr c (rep_arr (rep_std _ (Dot z.E)) (EC.rep_hgrid (size84 (z:=z) a)))
private lemma rad84 (a:Rep j (job z.E) J) (b:Rep j p P) (c:Rep j z.Spect S):
  Rep j (Radio z p) (fun i=>FinEmb (J i).K (P i)→ (J i).Gal→ S i→ Keys.Board (J i)→ (J i).K):=by
 have f:Rep j z.k (fun i=>Igneous.Job.nf (J i)):=rep_read _ _ _ _ _ _ _ (zp84 zm84 a)
 have l:=rep_arr (rep_std _ (Keys.Button z.E)) (EC.rep_hgrid (size84 (z:=z) a))
 exact rep_arr (NF.rep_fin f b) (rep_arr (NF.rep_Gal f) (rep_arr c (rep_arr l (NF.rep_K f))))
end
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 2400 in
set_option maxHeartbeats 3700000 in
def groove (e:(NSA.fixed ℕ)) (t:Spins z) (k:Steps z):z.main.localMat p:=
 tuner T (zv84 (zu84 (zu84 (zu84 (zu84 (zu84 (zu84 (zu84 (zu84 Prog.empty (fun ρ=>EC.Job z.E) (Igneous.job z.E)) (fun ρ=>Nat.Primes) p) (fun ρ=>Type) (z.toFiling.3)) (fun ρ=>ℕ) (T.c)) (fun ρ=>(Igneous.Freeze.Dot z.E)→ EC.Z) (T.y)) (fun ρ=>ρ.1.1.2→ (Igneous.Freeze.Dot z.E)→ EC.Grid (EC.Job.d ρ.1.1.1.1.2)) t) (fun ρ=>ℕ) e) (fun ρ=>ρ.1.1.1.1.2→ ℤ) k) (fun ρ=>(FinEmb (Square.StationField.K (Igneous.Job.nf ρ.1.1.1.1.1.1.1.2)) ρ.1.1.1.1.1.1.2)→ (AlgEquiv Rat (Square.StationField.K (Igneous.Job.nf ρ.1.1.1.1.1.1.1.2)) (Square.StationField.K (Igneous.Job.nf ρ.1.1.1.1.1.1.1.2)))→ ρ.1.1.1.1.1.2→ (Igneous.Freeze.Keys.Board ρ.1.1.1.1.1.1.1.2)→ EC.Job.K ρ.1.1.1.1.1.1.1.2) (fun ρ=>fun d=>fun σ=>fun i=>Pas.clipSong ρ.1.1.1.1.1.1.1.2 ρ.1.1.1.1.2 ρ.1.1.1.2 (Pas.verticalAt d σ) (ρ.1.1.2 i) ρ.1.2 (ρ.2 i)) (Pas.Radio z p) (zc84 (fun _=>zx84 (Igneous.job z.E) _ (zs84 (EC.Job z.E)) (fun _ h8=>zx84 (T.c) _ (zs84 ℕ) (fun _ h10=>zx84 (T.y) _ (zt84 (zp84 (zp84 zm84 (zs84 (Igneous.Freeze.Dot z.E))) (zs84 EC.Z))) (fun _ h12=>zx84 (z.toFiling.3) _ (zs84 Type) (fun _ h14=>zd84 t _ (spin84 (z:=z) h8 h14) (fun r15 _ h17=>zx84 e _ (zs84 ℕ) (fun _ h19=>zd84 k _ (rep_arr (zi84 h14 r15) (zs84 ℤ)) (fun r20 _ h22=>zx84 p _ (zs84 Nat.Primes) (fun _ h24=>zb84 (zf84 (zp84 (zp84 (zp84 (zp84 (zp84 (zp84 (zp84 (zp84 zm84 (zi84 (zi84 h8 r15) r20)) h24) (zi84 (zi84 h14 r15) r20)) (zi84 (zi84 h10 r15) r20)) (zi84 (zi84 h12 r15) r20)) (zi84 h17 r20)) (zi84 h19 r20)) h22) (rad84 (z:=z) (p:=p) (zi84 (zi84 h8 r15) r20) h24 (zi84 (zi84 h14 r15) r20))))))))))))))
set_option synthInstance.maxSize 2048 in
private lemma keys_sub {E} {J:EC.Job E} {L:Type} [Finite L] (A:Keys.Action J L)
  (u v):Keys.mat A (u-v)= Keys.mat A u- Keys.mat A v:=by
 classical
 let:=Fintype.ofFinite L
 rw [← Keys.spec_mat,map_sub,Keys.spec_mat,Keys.spec_mat]
set_option synthInstance.maxSize 2048 in
private lemma floor_bundle {E} {J:EC.Job E} {S L:Type} [Finite L] (A:Keys.Action J L)
   {p} (hp:J.Test p) (w:FinEmb J.K p)
   {u v:S→ Keys.Board J→ J.K} {c:ℝ} (hc:0≤ c)
   (h: ∀ i q, ‖w (u i q- v i q)‖ ≤ c) (i j):
   ‖w (bundle (fun i=> Keys.mat A (u i)) i j-
     bundle (fun i=> Keys.mat A (v i)) i j)‖ ≤ c:=by
 classical
 rw [bundle_apply,bundle_apply]; split
 · rw [← Matrix.sub_apply, ← keys_sub]
   exact Keys.floor_mat _ hp _ (fun q=> h _ q) ..
 · simpa
section
open NSA.ShelfModel Filter NF EC
open NSA.Pin21 hiding im ad ask
open NSA.Pin25
variable {p}
variable {u:Radio z p}
universe u84 v84
private abbrev zu {G:Type u84} (F:G→ Type v84) {J:NSA.Obj.{v84}}:=Prog.push G F J
private abbrev Sw44 {E:EC.Env} (J:EC.Job E) (S:Type):=
 J.Gal→ S→ Keys.Board J→ J.K
private abbrev Ra44 {E:EC.Env} (J:EC.Job E) (P:Nat.Primes) (S:Type):=
 FinEmb J.K P→ Sw44 J S
private abbrev ctx44 (z:Archive) (p:HPrime):=
 zu (fun _=>Type) (zu (fun _=>Nat.Primes) (zu (fun _=>EC.Job z.E) Prog.empty (job z.E)) p) z.Spect
private abbrev A44 (E:EC.Env):=Σ _:(Σ _:(Σ _:Unit,EC.Job E),Nat.Primes),Type
private abbrev channel44 {E:EC.Env} (r:A44 E):=Ra44 r.1.1.2 r.1.2 r.2
variable {j:Stage} {J:Sample→EC.Job z.E} {P:Sample→Nat.Primes} {S L:Sample→Type}
 {U W:∀i,Ra44 (J i) (P i) (S i)} {Y:∀i,Sw44 (J i) (S i)} {F:∀i,Keys.Action (J i) (L i)}
private lemma fld44 (a:Rep j (job z.E) J):Rep j z.k (fun i=>Igneous.Job.nf (J i)):=
 rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty a)
private lemma ctxRep44 (a:Rep j (job z.E) J) (b:Rep j p P) (c:Rep j z.Spect S):
  Models j (ctx44 z p) (fun i=>⟨⟨⟨(),J i⟩,P i⟩,S i⟩):=
 models_push _ _ _ _ _ _ _ (NSA.Pin27.model₂ a b) c
private lemma all44 (p:HPrime) (z:Archive):∃ (j:Stage) (J:Sample→EC.Job z.E) (P:Sample→Nat.Primes)
  (S:Sample→Type),Rep j (job z.E) J∧ Rep j p P∧ Rep j z.Spect S:=by
 obtain ⟨j,J,P,a,b⟩:=pair_rep_hy (job z.E) p
 obtain ⟨r,S,c⟩:=(rep_std j Type).exists_rep z.Spect
 exact ⟨_,_,_,_,a.reidx r,b.reidx r,c⟩
set_option maxHeartbeats 800000 in
private lemma keys44 (a:Rep j (job z.E) J) (l:Rep j (Rest z) L):
 Rep j (console z.E (Rest z)) (fun i=>Keys.Action (J i) (L i)):=
by
 let env:=Pin21.ad (Pin21.ad start (job z.E)) (Rest z)
 have e:env.valid j (fun i=>⟨⟨(),J i⟩,L i⟩):=⟨⟨rfl,a⟩,l⟩
 exact (Pin21.im env (console z.E (Rest z))).val.get e
private abbrev rig44 (T:Torch z) (u:Radio z p):=
 zu (fun r=>Ra44 r.1.1.1.1.2 r.1.1.1.2 r.1.1.2)
  (zu (fun r=>Keys.Action r.1.1.1.2 r.2) (zu (fun _=>Type) (ctx44 z p) (Rest z)) T.keys) u
set_option maxHeartbeats 700000 in
private lemma rigRep44 (a:Rep j (job z.E) J) (b:Rep j p P) (c:Rep j z.Spect S)
  (l:Rep j (Rest z) L) (f:Rep j T.keys F) (d:Rep j u U):
  Models j (rig44 T u) (fun i=>⟨⟨⟨⟨⟨⟨(),J i⟩,P i⟩,S i⟩,L i⟩,F i⟩,U i⟩):=
 models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
  (ctxRep44 a b c) l) f) d
set_option maxHeartbeats 850000 in
private lemma tun44 (a:Rep j (job z.E) J) (b:Rep j p P) (c:Rep j z.Spect S)
  (l:Rep j (Rest z) L) (f:Rep j T.keys F) (d:Rep j u U):
  Rep j (tuner T u) (fun i v σ=>bundle (fun x=>Keys.mat (F i) (U i v σ x))):=
 rep_read _ _ _ _ _ _ _ (rigRep44 T a b c l f d)
variable {K:∀i,S i→ℤ} {D:Sample→Dot z.E→EC.Z}
 {k:Steps z} {n:Sample→ℤ} {t:Hy ℤ}
set_option maxHeartbeats 380000 in
open NSA.Pin21 in
private lemma mark68 {E:EC.Env} {y:Hy EC.Z} {V:Sample→EC.Z} {L:Sample→ℕ}
 (r:Rep j (masterN E) L) (e:Rep j y V):
 Tr j (IsLabel E y) (fun i=>pr (V i)∈E.level (L i)):=by
 let C:=Pin21.ad (Pin21.ad start (masterN E) (Pin21.im _ _)) y (Pin21.im _ _)
 have t:C.valid j (fun i=>⟨⟨(),L i⟩,V i⟩):=⟨⟨rfl,r⟩,e⟩
 exact (Pin21.ask C (IsLabel E y)).val.get t
set_option maxHeartbeats 385000 in
private lemma testY68 (a:Rep j (job z.E) J) (d:Rep j T.y D):
  Tr j (Stringed T.y) (fun i=>InKey (J i) (D i)):=by
 have r:Rep j (masterN z.E) (fun i=>(J i).d):=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty a)
 refine tr_all (Pixel z.E) (fun _=>Dot z.E) (fun x=>IsLabel z.E (T.y x))
  (fun i x=>pr (D i x)∈z.E.level (J i).d) (rep_std j (Dot z.E)) ?_
 intro x s y e
 have f:Rep s.stage (T.y x) (fun i=>D (s i) (y i)):=
  rep_ieval (rep_std s.stage (Dot z.E)) (rep_std s.stage EC.Z) (d.reidx s) e
 exact mark68 (E:=z.E) (r.reidx s) f
private lemma sm68 (c:Rep j z.Spect S) (b:Rep j t n) (e:Rep j k K):
  Rep j (t•k) (fun i x=>n i*K i x):=
 rep_arrLift c (fun x y:ℤ=>x*y) (rep_iconst c (rep_std j ℤ) b) e
variable {A E:Sample→ℕ} {spin:Spins z} {V:∀i,S i→Keys.Pad (J i)} {e:fixed ℕ}
private lemma play68 (g:Rep j (job z.E) J) (b:Rep j p P) (s:Rep j z.Spect S)
  (c:Rep j T.c A) (d:Rep j T.y D) (l:Rep j spin V) (e:Rep j k K):
  Rep j (playback T p spin k) (fun i (v:FinEmb (J i).K (P i)) (σ:(J i).Gal) x=>
   song (J i) (A i) (D i) (verticalAt v σ) (V i x) (K i x)):=
 rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
  (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (ctxRep44 g b s) c) d) l) e)
set_option maxHeartbeats 950000 in
private lemma groove84 (g:Rep j (job z.E) J) (b:Rep j p P) (s:Rep j z.Spect S)
  (l:Rep j (Rest z) L) (f:Rep j T.keys F)
  (c:Rep j T.c A) (d:Rep j T.y D) (a:Rep j spin V) (m:Rep j e E) (w:Rep j k K):
  Rep j (groove T p e spin k) (fun i (v:FinEmb (J i).K (P i)) (σ:(J i).Gal)=>bundle (fun x=>Keys.mat (F i)
   (clipSong (J i) (A i) (D i) (verticalAt v σ) (V i x) (E i) (K i x)))):=by
 unfold groove
 refine tun44 T g b s l f (U:=fun i (v:FinEmb (J i).K (P i)) (σ:(J i).Gal) x=>
  clipSong (J i) (A i) (D i) (verticalAt v σ) (V i x) (E i) (K i x)) ?_
 exact rep_read _ _ _ _ _ _ _ (zp84 (zp84 (zp84 (zp84 (zp84 (ctxRep44 g b s) c) d) a) m) w)
end
section
open NSA.ShelfModel NSA.Pin27 NF FlightRep
variable {z:Archive} {p:HPrime} {j:Stage} {K:Sample→StationField} {S:Sample→Type} {P:Sample→Nat.Primes}
 {e:fixed ℕ} {E:Sample→ℕ}
private abbrev D14:=Σ _:(Σ _:Root StationField,Nat.Primes),Type
private abbrev M14 (s:D14):=Box s.1.1.2 s.2 s.1.2
private abbrev B14:=Σ s:Sigma M14,M14 s.1
private abbrev T14:=Σ _:B14,ℕ
private def dp14 (t:T14):Prop:=
 ∀ v σ i j,‖verticalAt v σ (t.1.1.2 v σ i j-t.1.2 v σ i j)‖≤(t.1.1.1.1.2.val:ℝ)⁻¹^t.2
set_option maxHeartbeats 970000 in
private lemma depth84 {A B:z.main.localMat p} {U V:∀i,Box (K i) (S i) (P i)}
  (g:Rep j z.k K) (n:Rep j z.main.L S) (m:Rep j p P)
  (d:Rep j A U) (l:Rep j B V) (f:Rep j e E):Tr j (z.main.MatchDepth e A B)
  (fun i=>∀ v σ x y,‖verticalAt v σ (U i v σ x y-V i v σ x y)‖≤((P i).val:ℝ)⁻¹^(E i)):=by
 have w:=models_push _ M14 _ _ A _ U (models_push _ (fun _=>Type) (fixed (Type 0)) _ _ _ S (model₂ g m) n) d
 have o:=models_push _ (fun s:Sigma M14=>M14 s.1) _ _ B _ V w l
 exact tr_readProp _ dp14 _ _ (models_push _ (fun _=>ℕ) (fixed ℕ) _ _ _ _ o f)
end
open NSA.ShelfModel Filter
set_option maxRecDepth 4000 in
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 3800000 in
lemma groove_matches [PlaceAPI] (hp:TestPrime z.E p) (e t k):
  z.main.MatchDepth e (groove T p e t k) (tuner T (playback T p t k)):=by
 obtain ⟨j,J,P,S,g,b0,s⟩:=all44 p z
 obtain ⟨r0,v0,l⟩:=(rep_std j Type).exists_rep (Rest z)
 have g:=g.reidx r0; have b0:=b0.reidx r0; have s:=s.reidx r0
 obtain ⟨r1,v1,f⟩:=(keys44 g l).exists_rep T.keys
 have g:=g.reidx r1; have b0:=b0.reidx r1; have s:=s.reidx r1; have l:=l.reidx r1
 obtain ⟨r2,v2,c0⟩:=(rep_std _ ℕ).exists_rep T.c
 have g:=g.reidx r2; have b0:=b0.reidx r2; have s:=s.reidx r2; have l:=l.reidx r2; have f:=f.reidx r2
 obtain ⟨r3,v3,d0⟩:=(rep_arr (rep_std _ (Dot z.E)) (rep_std _ EC.Z)).exists_rep T.y
 have g:=g.reidx r3; have b0:=b0.reidx r3; have s:=s.reidx r3; have l:=l.reidx r3; have f:=f.reidx r3; have c0:=c0.reidx r3
 obtain ⟨r4,v4,a⟩:=(spin84 (z:=z) g s).exists_rep t
 have g:=g.reidx r4; have b0:=b0.reidx r4; have s:=s.reidx r4; have l:=l.reidx r4; have f:=f.reidx r4; have c0:=c0.reidx r4; have d0:=d0.reidx r4
 obtain ⟨r5,v5,m0⟩:=(rep_std _ ℕ).exists_rep e
 have g:=g.reidx r5; have b0:=b0.reidx r5; have s:=s.reidx r5; have l:=l.reidx r5; have f:=f.reidx r5; have c0:=c0.reidx r5; have d0:=d0.reidx r5; have a:=a.reidx r5
 obtain ⟨r6,v6,w⟩:=(rep_arr s (rep_std _ ℤ)).exists_rep k
 have g:=g.reidx r6; have b0:=b0.reidx r6; have s:=s.reidx r6; have l:=l.reidx r6; have f:=f.reidx r6; have c0:=c0.reidx r6; have d0:=d0.reidx r6; have a:=a.reidx r6; have m0:=m0.reidx r6
 have u:=groove84 T g b0 s l f c0 d0 a m0 w
 have v:=tun44 T g b0 s l f (play68 T g b0 s c0 d0 a w)
 apply (depth84 (fld44 g) (rep_prod s l) b0 u v m0).mpr
 have hc:=T.c_dvd
 rw [internal_dvd] at hc
 filter_upwards [(testY68 T g d0).mp T.y_good,
  (Pin27.predRep₂ (fun (x:EC.Job z.E) p=>x.Test p) g b0).mp hp,
  (Pin27.predRep₂ (· ∣ ·) c0 (size84 (z:=z) g)).mp hc,
  (rep_finite l).mp (inferInstance:HFinite (Rest z)).out] with i y h c fin
 letI:=fin
 intro v σ i j
 exact floor_bundle _ h (verticalAt v σ) (by positivity)
  (fun i q=> (cycle h).clip_price c y _ _ _ _ q) _ _
set_option synthInstance.maxSize 2048 in
private lemma slide_std {E} {J:EC.Job E} {S L:Type}
  [Finite S] [Finite L] [inst:Fintype (S× L)] (A:Keys.Action J L)
  {m:ℕ} {x:Port S (Fin m)} {t:S→ Keys.Pad J} (h:x.Free t)
  {e} (he:e≤ m) {p} (c y) (w:FinEmb J.K p) (r b:ℤ):
  let P:=strand L (icast J.K (x.infM (shiftM m b)))
  let D:=strand L (icast J.K (x.infM (passM m e)))
  let F i l:=Keys.mat A (clipSong J c y w (t i) e (r• l))
  (P* bundle (fun i=> F i (x.get i:ℤ)))* D=
    (bundle (fun i=> F i ((x.get i:ℤ)+ b))* P)* D:=by
 let:=Fintype.ofFinite S
 let:=Fintype.ofFinite L
 have g:inst= instFintypeProd S L:=Subsingleton.elim ..
 subst inst
 intro P D F
 refine x.interpolate_bundle F (by intro i a; dsimp only [F]; rw [h i]) e he (fun i=> IsMahler.mono ?_ (Nat.le_succ _)) b
 classical
 simpa [F,Keys.spec_mat] using
  ((clipMahler J c y w (t i) e).affine r 0).map (Keys.spec A).mat
section
open NSA.ShelfModel NSA.Pin27
variable {S:NSA.Obj.{0}} {m:fixed ℕ} {j:Stage} {s:Sample→Type} {b:Sample→ℕ}
private lemma port84 (a:Rep j S s) (d:Rep j m b):
  Rep j (HP S (HFin m)) (fun i=>Port (s i) (Fin (b i))):=
 rep_readType _ _ _ _ (model₂ a (rep_hfin d))
private lemma rs35 {x:HP S (HFin m)} {X:∀r,Port (s r) (Fin (b r))}
  {t:Arr S (fixed ℤ)} {u:∀r,s r→ℤ} (hs:Rep j S s) (hm:Rep j m b)
  (hx:Rep j x X) (ht:Rep j t u):
  Rep j (hpShift x t) (fun r=>(X r).vary fun a=>shiftM (b r) (u r a)):=by
 unfold hpShift Pin21.Image.pick
 exact rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (model₂ hs hm) hx) ht)
private lemma rn35 {x:HP S (HFin m)} {X:∀r,Port (s r) (Fin (b r))}
  (hs:Rep j S s) (hm:Rep j m b) (hx:Rep j x X):
  Rep j (hpNode x) (fun r (a:s r)=>((X r).get a:ℤ)):=by
 unfold hpNode Pin21.Image.pick
 exact rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (model₂ hs hm) hx)
private lemma pass84 {x:HP S (HFin m)} {X:∀r,Port (s r) (Fin (b r))} {e:fixed ℕ} {E:Sample→ℕ}
  (hs:Rep j S s) (hm:Rep j m b) (hx:Rep j x X) (he:Rep j e E):
  Rep j (hpPass x e) (fun r=>(X r).infM (passM (b r) (E r))):=by
 unfold hpPass
 exact rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (model₂ hs hm) hx) he)
end
section
open NSA.ShelfModel
variable {p} {m e:fixed ℕ} {x:HP z.Spect (HFin m)} {t:Spins z} {r b:fixed ℤ}
 {j:Stage} {J:Sample→EC.Job z.E} {P:Sample→Nat.Primes} {S L:Sample→Type}
 {F:∀i,Keys.Action (J i) (L i)} {A E M:Sample→ℕ} {D:Sample→Dot z.E→EC.Z}
 {V:∀i,S i→Keys.Pad (J i)} {W:∀i,Port (S i) (Fin (M i))} {R Z:Sample→ℤ}
private lemma free84 (g:Rep j (job z.E) J) (s:Rep j z.Spect S) (m':Rep j m M)
  (u:Rep j x W) (a:Rep j t V):Tr j (hpFree x t) (fun i=>(W i).Free (V i)):=
 tr_readProp _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
  (models_push _ (fun _=>Type) _ _ _ _ _ (Pin27.model₂ s (rep_hfin m'))
   (rep_arr (rep_std _ (Dot z.E)) (EC.rep_hgrid (size84 (z:=z) g)))) u) a)
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 2750000 in
private lemma slide84 (h:hpFree x t) (he:e≤ m)
  (g:Rep j (job z.E) J) (b0:Rep j p P) (s:Rep j z.Spect S)
  (l:Rep j (Rest z) L) (f:Rep j T.keys F) (c0:Rep j T.c A) (d0:Rep j T.y D)
  (a:Rep j t V) (m0:Rep j e E) (m':Rep j m M) (x':Rep j x W) (r':Rep j r R) (b':Rep j b Z)
  (fs:∀i,Finite (S i)) (fl:∀i,Finite (L i)):
  let P:=z.hitch p (hpShift x (iconst z.Spect b))
  let D:=z.hitch p (hpPass x e)
  (P* groove T p e t (r• hpNode x))* D=
   (groove T p e t (r• (hpNode x+ iconst _ b))* P)* D:=by
 have k:=fld44 g
 have n:=rep_prod s l
 have fi:∀i,Finite (S i×L i):=by
  intro i
  letI:=fs i
  letI:=fl i
  infer_instance
 have j0:=rep_iconst s (rep_std _ ℤ) b'
 have y:=rn35 s m' x'
 have P0:=Prism.Rotor.hitchRep68 k s l b0 (rs35 s m' x' j0)
 have D0:=Prism.Rotor.hitchRep68 k s l b0 (pass84 s m' x' m0)
 have U0:=groove84 T g b0 s l f c0 d0 a m0 (sm68 (z:=z) s r' y)
 have V0:=groove84 T g b0 s l f c0 d0 a m0
  (sm68 (z:=z) s r' (rep_arrLift s (fun x y:ℤ=>x+y) y j0))
 have u:=FlightRep.loc k n b0 P0 U0 z.main.finite.out fi
 have v:=FlightRep.loc k n b0 V0 P0 z.main.finite.out fi
 apply ((FlightRep.loc k n b0 u D0 z.main.finite.out fi).eq_iff
  (FlightRep.loc k n b0 v D0 z.main.finite.out fi)).mpr
 filter_upwards [(free84 g s m' x' a).mp h,(NSA.ple m0 m').mp he] with i h1 h2
 letI:=fs i
 letI:=fl i
 funext v σ
 exact @slide_std _ _ _ _ (fs i) (fl i) (Fintype.ofFinite (S i× L i))
  (F i) _ _ _ h1 _ h2 _ (A i) (D i) (verticalAt v σ) (R i) (Z i)
end
set_option maxRecDepth 4000 in
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 3800000 in
lemma slide_groove {m} {x:HP z.Spect (HFin m)} {t} (h:hpFree x t)
  {e} (he:e≤ m) (r b:(NSA.fixed ℤ)):
  let P:=z.hitch p (hpShift x (iconst z.Spect b))
  let D:=z.hitch p (hpPass x e)
  (P* groove T p e t (r• hpNode x))* D=
    (groove T p e t (r• (hpNode x+ iconst _ b))* P)* D:=by
 obtain ⟨j,J,P,S,g,b0,s⟩:=all44 p z
 obtain ⟨r0,v0,l⟩:=(rep_std j Type).exists_rep (Rest z)
 have g:=g.reidx r0; have b0:=b0.reidx r0; have s:=s.reidx r0
 obtain ⟨r1,v1,f⟩:=(keys44 g l).exists_rep T.keys
 have g:=g.reidx r1; have b0:=b0.reidx r1; have s:=s.reidx r1; have l:=l.reidx r1
 obtain ⟨r2,v2,c0⟩:=(rep_std _ ℕ).exists_rep T.c
 have g:=g.reidx r2; have b0:=b0.reidx r2; have s:=s.reidx r2; have l:=l.reidx r2; have f:=f.reidx r2
 obtain ⟨r3,v3,d0⟩:=(rep_arr (rep_std _ (Dot z.E)) (rep_std _ EC.Z)).exists_rep T.y
 have g:=g.reidx r3; have b0:=b0.reidx r3; have s:=s.reidx r3; have l:=l.reidx r3; have f:=f.reidx r3; have c0:=c0.reidx r3
 obtain ⟨r4,v4,a⟩:=(spin84 (z:=z) g s).exists_rep t
 have g:=g.reidx r4; have b0:=b0.reidx r4; have s:=s.reidx r4; have l:=l.reidx r4; have f:=f.reidx r4; have c0:=c0.reidx r4; have d0:=d0.reidx r4
 obtain ⟨r5,v5,m0⟩:=(rep_std _ ℕ).exists_rep e
 have g:=g.reidx r5; have b0:=b0.reidx r5; have s:=s.reidx r5; have l:=l.reidx r5; have f:=f.reidx r5; have c0:=c0.reidx r5; have d0:=d0.reidx r5; have a:=a.reidx r5
 obtain ⟨r6,v6,m'⟩:=(rep_std _ ℕ).exists_rep m
 have g:=g.reidx r6; have b0:=b0.reidx r6; have s:=s.reidx r6; have l:=l.reidx r6; have f:=f.reidx r6; have c0:=c0.reidx r6; have d0:=d0.reidx r6; have a:=a.reidx r6; have m0:=m0.reidx r6
 obtain ⟨r7,v7,x'⟩:=(port84 s m').exists_rep x
 have g:=g.reidx r7; have b0:=b0.reidx r7; have s:=s.reidx r7; have l:=l.reidx r7; have f:=f.reidx r7; have c0:=c0.reidx r7; have d0:=d0.reidx r7; have a:=a.reidx r7; have m0:=m0.reidx r7; have m':=m'.reidx r7
 obtain ⟨r8,v8,r'⟩:=(rep_std _ ℤ).exists_rep r
 have g:=g.reidx r8; have b0:=b0.reidx r8; have s:=s.reidx r8; have l:=l.reidx r8; have f:=f.reidx r8; have c0:=c0.reidx r8; have d0:=d0.reidx r8; have a:=a.reidx r8; have m0:=m0.reidx r8; have m':=m'.reidx r8; have x':=x'.reidx r8
 obtain ⟨r9,v9,b'⟩:=(rep_std _ ℤ).exists_rep b
 have g:=g.reidx r9; have b0:=b0.reidx r9; have s:=s.reidx r9; have l:=l.reidx r9; have f:=f.reidx r9; have c0:=c0.reidx r9; have d0:=d0.reidx r9; have a:=a.reidx r9; have m0:=m0.reidx r9; have m':=m'.reidx r9; have x':=x'.reidx r9; have r':=r'.reidx r9
 obtain ⟨q,_,fins⟩:=reindex_of_eventually (((rep_finite s).mp (inferInstance:HFinite z.Spect).out).and
  ((rep_finite l).mp (inferInstance:HFinite (Rest z)).out))
 exact slide84 T h he (g.reidx q) (b0.reidx q) (s.reidx q) (l.reidx q) (f.reidx q)
  (c0.reidx q) (d0.reidx q) (a.reidx q) (m0.reidx q) (m'.reidx q) (x'.reidx q)
  (r'.reidx q) (b'.reidx q) (fun i=>(fins i).1) (fun i=>(fins i).2)
end Pas
namespace Assembly.Cab.Boiler
open scoped Radio
variable [PlaceAPI] {z:Archive} {p:HPrime}
variable {X:z.main.H.Obj} {F:Cab z} {K:Deck z p X} (B:Boiler F K)
include B
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1300000 in
lemma draft_playback {x:HP z.Spect (HFin volExtra)} {t} (h:hpFree x t)
  (r:(NSA.fixed ℤ)) {b:(NSA.fixed ℤ)} (hb:OAI.NumberTheory.RankCircuits.Growth.Grow (pasFuel) ((b:(NSA.fixed ℝ))) (shearBase)):
  Draft (K.helm.shift x (iconst _ b))
   (K.play (F.torch) (playback (F.torch) p t (r• hpNode x)))
   (K.play (F.torch) (playback (F.torch) p t (r• (hpNode x+ iconst _ b)))):=by
 have l:(B.e:(NSA.fixed ℝ))≤ volLong:=hnatCast_le.mpr B.limit
 have large:Much (Q 1000000) (volLong:(NSA.fixed ℝ)) (volExtra:(NSA.fixed ℝ)):=by
  rw [volLong_real,volExtra_real]
  exact K36.smaller Pas.K.p (Q_pos _) (Q_gap (by decide:1000000<10000000)) 20
 have nn (n:NSA.fixed ℕ):0≤ (n:NSA.fixed ℝ):=by
  rw [← show (hnatCast 0:NSA.fixed ℝ)=0 from hnatCast_zero,hnatCast_le]
  exact zero_le
 have small:=Grow.trans_much (K36.rise (nn _) l) large
 have le:B.e≤ volExtra:=by
  apply (hnatCast_le (α:=ℝ)).mp
  exact (le_abs_self _).trans (small.abs_lt.le.trans (abs_of_nonneg (nn _)).le)
 have modq:=Scale.Mod.mono (VF.N36.mq (by decide:1000000≤200000000)) VF.N36.camp
 apply K.fueled.dust_pass modq x vol_volExtra B.e small
 have w:=ringing_playback (F.torch) p K.test t
 have o k:=(w k).ok (F.torch) K.test
 have g:=groove_matches (F.torch) p K.test B.e t
 have v k:=(g k).ok (o k)
 have c k:=(K.play_hom (F.torch) (w k)).trans (Deck.spin_congr B.depth (v k) (o k) (g k)).symm
 rw [HX.Obj.Iso.hom_mul,HX.Obj.Iso.hom_mul,c,c,
  K.fueled.shift_seat_of_free vol_volExtra (.const hb) (.const ..),
  K.seat_eq,K.seat_eq,
  ← K.spin_mul (z.hitch_ok ..) (v _), ← K.spin_mul (v _) (z.hitch_ok ..),
  ← K.spin_mul ((z.hitch_ok ..).mul (v _)) (z.hitch_ok ..),
  ← K.spin_mul ((v _).mul (z.hitch_ok ..)) (z.hitch_ok ..),
  slide_groove (F.torch) p h le]
end Assembly.Cab.Boiler
end OAI.NumberTheory.RankCircuits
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
open Filter NumberField
theorem single
   (P:Setup F S) [Laws P] [Gaussian P]
   (ι:K →+* F) (g:ℝ) (hg:10≤ g):
   ∀ᶠ v in atTop,
    ∀ (b:Band),b.b≤ 2*b.a→ ∃ x:Batch P K,Sealed ι b 1 (v+g+1) x∧
     HR.vol K v- b.ell- 5* ((Module.finrank ℚ K:ℕ):ℝ)* exp (-g)≤ x.e∧
     x.h≤ b.feeG v+ 100/ b.a* exp (-g):=by
 obtain ⟨B,_,coupon⟩:=Gaussian.coupon (P:=P) ι
 filter_upwards [eventually_ge_atTop (B+g)] with v hv b hb
 let L:=Fin (HR.spanN g)
 have:Nonempty L:=⟨⟨0,HR.spanN_pos g⟩⟩
 obtain ⟨s,alphabet,use⟩:=coupon (L:=L) (fun _:Unit=> b) (fun _=> v)
   (fun _ _=> g) (fun _=> hb) (fun _ _=> hg) (fun _ _=> rfl)
   (fun _ _=> by simp [L]) (fun _ _=> hv)
 let z:Unit→ L→ Unit→ 𝓞 K:=fun _ _ _=> 0
 obtain ⟨d,r⟩:=use z
 clear coupon use
 let X (a:Coupon.Symbols s Unit) (i:L):=Coupon.reading z () i a
 have xval a i:X a i= (a.2 ()).val i:=zero_add _
 let x:Batch.On P K L:=⟨_,d,X,by
   intro a b e
   refine Prod.ext (Subsingleton.elim ..) (funext fun _=> Subtype.ext (funext fun i=> ?_))
   simpa only [xval] using congrFun e i⟩
 refine ⟨x.batch,⟨fun i=> PowerTag.one_iff.mpr (r.tag () i),?_⟩,?_,?_⟩
 · intro a i σ
   change |har σ (X a i)| ≤ _
   rw [xval]
   exact ((alphabet ()).bound (a.2 ()).property σ i).trans (by
    rw [exp_add (v+ g) 1,le_div_iff₀ (by norm_num:(0:ℝ)< 2)]
    exact mul_le_mul_of_nonneg_left (show (2:ℝ)≤ exp 1 by
     linarith only [add_one_le_exp (1:ℝ)]) (exp_pos (v+g)).le)
 · apply le_of_mul_le_mul_left _ (lane_pos L)
   rw [lanes_e]
   change _≤ d.e
   rw [r.e]
   have size:=(alphabet ()).size
   simp [Embeddings.card] at size ⊢
   nlinarith [size]
 · apply le_of_mul_le_mul_left _ (lane_pos L)
   rw [lanes_h]
   have h:=r.liquid 1 (by norm_num) (fun _=> id) (fun _ _ _=> ⟨fun _=> 0,by simp [z,(exp_pos _).le]⟩)
   apply ((d.ht_le _).trans h).trans
   simp [Config.rangeLog,Embeddings.card,wt,inv_mul_cancel_left₀ (deg_cast_pos K).ne']
namespace Wing
theorem low_cost (t:Wing) (x:Batch P K) {v g:ℝ}
  (e:HR.vol K v- t.b.ell- 5* ((Module.finrank ℚ K:ℕ):ℝ)* exp (-g)≤ x.e)
  (h:x.h≤ t.b.feeG v+ 100/ t.b.a* exp (-g)):
  t.low.cost x≤ t.a* t.b.target K+ 210* exp (-g):=by
 rw [Band.feeG_eq _ K] at h
 generalize HR.vol K v- t.b.ell= V at*
 rw [cost,low_q,Wing.h,Wing.e]
 change t.a* x.h/ (1:ℕ)- t.p* (x.e/ (((Module.finrank ℚ K:ℕ):ℝ)* (1:ℕ)))≤ _
 simp only [Nat.cast_one,mul_one,div_one]
 have e₂:V/((Module.finrank ℚ K:ℕ):ℝ)≤ x.e/((Module.finrank ℚ K:ℕ):ℝ)+ 5* exp (-g):=by
  rw [div_le_iff₀ (deg_cast_pos K),add_mul,div_mul_cancel₀ _ (deg_cast_pos K).ne']
  linarith only [e]
 have h₂:t.a* x.h≤ t.a* t.b.target K+ t.p* (V/((Module.finrank ℚ K:ℕ):ℝ))+ 200* exp (-g):=by
  apply (mul_le_mul_of_nonneg_left h t.scale.freq.le).trans
  have u:t.a* (100/ t.b.a* exp (-g))≤ 200* exp (-g):=by
   have a:t.a/ t.b.a≤ 2:=(div_le_iff₀ t.b.pos).mpr (by linarith only [(span t).2.1])
   calc
    _= t.a/ t.b.a* (100* exp (-g)):=by ring
    _≤ 2* (100* exp (-g)):=mul_le_mul_of_nonneg_right a (by positivity)
    _= _:=by ring
  unfold wt p
  simp only [div_eq_mul_inv] at u ⊢
  linarith only [u]
 have u:t.p* (5* exp (-g))≤ 10* exp (-g):=by
  linarith only [mul_le_mul_of_nonneg_right (price t).2.1 (exp_pos (-g)).le]
 linarith only [mul_le_mul_of_nonneg_left e₂ (price t).1.le,h₂,u]
theorem low_deficit (t:Wing) (x:Batch P K) {v g:ℝ}
  (e:HR.vol K v- t.b.ell- 5* ((Module.finrank ℚ K:ℕ):ℝ)* exp (-g)≤ x.e)
  (p:10≤ g):
  t.low.deficit (v+g+1) x≤ g+ 2:=by
 simp only [deficit,fuel,Wing.e,low,Nat.cast_one,one_mul,mul_one,div_one]
 unfold HR.vol at e
 have c:5* exp (-g)≤ 1:=by
  rw [exp_neg, ← div_eq_mul_inv,div_le_iff₀ (exp_pos g)]
  linarith only [p,add_one_le_exp g]
 have bound:v- rdLog K/ 2- 1≤ (t.b.ell+ x.e)/ (Module.finrank ℚ K:ℝ):=by
  rw [le_div_iff₀ (deg_cast_pos K)]
  linarith only [e,mul_le_mul_of_nonneg_left c (deg_cast_pos K).le,
   mul_nonneg (deg_cast_pos K).le gaussian.1]
 rw [add_div] at bound
 linarith only [bound]
theorem seed (P:Setup F S) [Laws P] [Gaussian P]
  (ι:K →+* F) (g:ℝ) (hg:10≤ g):
  ∀ᶠ w in atTop, ∀ t:Wing, ∃ x:Batch P K,
   t.low.Fly ι w x∧
   t.low.cost x≤ t.a* t.b.target K+ 210* exp (-g)∧
   t.low.deficit w x≤ g+ 2:=by
 have large:Tendsto (fun w=> w- (g+1)) atTop atTop:=
  tendsto_atTop_add_const_right _ _ tendsto_id
 filter_upwards [large.eventually (single P ι g hg)] with w h t
 obtain ⟨x,s,e,d⟩:=h t.b t.ratio
 rw [show w= (w- (g+1))+ g+ 1 by ring]
 refine ⟨x,?_,t.low_cost x e d,t.low_deficit x e hg⟩
 rwa [Fly,low_high]
end Wing
namespace Kite
variable (k:Kite)
def starting (K:Type) [Field K] [NumberField K]:=
 (k.base.p+ 16*k.r)* (rdLog K/2)+ 10* k.base.p* log (3/k.base.p)
theorem starting_nonneg:0≤ k.starting K:=by
 unfold starting
 have p:=(Protocols.price k.base).1
 have l:1≤ 3/ k.base.p:=(le_div_iff₀ p).mpr (by linarith only [k.price])
 exact add_nonneg (mul_nonneg (add_nonneg p.le (mul_nonneg (by norm_num) k.small.1.le))
  (div_nonneg (rdLog_nonneg K) (by norm_num)))
  (mul_nonneg (mul_nonneg (by norm_num) p.le) (log_nonneg l))
theorem low (P:Setup F S) [Laws P] [Gaussian P] (ι:K →+* F):
  ∀ᶠ w in atTop, ∀ v∈ Set.Icc (0:ℝ) 2, ∃ l∈ (k.wing v).low.lot P ι w,
   l.x≤ k.starting K∧ l.d≤ 12* log (3/k.base.p):=by
 have hp:=(Protocols.price k.base).1
 have lb:3≤ 3/k.base.p:=(le_div_iff₀ hp).mpr (by linarith only [k.price])
 have pos:0< 3/k.base.p:=div_pos (by norm_num) hp
 have u:1≤ log (3/k.base.p):=by
  rw [← exp_le_exp,exp_log pos]
  linarith only [Real.exp_one_lt_d9,lb]
 filter_upwards [Wing.seed P ι (10* log (3/k.base.p)) (by nlinarith)] with w h v hv
 obtain ⟨x,f,c,d⟩:=h (k.wing v)
 refine ⟨_,⟨x,f,rfl⟩,c.trans ?_,d.trans (by nlinarith [u])⟩
 obtain ⟨lo,hi⟩:=k.bounds hv
 have e:210* exp (-(10* log (3/k.base.p)))≤ k.base.p:=by
  rw [exp_neg, ← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  have power:exp (10* log (3/k.base.p))= (3/k.base.p)^10:=by
   simpa only [Nat.cast_ofNat,exp_log pos] using Real.exp_nat_mul (log (3/k.base.p)) 10
  rw [power]
  calc
   _≤ 3* (3:ℝ)^9:=by norm_num
   _≤ 3* (3/k.base.p)^9:=mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by norm_num) lb _) (by norm_num)
   _= _:=by
    rw [pow_succ (3/k.base.p) 9,mul_left_comm k.base.p,mul_div_cancel₀ _ hp.ne',mul_comm 3]
 apply (add_le_add ((k.wing v).target hp k.price lo) e).trans
 have p:(k.wing v).p≤ 2*k.base.p:=by linarith only [hi,k.small.2,hp]
 unfold starting
 linarith only [mul_le_mul_of_nonneg_right hi (rdLog_nonneg K),
  mul_le_mul_of_nonneg_right p (zero_le_one.trans u),mul_le_mul_of_nonneg_left u hp.le,hp]
end Kite
end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Ballet
open NSA ScaleSeq Growth HX Square Assembly Pas Sticky St
open Prism (lane)
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {κH:HX.Sig G} {H:HX G κH} {t:Roof G} {w:Curve C H t}
 {V:C.Obj} {V' :HPrime→ H.Obj} {a:w.Bundle V V'}
variable {d:Recipe} {q:Strip} {ε:(NSA.fixed ℝ)}
variable {p:Play d q ε V} {z:G.R} {m K:ℝ}
open Arena
set_option synthInstance.maxSize 2048 in
lemma ui_stretch {A:Arena G} {V:A.Obj} {X Y:V.Pt} {a:G.R}
   (p:0≤ a) (b:a≤ 1) (nz:OAI.NumberTheory.RankCircuits.Growth.Grow (2) (1) (a)) (h:(X.seg Y a).UI X):Y.UI X:=by
 have huge {r:G.R} (ri:Much 2 1 r):Much 2 1 (a*r):=by
   intro e
   apply ri
   have t:=nz.mul (Grow.refl r)
   rw [one_mul] at t
   exact t.trans e
 have pull {x y:G.R} (e:x^2= a^2*y^2) (m:Much 2 x 1):Much 2 y 1:=by
   intro k
   apply m
   have t:Grow 2 1 (x^2):=by
    rw [e, ← mul_pow]
    have n:=(nz.mul k).pow 2
    rwa [one_mul,one_pow] at n
   rw [sq] at t
   exact t.trans (by simpa only [one_mul] using m.grow.mul (Grow.refl x))
 let j:=X.joint Y
 constructor
 · intro r rn ri
   apply pull _ (h.pos (mul_nonneg p rn) (huge ri))
   apply j.stat_eq (j.stat_tail (-(a*r)) (j.rep_seg a j.rep_X j.rep_Y) j.rep_X)
    (j.stat_mul (a^2) (j.stat_tail (-r) j.rep_Y j.rep_X))
   apply j.of_all
   intro x y
   simp only [max_eq_left p,min_eq_left b]
   rw [← mul_pow,mul_max_of_nonneg _ _ p,mul_zero]
   congr 2
   ring
 · intro r rn ri
   apply pull _ (h.neg (mul_nonneg p rn) (huge ri))
   apply j.stat_eq (j.stat_tail (-(a*r)) j.rep_X (j.rep_seg a j.rep_X j.rep_Y))
    (j.stat_mul (a^2) (j.stat_tail (-r) j.rep_X j.rep_Y))
   apply j.of_all
   intro x y
   simp only [max_eq_left p,min_eq_left b]
   rw [← mul_pow,mul_max_of_nonneg _ _ p,mul_zero]
   congr 2
   ring
namespace Fit
variable (hp:Fit p z K)
include hp
set_option synthInstance.maxSize 2048 in
lemma Y_zero:p.Y 0= p.y.base:=hp.turn_zero p.live_y
set_option synthInstance.maxSize 2048 in
lemma ui_sign {s} (sign:IsSign s):(p.Y (std s)).unitPt.UI (p.Y 0).unitPt:=by
 have one {X Y:V.unitView.Pt}
   (h: ∀ c,0< c→ Capped (X.tail Y (G.ofReal (-(q.δ d*c)))) (q.δ d* (K/(1+c)^2))):
   X.UITail Y:=by
  intro r rn ri
  refine tiny_of_le_real (fun e ep=> ?_)
  let c:=q.δ d* K/ e
  have pos:0< c:=div_pos (mul_pos (q.δ_pos d) hp.pos) ep
  have less:q.δ d* (K/(1+c)^2)< e:=by
   rw [← mul_div_assoc,div_lt_iff₀ (by positivity), ← mul_div_cancel₀ (q.δ d* K) ep.ne']
   exact mul_lt_mul_of_pos_left (show c< (1+c)^2 by nlinarith) ep
  rw [abs_of_nonneg (X.tail_nonneg ..)]
  refine (X.tail_mono Y X Y le_rfl le_rfl
   (show-r≤ G.ofReal (-(q.δ d*c)) by
    rw [cast_neg,neg_le_neg_iff]
    have t:=Grow.trans_much (HasSt.ofReal G (q.δ d*c)).bdd ri
    exact (le_abs_self _).trans (t.abs_lt.le.trans (abs_of_nonneg rn).le))).trans ?_
  by_contra! he
  exact less.not_ge (((h c pos).down (AlmostLE.of_le he.le)).back (.of_up _))
 exact ⟨one (fun c cp=> (hp.angle.tail s c sign cp).1),
  one (fun c cp=> (hp.angle.tail s c sign cp).2)⟩
set_option synthInstance.maxSize 2048 in
lemma line_seg (u a:ℝ) (lo:0≤ a) (hi:a≤ 1):
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (((p.Y 0).unitPt.seg (p.Y (std u)).unitPt (G.ofReal a)).d
   (p.Y (std (a*u))).unitPt) (1):=by
 have l:0≤ G.ofReal a:=by rw [← cast_zero G,cast_le]; exact lo
 have h:G.ofReal a≤ 1:=by rw [← cast_one G,cast_le]; exact hi
 have cat:=(p.Y 0).unitPt.d_seg_sq (p.Y (std u)).unitPt (p.Y (std (a*u))).unitPt l h
 obtain ⟨A,-,-,line⟩:=hp.line_st
 have v:=HasSt.ofReal G a
 have w:=HasSt.one.sub v
 have x:=w.mul ((line HasSt.zero (HasSt.of_std (a*u))).pow 2)
 have y:=v.mul ((line (HasSt.of_std u) (HasSt.of_std (a*u))).pow 2)
 have z:=(v.mul w).mul ((line HasSt.zero (HasSt.of_std u)).pow 2)
 have e:=(x.add y).sub z
 have s:(1-a)*(A*q.δ d*|0-a*u|)^2+ a*(A*q.δ d*|u-a*u|)^2-
   a*(1-a)*(A*q.δ d*|0-u|)^2= 0:=by
  simp only [mul_pow,sq_abs]; ring
 rw [s,HasSt,EmbedStd.zero] at e
 unfold OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq at e
 rw [sub_zero] at e
 intro g
 apply e
 have t:=g.pow 2
 rw [one_pow] at t
 exact t.trans (Grow.of_abs_le (by rw [abs_of_nonneg (sq_nonneg _)]; exact cat.trans (le_abs_self _)))
set_option synthInstance.maxSize 2048 in
lemma ui_line (u:ℝ):(p.Y (std u)).unitPt.UI p.y.base.unitPt:=by
 rw [← hp.Y_zero]
 obtain ⟨s,sign,e⟩: ∃ s,IsSign s∧ |u| * s=u:=by
   rcases le_total 0 u with l|l
   · exact ⟨1,Or.inl rfl,by rw [mul_one,abs_of_nonneg l]⟩
   · exact ⟨-1,Or.inr rfl,by rw [abs_of_nonpos l]; ring⟩
 rcases le_total |u| 1 with l|l
 · have d:=hp.line_seg s |u| (abs_nonneg _) l
   rw [e] at d
   refine (Pt.UI.of_tiny d).symm.trans ?_
   simpa using (Pt.UI.refl (p.Y 0).unitPt).seg (hp.ui_sign sign) (G.ofReal |u|)
 · have p:=inv_pos.mpr (zero_lt_one.trans_le l)
   have b: |u|⁻¹≤ 1:=inv_le_one_of_one_le₀ l
   have d:=hp.line_seg u |u|⁻¹ p.le b
   have eq: |u|⁻¹* u= s:=by
     calc
      _= |u|⁻¹* (|u| * s):=congrArg (|u|⁻¹* ·) e.symm
      _= s:=inv_mul_cancel_left₀ (zero_lt_one.trans_le l).ne' s
   rw [eq] at d
   refine ui_stretch ?_ ?_ ?_ ((Pt.UI.of_tiny d).trans (hp.ui_sign sign))
   · rw [← cast_zero G,cast_le]; exact p.le
   · rw [← cast_one G,cast_le]; exact b
   · exact (St.estimates G _).2.resolve_left
      (ne_of_gt (by rw [← cast_zero G,cast_lt]; exact p))
set_option synthInstance.maxSize 2048 in
lemma line_tiny {u u₀} (hu:HasSt u u₀):OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) ((p.Y u).nd (p.Y (std u₀))) (1):=by
 obtain ⟨A,-,-,line⟩:=hp.line_st
 have e:=line hu (HasSt.of_std u₀)
 rw [sub_self,abs_zero,mul_zero,HasSt,EmbedStd.zero] at e
 unfold OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq at e
 rwa [sub_zero] at e
end Fit
end OAI.NumberTheory.RankCircuits.Ballet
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
variable {K α:Type} [Field K] [Finite α] [Nonempty α] {v:K →+* L} {W:World S v α}
 {z w:Sig S L α}
namespace World
variable {F:Frame S} {U V:Set F.M} {s:Gates F} {f:Fence F}
 {x y:ℝ}
def BandAt (W:World S v α) (x:ℝ) (F:Frame S) (U:Set F.M) (a:W.A x):=
 ∀ s:Gates F,U⊆ region s→
  ∃ z,W.Eval x z∧ W.val x z= a∧ W.Keeps z x s
def band (W:World S v α) (x:ℝ) (F:Frame S) (U:Set F.M):Submodule L (W.A x):={
 carrier:={a | W.BandAt x F U a}
 zero_mem' :=fun _ _=> ⟨0,W.eval_zero x,W.val_zero x,W.keeps_zero _ _⟩
,add_mem' :=by
  intro a b ha hb s h
  obtain ⟨z,hz,rfl,gz⟩:=ha s h
  obtain ⟨w,hw,rfl,gw⟩:=hb s h
  exact ⟨z+w,hz.add hw,hz.val_add hw,gz.add gw⟩
 smul_mem' :=by
  intro r a ha s h
  obtain ⟨z,hz,rfl,g⟩:=ha s h
  exact ⟨_,hz.smul r,hz.val_smul r,g.smul r⟩ }
lemma wrong_zero (p:Path U s) (sub:U⊆ f.side) (hz:W.Eval x z)
   (h:W.Guard z (insert f.flip s)):W.val x z= 0:=by
 apply h.zero hz
 · rcases p.dichotomy with h0|ha
   · exact ⟨_,Finset.mem_insert_self ..,neg_neg_of_pos (f.zero_mem.mp (sub h0))⟩
   · exact ha.insert _
 · rw [region_insert,p.eq]
   exact ((fence_disjoint f).mono_left sub).inter_eq
lemma Keeps.band (h:W.Keeps z y s) (p:Path U s) (hz:W.Eval x z):
  W.val x z∈ W.band x F U:=by
 intro t ht
 suffices ∃ w,W.Eval x w∧ W.val x w= W.val x z∧ W.Keeps w y s∧ W.Keeps w x t from
  let ⟨w,hw,e,_,g⟩:=this
  ⟨w,hw,e,g⟩
 induction t using Finset.induction_on with
 | empty=> exact ⟨z,hz,rfl,h,W.keeps_empty z _⟩
 | @insert f t _ ih=>
  rw [region_insert,subset_inter_iff] at ht
  obtain ⟨w,⟨a,ha⟩,e,h₁,h₂⟩:=ih ht.1
  obtain ⟨T,g₁,c₁⟩:=h₁.capture
  obtain ⟨V,g₂,c₂⟩:=h₂.capture
  have hc:=Finset.mem_insert_self (axis F x a) (T∪V)
  obtain ⟨l,r,b⟩:=split ((tapped_union.mpr ⟨g₁,g₂⟩).with_axis ha) hc f
  obtain ⟨lr,ll⟩:=tapped_union.mp (tapped_insert.mp b.left).2
  have rr:=(tapped_union.mp (tapped_insert.mp b.right).2).1
  have zero:=wrong_zero p ht.2 (b.right.on_axis hc).eval ((c₁ rr).guard.insert b.right_steep)
  exact ⟨l,(b.left.on_axis hc).eval,
    by rw [← e, ← b.add hc,zero,add_zero],c₁ lr,(c₂ ll).insert b.left_steep⟩
lemma band_rep {a:W.A x} (ha:a∈ W.band x F U) (p:Path U s):
  ∃ z,W.Eval x z∧ W.val x z= a∧ W.Keeps z x s:=
 ha _ (by rw [p.eq])
lemma band_all (a:W.A x):a∈ W.band x F univ:=
 let ⟨z,hz,he⟩:=W.exists_eval x a
 he ▸ (W.keeps_empty z x).band .start hz
lemma band_empty {a:W.A x} (ha:a∈ W.band x F ∅):a= 0:=by
 obtain ⟨s,p⟩:=path (IsCell.empty (E:=F.M))
 obtain ⟨z,hz,rfl,g⟩:=band_rep ha p
 exact g.guard.zero hz (p.dichotomy.resolve_left (by simp)) p.eq
lemma band_split (h:IsCut U f.u f.b) {a:W.A x} (ha:a∈ W.band x F U):
  ∃ b∈ W.band x F (U∩ f.side), ∃ c∈ W.band x F (U∩ f.flip.side),b+c= a:=by
 obtain ⟨s,p⟩:=path h.cell
 obtain ⟨z,⟨b,hb⟩,rfl,g⟩:=band_rep ha p
 obtain ⟨T,tap,cap⟩:=g.capture
 have hc:=Finset.mem_insert_self (axis F x b) T
 obtain ⟨l,r,b⟩:=split (tap.with_axis hb) hc f
 exact ⟨_,
  ((cap (tapped_insert.mp b.left).2).insert b.left_steep).band (p.cut f h)
   (b.left.on_axis hc).eval,_,
  ((cap (tapped_insert.mp b.right).2).insert b.right_steep).band (p.cut _ h.flip)
   (b.right.on_axis hc).eval,
  b.add hc⟩
lemma Keeps.prepare (h:W.Keeps z x s) (hz:W.Eval x z) (f:Fence F):
  ∃ w,W.Eval x w∧ W.val x w= W.val x z∧ W.Keeps w x s∧ W.Contact w x f:=by
 obtain ⟨T,tap,cap⟩:=h.capture
 obtain ⟨a,ha⟩:=hz
 have hc:=Finset.mem_insert_self (axis F x a) T
 obtain ⟨b,w,h⟩:=substitute (tap.with_axis ha) hc f
 obtain ⟨h₁,h₂⟩:=tapped_insert.mp h.tapped
 exact ⟨w,(h₂.on_axis hc).eval,h.val hc,cap (tapped_insert.mp h₂).2,b,h₁⟩
lemma band_disjoint (h:IsCut U f.u f.b) (hf:0≤ f.b) {a:W.A x}
  (hl:a∈ W.band x F (U∩ f.side)) (hr:a∈ W.band x F (U∩ f.flip.side)):
  a= 0:=by
 obtain ⟨s,p⟩:=path h.cell
 obtain ⟨l,el,rfl,gl⟩:=band_rep hl (p.cut _ h)
 obtain ⟨w,ew,eq,gw⟩:=band_rep hr (p.cut _ h.flip)
 obtain ⟨r,er,eq',gr,warm⟩:=gw.prepare ew f
 obtain ⟨sl,kl⟩:=keeps_insert.mp gl
 obtain ⟨sr,kr⟩:=keeps_insert.mp gr
 have high:=(el.sub er).zero_iff.mp (by rw [el.val_sub er,eq',eq,sub_self])
 obtain ⟨b,hb⟩:=sl.contact.sub warm
 obtain ⟨T,tap,cap⟩:=(kl.sub kr).capture
 apply norm_le_zero_iff.mp
 refine exp_test le_rfl fun a _=> ?_
 have hc:=Finset.mem_insert_self (axis F x a) (insert (spare f x b) T)
 obtain ⟨l',r',branch,e⟩:=split_exact ((tap.insert hb).with_axis (high a)) hc hf
  (.inl ⟨b,Finset.mem_insert_of_mem (Finset.mem_insert_self ..)⟩)
 have ee:l-l'= r+r' :=by rw [sub_eq_iff_eq_add, ← sub_add_cancel l r,e]; abel
 have kl' :=(cap (tapped_insert.mp (tapped_insert.mp branch.left).2).2).insert branch.left_steep
 have steep:W.Steep (l-l') x f.flip:=by rw [ee]; exact sr.add branch.right_steep
 have ht:=branch.left.on_axis hc
 have zero:=wrong_zero (p.cut f h) inter_subset_right (el.sub ht.eval)
  ((gl.sub kl').guard.insert steep)
 rw [el.val_sub ht.eval,sub_eq_zero] at zero
 exact zero.symm ▸ ht.norm_le
lemma grains (W:World S v α) (x) (F:Frame S):Grains (W.band x F) where
 all:=band_all
 hit_empty:=band_empty
 mono:=fun _ _ le _ ha s hs=> ha s (le.trans hs)
 split {U u b} h:=fun {_}=> band_split (f:=⟨u,b,h.dir⟩) h
 disj {U u b} h a hl hr:=by
  let f:Fence F:=⟨u,b,h.dir⟩
  rcases le_total 0 f.b with hb|hb
  · exact band_disjoint (f:=f) h hb hl hr
  · exact band_disjoint (f:=f.flip) h.flip (neg_nonneg.mpr hb) hr
     (by rw [Fence.flip_flip]; exact hl)
def e (W:World S v α) (x) (F:Frame S) (U):=(W.grains x F).e U
end World
end OAI.NumberTheory.RankCircuits.Virtual
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth ScaleSeq Square Igneous Freeze HX Pas
namespace Pas
set_option synthInstance.maxSize 2048 in
inductive Gear
 | direct
 | rollers
namespace Gear
set_option synthInstance.maxSize 2048 in
def stride:Gear→ (NSA.fixed ℤ)
 | .direct=> 1
 | .rollers=> drive
set_option synthInstance.maxSize 2048 in
def radius:Gear→ (NSA.fixed ℝ)
 | .direct=> shearBase
 | .rollers=> pencilWidth
set_option synthInstance.maxSize 2048 in
def Fits (g:Gear) (n:(NSA.fixed ℤ)):Prop:=
 OAI.NumberTheory.RankCircuits.Growth.Grow (pasFuel) ((n:(NSA.fixed ℝ))) (g.radius)
variable {g:Gear} {n n' :(NSA.fixed ℤ)}
set_option synthInstance.maxSize 2048 in
lemma Fits.add (h:g.Fits n) (h' :g.Fits n'):g.Fits (n+n'):=by
 rw [Fits,hintCast_add]
 exact Growth.Grow.add h h'
set_option synthInstance.maxSize 2048 in
lemma Fits.mul (h:g.Fits n) (h' :OAI.NumberTheory.RankCircuits.Growth.Grow (pasFuel) ((n':(NSA.fixed ℝ))) (1)):g.Fits (n'*n):=by
 rw [Fits,hintCast_mul]
 simpa only [one_mul] using Growth.Grow.mul h' h
set_option synthInstance.maxSize 2048 in
lemma Fits.neg (h:g.Fits n):g.Fits (-n):=by
 rw [Fits,hintCast_neg]
 exact Growth.Grow.trans (Growth.Grow.of_abs_le (abs_neg _).le) h
set_option synthInstance.maxSize 2048 in
lemma Fits.of_extra (h:OAI.NumberTheory.RankCircuits.Growth.Grow (pasFuel) ((n:(NSA.fixed ℝ))) (volExtra)):g.Fits n:=by
 have t:=Growth.Grow.trans h vol_volExtra
 cases g
 · exact t.trans Pas.K.sh
 · exact t
set_option synthInstance.maxSize 2048 in
lemma Fits.raw (h:g.Fits n):OAI.NumberTheory.RankCircuits.Growth.Grow (pasFuel) ((n:(NSA.fixed ℝ))) (shearBase):=by
 cases g
 · exact h
 · exact Growth.Grow.trans h Pas.K.sh
end Gear
end Pas
namespace Assembly.Cab
private abbrev Gear:=Pas.Gear
variable [PlaceAPI] {z:Archive} {p:HPrime}
variable {X:z.main.H.Obj} (F:Cab z) (K:Deck z p X)
set_option synthInstance.maxSize 2048 in
abbrev axle (i:Fin 12):=F.air.long (std i)
set_option synthInstance.maxSize 2048 in
abbrev keys:=F.air.wing (std 8) volExtra_dvd
set_option synthInstance.maxSize 2048 in
lemma axle_orth {i i'} (h:i≠ i'):hpOrth (F.axle i) (F.axle i'):=
 F.air.orth_wing (fun e=> h (std_injective e))
set_option synthInstance.maxSize 2048 in
lemma keys_axle {i} (hi:i< 8):hpOrth F.keys (F.axle i):=
 F.air.orth_wing (fun e=> hi.ne (std_injective e.symm))
set_option synthInstance.maxSize 2048 in
structure Ribbon (g:Gear) (k:Steps z):Prop where
 fit i:g.Fits (k i)
 axle_free {i}:i< 8→ hpFree (F.axle i) k
 tank:hpFree F.air.tank k
set_option synthInstance.maxSize 2048 in
def ride (g:Gear) (j:ℤ) (i:Fin 12) (k:Steps z):X.Aut:=
 match g with
 | .direct=> (K.retag (std j)).gun F.torch k
 | .rollers=> K.helm.move ((K.retag (std j)).gun F.torch) (F.axle i) k
set_option synthInstance.maxSize 2048 in
def cog (g:Gear) (j:ℤ) (i:Fin 12) (k:Steps z):X.Aut:=
 match g with
 | .direct=> 1
 | .rollers=> K.helm.wheel ((K.retag (std j)).gun F.torch) (F.axle i) k
variable {F} {g:Gear} {k l:Steps z} {i i' :Fin 12}
section
open NSA.Pin21
variable {S:NSA.Obj.{0}}
open NSA.ShelfModel
private lemma a84 (k l:Arr S (fixed ℤ)) (i:S):(k+l) i=k i+l i:=by
 obtain ⟨j,V,c⟩:=exists_rep_hy S
 obtain ⟨r,U,d⟩:=(rep_arr c (rep_std _ ℤ)).exists_rep k
 obtain ⟨a,W,e⟩:=(rep_arr (c.reidx r) (rep_std _ ℤ)).exists_rep l
 have u:=(c.reidx r).reidx a
 obtain ⟨b,I,h⟩:=u.exists_rep i
 have v:=u.reidx b
 have x:=(d.reidx a).reidx b
 have y:=e.reidx b
 exact (rep_ieval v (rep_std _ ℤ) (rep_arrLift v (fun m n:ℤ=>m+n) x y) h).unique
  (NSA.pa (rep_ieval v (rep_std _ ℤ) x h) (rep_ieval v (rep_std _ ℤ) y h))
private lemma s84 (b:fixed ℤ) (k:Arr S (fixed ℤ)) (i:S):(b•k) i=b*k i:=by
 obtain ⟨j,V,B,c,m⟩:=pair_rep_hy S b
 obtain ⟨r,U,d⟩:=(rep_arr c (rep_std _ ℤ)).exists_rep k
 obtain ⟨a,I,e⟩:=(c.reidx r).exists_rep i
 have v:=(c.reidx r).reidx a
 have x:=(m.reidx r).reidx a
 have y:=d.reidx a
 exact (rep_ieval v (rep_std _ ℤ)
  (rep_arrLift v (fun m n:ℤ=>m*n) (rep_iconst v (rep_std _ ℤ) x) y) e).unique
   (NSA.pm x (rep_ieval v (rep_std _ ℤ) y e))
private lemma nonempty84 {n:Hy ℕ} (p:0<n):Nonempty (HFin n):=by
 revert p
 refine (ask (ad start n) _).use ?_
 rintro ⟨_,n⟩ p
 exact ⟨⟨0,p⟩⟩
private lemma node84 {m:fixed ℕ} (x:HP S (HFin m)) (n:HFin m) (i:S):
  hpNode x (hpPut x i n)= (hval n:fixed ℤ):=by
 refine (ask (ad (ad (ad (ad (ad start S) m) x) n) i) _).use ?_
 rintro ⟨⟨⟨⟨⟨_,S⟩,m⟩,x⟩,n⟩,i⟩
 change ((x.get (x.put i n)).val:ℤ)=n.val
 rw [x.get_put]
private lemma z84 (S:NSA.Obj.{0}):iconst S (0:fixed ℤ)=0:=by
 refine (ask (ad start S) _).use ?_
 rintro ⟨_,S⟩
 rfl
private lemma vl84 {m:fixed ℕ} (n:HFin m):hval n< m:=by
 refine (ask (ad (ad start m) n) _).use ?_
 rintro ⟨⟨_,m⟩,n⟩
 exact n.isLt
private lemma one84 {m:fixed ℕ} (p:0< m):1≤(m:fixed ℝ):=by
 revert p
 refine (ask (ad start m) _).use ?_
 rintro ⟨_,m⟩ p
 exact_mod_cast (show 1≤ m from p)
end
namespace Ribbon
set_option synthInstance.maxSize 2048 in
lemma ready (h:F.Ribbon .rollers k) (hi:i< 8):Ready (F.axle i) k:=
 ⟨vol_volLong,h.fit,h.axle_free hi⟩
set_option synthInstance.maxSize 2048 in
lemma stride (h:F.Ribbon g k):LoadsRaw (g.stride• k):=by
 cases g
 · rw [Pas.Gear.stride,one_smul]; exact h.fit
 · exact (show Loads k from h.fit).driven
set_option synthInstance.maxSize 2048 in
lemma const {b} (h:g.Fits b):F.Ribbon g (iconst _ b):=
 ⟨fun i=> by rw [iconst_apply]; exact h,fun _=> .const ..,.const ..⟩
set_option synthInstance.maxSize 2048 in
lemma node:F.Ribbon g (hpNode F.keys):=by
 refine ⟨?_,fun hi=> (F.keys_axle hi).symm.node,(F.air.orth_tank_wing ..).node⟩
 cases g
 · exact (vol_volExtra.node F.keys).raw
 · exact vol_volExtra.node F.keys
set_option synthInstance.maxSize 2048 in
lemma add (h:F.Ribbon g k) (h' :F.Ribbon g l):F.Ribbon g (k+l):=
 ⟨fun i=> by rw [a84 k l i]
             exact (h.fit i).add (h'.fit i),
  fun hi=> (h.axle_free hi).add (h'.axle_free hi),h.tank.add h'.tank⟩
set_option synthInstance.maxSize 2048 in
lemma smul (h:F.Ribbon g k) {b:(NSA.fixed ℤ)} (hb:OAI.NumberTheory.RankCircuits.Growth.Grow (pasFuel) ((b:(NSA.fixed ℝ))) (1)):
  F.Ribbon g (b• k):=by
 refine ⟨fun i=> ?_,fun hi=> (h.axle_free hi).smul _,h.tank.smul _⟩
 rw [s84 b k i]
 exact (h.fit _).mul hb
end Ribbon
set_option synthInstance.maxSize 2048 in
lemma tag_amity (j j' :ℤ):(Deck.gun F.torch (K.retag (std j))).Amity (Deck.gun F.torch (K.retag (std j'))):=fun _ _ _ _=> K.gun_comm ..
set_option synthInstance.maxSize 2048 in
lemma Ribbon.ride_comm (h:F.Ribbon g k) (h' :F.Ribbon g l) (hi:i< 8) (hi' :i'< 8)
   {j j'} (e:j=j'∨ i≠i'):Commute (F.ride K g j i k) (F.ride K g j' i' l):=by
 cases g
 · exact K.gun_comm ..
 by_cases q:i=i'
 · subst i'
   have s:=e.resolve_right (not_not.mpr rfl)
   subst j'
   exact (K.retag_tuned ..).move_comm_self (h.ready hi) (h'.ready hi)
 exact (K.retag_tuned ..).move_comm (K.retag_tuned ..) (tag_amity K j j')
   (h.ready hi) (h'.ready hi') (F.axle_orth q) (h'.axle_free hi) (h.axle_free hi')
set_option synthInstance.maxSize 2048 in
lemma ride_zero (F:Cab z) (g j i):F.ride K g j i 0= 1:=by
 cases g
 · exact ((K.retag _).trio _).gun_zero
 · have t:=(K.retag (std j)).trio F.torch
   rw [K.retag_helm] at t
   exact t.move_zero _
set_option synthInstance.maxSize 2048 in
lemma Ribbon.cog_mul (h:F.Ribbon g k) (j) (hi:i< 8):
   F.cog K g j i k* (Deck.gun F.torch (K.retag (std j))) (g.stride• k)= F.ride K g j i k:=by
 cases g
 · rw [Pas.Gear.stride,one_smul,cog,one_mul]; rfl
 · exact ((K.retag_tuned ..).move_rev (h.ready hi)).symm
set_option synthInstance.maxSize 2048 in
lemma Ribbon.cross (h:F.Ribbon g k) (h' :F.Ribbon g l) (j) (hi:i< 8) (j'):
   Commute (F.cog K g j i k) ((Deck.gun F.torch (K.retag (std j'))) (g.stride• l)):=by
 cases g
 · exact Commute.one_left _
 · exact (K.retag_tuned ..).wheel_fire (tag_amity K j j')
    (h.ready hi) h'.stride ((h'.axle_free hi).smul _)
set_option synthInstance.maxSize 2048 in
lemma ride_route (h:F.Ribbon g k) (j) (hi:i< 8):
   Route (K.helm.focus F.keys) (F.ride K g j i k)
    (fun n=> F.ride K g j i (atPort F.keys k n)):=by
 cases g
 · exact (K.retag_tuned ..).route_port h.fit F.keys
 · exact (K.retag_tuned ..).route_move (h.ready hi) (F.keys_axle hi).symm
set_option synthInstance.maxSize 2048 in
lemma draft_cog (F:Cab z) (g j) (hi:i< 8) {b} (hb:g.Fits b)
   {d:(NSA.fixed ℤ)} (hd:OAI.NumberTheory.RankCircuits.Growth.Grow (pasFuel) ((d:(NSA.fixed ℝ))) (1)):
   Draft (K.helm.shift F.keys (iconst _ b))
     (F.cog K g j i (d• hpNode F.keys))
     (F.cog K g j i (d• (hpNode F.keys+ iconst _ b))):=by
 cases g
 · exact Draft.comm (Commute.one_right _)
 · exact (K.retag_tuned ..).draft_wheel_mul (Scale.Mod.mono (VF.N36.mq (by decide:1000000≤200000000)) VF.N36.camp)
     (F.keys_axle hi) le_rfl hb.raw d hd
variable {K} (B:Boiler F K)
set_option synthInstance.maxSize 2048 in
lemma Boiler.ride_add (h:F.Ribbon g k) (h' :F.Ribbon g l) (j) (hi:i< 8):
   Mist 2 ((F.ride K g j i k* F.ride K g j i l)• B.steam)
    (F.ride K g j i (k+l)• B.steam):=by
 have u:=B.skid_tag (std j)
 cases g
 · exact (u.slip h.fit h'.fit).mono (by rw [RTrop.grow,Scale.R.val_one,Scale.R.val_ofNat]; exact Grow.weaken B35.twice)
 · exact (u.add (h.ready hi) (h'.ready hi)).mono (by rw [RTrop.grow,Scale.R.val_one,Scale.R.val_ofNat]; exact Grow.weaken B35.twice)
set_option synthInstance.maxSize 2048 in
lemma Boiler.ride_node (g j) (hi:i< 8)
  {d:(NSA.fixed ℤ)} (hd:OAI.NumberTheory.RankCircuits.Growth.Grow (pasFuel) ((d:(NSA.fixed ℝ))) (1))
  (h: ∀ n:HFin volExtra,
    Mist 2 (F.ride K g j i (iconst _ (d*hval n))• B.steam) B.steam):
  Mist 2 (F.ride K g j i (d• hpNode F.keys)• B.steam) B.steam:=by
 have:Nonempty (HFin volExtra):=by
  have p:=twoSize_volExtra.pos
  exact nonempty84 p
 have r:=B.linen.ramp_port F.keys
 have:Testable (HFin volExtra):=vol_volExtra.test
 apply (r.smul (ride_route K (g:=g) (.smul .node hd) j hi)).mist r (by rw [RTrop.grow,Scale.R.val_one,Scale.R.val_ofNat]; exact Grow.weaken B35.twice)
 intro n
 rw [show atPort F.keys (d• hpNode F.keys) n= iconst _ (d*(hval n:(NSA.fixed ℤ))) by
  apply arr_ext; intro s; rw [atPort_apply,s84,node84,iconst_apply]]
 exact h n
end Assembly.Cab
end OAI.NumberTheory.RankCircuits
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Ballet
open NSA ScaleSeq Growth HX Square Assembly Pas Sticky St
open Prism (lane)
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {κH:HX.Sig G} {H:HX G κH} {t:Roof G} {w:Curve C H t}
 {V:C.Obj} {V' :HPrime→ H.Obj} {a:w.Bundle V V'}
variable {d:Recipe} {q:Strip} {ε:(NSA.fixed ℝ)}
variable {p:Play d q ε V} {z:G.R} {m K:ℝ}
open Velo Arena
namespace Fit
variable (hp:Fit p z K)
set_option synthInstance.maxSize 2048 in
def focus:Focus V.unitView:=⟨p.y.base.unitPt,hp.wide.mass⟩
set_option synthInstance.maxSize 2048 in
def baseLine (x:Phase):=
 hp.focus.proj _ (hp.ui_line (x.1/q.δ d))
set_option synthInstance.maxSize 2048 in
lemma base_seen (x:Phase):
 (hp.baseLine x).Seen (p.Y (std (x.1/q.δ d))).unitPt:=hp.focus.seen_proj _
set_option synthInstance.maxSize 2048 in
lemma base_D: ∃ A,0≤ A∧ A≤ K∧
  ∀ x y,D (hp.baseLine x) (hp.baseLine y)= (A* (x.1-y.1))^ 2:=by
 obtain ⟨A,a,b,h⟩:=hp.line_st
 refine ⟨A,a,b,fun x y=> ?_⟩
 rw [((hp.base_seen x).D (hp.base_seen y)).unique
  ((h (HasSt.of_std _) (HasSt.of_std _)).pow 2)]
 rw [mul_pow,sq_abs,← mul_pow]
 congr 1
 field_simp [ne_of_gt (q.δ_pos d)]
set_option synthInstance.maxSize 2048 in
lemma see_zero:(0:hp.focus.Tang).Seen p.y.base.unitPt:=Focus.Tang.seen_zero _
set_option synthInstance.maxSize 2048 in
lemma base_zero:hp.baseLine 0= 0:=by
 have h:=hp.base_seen 0
 simp [hp.Y_zero] at h
 exact h.unique hp.see_zero
set_option synthInstance.maxSize 2048 in
def plane:Plane hp.focus.Tang where
 base:=hp.baseLine
 flat:=by
  obtain ⟨A,-,-,h⟩:=hp.base_D
  exact {
   base:=hp.base_zero
   move:=by intros; simp [h]
   speed:=by intro x r; rw [← hp.base_zero,h,h]; simp; ring
  }
include hp in
set_option synthInstance.maxSize 2048 in
lemma ramp_ui:p.P.unitPt.UI 0:=hp.jog_P.zero_ui
set_option synthInstance.maxSize 2048 in
lemma active:hp.plane.Active (hp.focus.beta p.P.unitPt):=by
 have n:=hp.focus.norm_bdd hp.ramp_ui
 have tiny (u:ℝ):OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (p.P.unitPt.pair (p.Y (std u)).unitPt) (1):=
  hp.turn_neutral p.live_y (HasSt.of_std u).bdd
 have zero:OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (p.P.unitPt.pair hp.focus.center) (1):=by simpa [focus,hp.Y_zero] using tiny 0
 have e (x:Phase):hp.focus.beta p.P.unitPt (hp.plane.base x)= 0:=by
  refine ((hp.base_seen x).beta n).unique ?_
  rw [Pt.pair_comm,hp.focus.center.pair_comm,HasSt,EmbedStd.zero]
  change Much 2 (_- _- 0) 1
  rw [sub_zero,sub_eq_add_neg]
  exact Much.add (tiny (x.1/q.δ d)) (Grow.trans_much (Grow.of_abs_le (abs_neg _).le) zero)
 exact Focus.active_axes n (by simp [e]) (by simp [e])
set_option synthInstance.maxSize 2048 in
structure Draw (f:Velo.Label) (X:V.unitView.Pt):Prop where
 pl:PL f
 seen:(hp.plane.render f).Seen X
set_option synthInstance.maxSize 2048 in
def ramped (a:ℝ) (f:Velo.Label):=
 hp.focus.flow p.P.unitPt hp.ramp_ui (q.δ d* a) (hp.plane.render f)
set_option synthInstance.maxSize 2048 in
structure Read (a:ℝ) (f:Velo.Label) (X:V.unitView.Pt):Prop where
 nn:0≤ a
 pl:PL f
 seen:(hp.ramped a f).Seen X
set_option synthInstance.maxSize 2048 in
lemma draw_zero:hp.Draw (fun _=> 0) p.y.base.unitPt:=
 ⟨PL.const _,by rw [Plane.render_zero]; exact hp.see_zero⟩
set_option synthInstance.maxSize 2048 in
lemma draw_line {u u₀} (h:HasSt u u₀):
  hp.Draw (fun x=> q.δ d* u₀* x.1) (p.Y u).unitPt:=by
 refine ⟨PL.first.scale _, ?_⟩
 have e:=hp.plane.render_dir (q.δ d* u₀) 0
 simp only [zero_mul,add_zero] at e
 rw [e]
 have s:=hp.base_seen (q.δ d* u₀,0)
 simp only [mul_div_cancel_left₀ _ (q.δ_pos d).ne'] at s
 exact s.of_tiny (hp.line_tiny h)
namespace Draw
variable {hp} {X Y:V.unitView.Pt} {f g:Velo.Label}
set_option synthInstance.maxSize 2048 in
lemma congr (x:hp.Draw f X) (e: ∀ v,f v= g v):
 hp.Draw g X:=funext e ▸ x
set_option synthInstance.maxSize 2048 in
lemma read (x:hp.Draw f X) {a:ℝ} (ha:0≤ a):
   hp.Read a f (X+ G.ofReal (q.δ d* a)• p.P.unitPt):=
 ⟨ha,x.pl,x.seen.flow hp.ramp_ui _⟩
set_option synthInstance.maxSize 2048 in
lemma shift (x:hp.Draw f X) {c c₀} (st:HasSt c c₀):
  hp.Draw (fun v=> f v+ c₀) (X.shift c):=by
 refine ⟨x.pl.add (PL.const _), ?_⟩
 rw [Plane.render_shift _ x.pl]
 apply (x.seen.shift c₀).of_tiny
 have h:(X.shift c).d (X.shift (G.ofReal c₀))^ 2=
   (c- G.ofReal c₀)^2* V.unitView.mass:=by
  let j:=X.joint X
  apply j.stat_eq (j.stat_d (j.rep_shift c j.rep_X) (j.rep_shift (G.ofReal c₀) j.rep_X))
   (j.stat_mul _ j.stat_mass)
  apply j.of_all
  intro u v
  ring
 rw [hp.wide.mass,mul_one] at h
 intro e
 have w:=Grow.pow e 2
 rw [one_pow,h,pow_two] at w
 have ht:Much 2 (c-G.ofReal c₀) 1:=st
 apply Much.mul_bounded ht (Much.grow ht)
 exact w
set_option synthInstance.maxSize 2048 in
lemma inf (x:hp.Draw f X) (y:hp.Draw g Y):
   hp.Draw (fun v=> min (f v) (g v)) (X⊓Y):=
 ⟨x.pl.inf y.pl,by rw [Plane.render_inf _ x.pl y.pl]; exact x.seen.inf y.seen⟩
set_option synthInstance.maxSize 2048 in
lemma sup (x:hp.Draw f X) (y:hp.Draw g Y):
   hp.Draw (fun v=> max (f v) (g v)) (X⊔Y):=
 ⟨x.pl.sup y.pl,by rw [Plane.render_sup _ x.pl y.pl]; exact x.seen.sup y.seen⟩
set_option synthInstance.maxSize 2048 in
lemma seg (x:hp.Draw f X) (y:hp.Draw g Y) {t} (ht:UnitSeg t):
   hp.Draw (fun v=> (1-t)*f v+t*g v) (X.seg Y (G.ofReal t)):=
 ⟨(x.pl.scale _).add (y.pl.scale _),
   by rw [Plane.render_seg _ x.pl y.pl ht]; exact x.seen.seg y.seen t⟩
end Draw
namespace Read
variable {hp} {a b:ℝ} {X Y:V.unitView.Pt} {f g:Velo.Label} (x:hp.Read a f X)
include x
set_option synthInstance.maxSize 2048 in
lemma at_nn:0≤ q.δ d* a:=mul_nonneg (q.δ_pos d).le x.nn
set_option synthInstance.maxSize 2048 in
lemma ui:X.UI p.y.base.unitPt:=x.seen.ui
set_option synthInstance.maxSize 2048 in
lemma congr (e: ∀ v,f v= g v):hp.Read a g X:=funext e ▸ x
set_option synthInstance.maxSize 2048 in
lemma inf (y:hp.Read a g Y):
   hp.Read a (fun v=> min (f v) (g v)) (X⊓Y):=
 ⟨x.nn,x.pl.inf y.pl,by
   rw [ramped, ← Focus.flow_inf _ hp.active x.at_nn x.pl y.pl]
   exact x.seen.inf y.seen⟩
set_option synthInstance.maxSize 2048 in
lemma sup (y:hp.Read a g Y):
   hp.Read a (fun v=> max (f v) (g v)) (X⊔Y):=
 ⟨x.nn,x.pl.sup y.pl,by
   rw [ramped, ← Focus.flow_sup _ hp.active x.at_nn x.pl y.pl]
   exact x.seen.sup y.seen⟩
set_option synthInstance.maxSize 2048 in
lemma seg (y:hp.Read a g Y) {t} (ht:UnitSeg t):
   hp.Read a (fun v=> (1-t)*f v+t*g v) (X.seg Y (G.ofReal t)):=
 ⟨x.nn,(x.pl.scale _).add (y.pl.scale _),by
   have e:=Focus.flow_chord hp.ramp_ui hp.active x.at_nn x.at_nn x.pl y.pl ht
   rw [show (1-t)*(q.δ d* a)+ t*(q.δ d* a)= q.δ d* a by ring] at e
   rw [ramped,← e]
   exact x.seen.seg y.seen t⟩
set_option synthInstance.maxSize 2048 in
lemma trace (y:hp.Read a g Y):
  HasSt (X.tr- Y.tr) (tr (hp.plane.render (fun v=> f v-g v))):=by
 have h:HasSt (X.tr- Y.tr) (tr (hp.ramped a f)- tr (hp.ramped a g)):=x.seen.diff y.seen
 rw [ramped,ramped,Focus.tr_flow _ x.at_nn,Focus.tr_flow _ x.at_nn,add_sub_add_right_eq_sub] at h
 rw [Plane.tr_sub _ x.pl y.pl]
 exact h
set_option synthInstance.maxSize 2048 in
lemma distance (y:hp.Read a g Y):
  HasSt (X.d Y^ 2) (D (hp.plane.render f) (hp.plane.render g)):=by
 have h:=x.seen.D y.seen
 rw [ramped,ramped,Focus.D_flow _ hp.active x.at_nn x.at_nn x.pl y.pl] at h
 simpa using h
set_option synthInstance.maxSize 2048 in
lemma order (y:hp.Read b g Y)
  (h: ∀ v,f v+ q.δ d* |b-a| ≤ g v):
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (X.tail Y 0) (1):=by
 have e:=hp.plane.mono (x.pl.add (PL.const _)) y.pl h
 rw [Plane.render_shift _ x.pl] at e
 have m:Monotone (hp.focus.flow p.P.unitPt hp.ramp_ui (q.δ d* b)):=
  (hp.focus.push_ok _).mono
 rw [← x.seen.le y.seen]
 refine le_trans ?_ (m e)
 let l:=hp.plane.render f
 apply (l.rep.flow hp.ramp_ui (q.δ d* a)).mono ((l.rep.shift _).flow hp.ramp_ui _)
 have bx:p.P.unitPt.box (G.res (1/2)):=hp.pack.box.unitPt (by
  rw [← show std (1/2:ℝ)=1/2 by rw [std_div,std_one,std_ofNat]]
  exact G.mod_std _)
 rw [show q.δ d* |b-a| = |q.δ d*b-q.δ d*a| by rw [← mul_sub,abs_mul,abs_of_pos (q.δ_pos d)],
  cast_abs,cast_sub]
 have c:G.res (1/2)≤ 1:=by
  rw [← show std (1/2:ℝ)=1/2 by rw [std_div,std_one,std_ofNat],Scale.res_std,← cast_one (g:=G),cast_le]
  norm_num
 let w:=l.out.joint p.P.unitPt
 apply (w.rep_le (w.rep_add w.rep_X (w.rep_smul _ w.rep_Y))
  (w.rep_add (w.rep_shift _ w.rep_X) (w.rep_smul _ w.rep_Y))).mpr
 apply w.ae_mono ((w.rep_box _ w.rep_Y).mp bx)
 have ca:0≤ G.ofReal (q.δ d*a):=by simpa only [cast_zero] using (cast_le G 0 _).mpr x.at_nn
 have cb:0≤ G.ofReal (q.δ d*b):=by simpa only [cast_zero] using (cast_le G 0 _).mpr y.at_nn
 intro x y hy
 rw [max_eq_left ca,max_eq_left cb]
 have le:=(abs_mul (G.ofReal (q.δ d*b)-G.ofReal (q.δ d*a)) y).le.trans
  (mul_le_of_le_one_right (abs_nonneg _) (hy.trans c))
 change x+ G.ofReal (q.δ d*a)*y≤ x+ |G.ofReal (q.δ d*b)-G.ofReal (q.δ d*a)| + G.ofReal (q.δ d*b)*y
 linarith only [le,neg_le_abs ((G.ofReal (q.δ d*b)-G.ofReal (q.δ d*a))*y)]
end Read
end Fit
end OAI.NumberTheory.RankCircuits.Ballet
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Virtual
open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)
variable {S:Scene} {L:Type} [NormedField L]
open scoped Pointwise
section Separation
variable {E:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {U V:Set E}
lemma push_inner (hu:IsOpen U) {u:E} (h:u≠ 0) (x:E) (hx:x∈ U):
  ∃ y∈ U, ⟪u,x⟫ < ⟪u,y⟫ :=by
 have e: ∀ᶠ t:ℝ in 𝓝[>] 0,x+t•u∈ U:=
  (show Continuous fun t:ℝ=> x+t•u by fun_prop).continuousWithinAt
   (hu.mem_nhds (by simpa))
 obtain ⟨t,he,ht⟩:=(e.and (eventually_mem_nhdsWithin)).exists
 exact ⟨_,he,by rw [inner_add_right,real_inner_smul_right]
                exact lt_add_of_pos_right _ (mul_pos ht (real_inner_self_pos.mpr h))⟩
lemma split_threshold (hu:IsOpen U) (hv:IsOpen V) (nu:U.Nonempty) (nv:V.Nonempty)
   {u:E} (h:u≠ 0) (b:ℝ) (g:U+ V⊆ half u b):
   ∃ a:ℝ,U⊆ half u a∧ V⊆ half u (b-a):=by
 have lt {x y} (hx:x∈ U) (hy:y∈ V): ⟪u,x⟫ < b-⟪u,y⟫ :=
   lt_sub_iff_add_lt.mpr (by rw [← inner_add_right]; exact g (add_mem_add hx hy))
 let s:=(fun x=> ⟪u,x⟫) '' U
 have sn:s.Nonempty:=nu.image _
 have ub {y} (hy:y∈ V):b-⟪u,y⟫ ∈ upperBounds s:=by
   rintro _ ⟨x,hx,rfl⟩; exact (lt hx hy).le
 refine ⟨sSup s,fun x hx=> ?_,fun y hy=> ?_⟩
 · obtain ⟨w,hw,e⟩:=push_inner hu h x hx
   exact e.trans_le (le_csSup ⟨_,ub nv.some_mem⟩ ⟨_,hw,rfl⟩)
 · obtain ⟨w,hw,e⟩:=push_inner hv h y hy
   exact e.trans_le (le_sub_comm.mp (csSup_le sn (fun _ h=> ub hw h)))
end Separation
open Chip
variable {K α:Type} [Field K] [Finite α] [Nonempty α] {v:K →+* L} {W:World S v α}
 {z w:Sig S L α}
namespace World
variable {F:Frame S} {U V:Set F.M} {s:Gates F} {f:Fence F}
 {x y:ℝ}
lemma band_mul (hU:IsCell U) (hV:IsCell V) {D} (h:U+ V⊆ D) {a b:W.A x}
   (ha:a∈ W.band x F U) (hb:b∈ W.band x F V):
   a*b∈ W.band x F D:=by
 rcases U.eq_empty_or_nonempty with rfl|nu
 · rw [band_empty ha,zero_mul]; exact Submodule.zero_mem _
 rcases V.eq_empty_or_nonempty with rfl|nv
 · rw [band_empty hb,mul_zero]; exact Submodule.zero_mem _
 intro s hs
 have thresholds (f: ↥s):=split_threshold hU.isOpen hV.isOpen nu nv f.val.ne f.val.b
   (fun _ hk=> hs (h hk) _ f.property)
 choose c hc hd using thresholds
 let s₁:=s.attach.image fun f=> fence f.val (c f)
 let s₂:=s.attach.image fun f=> fence f.val (f.val.b- c f)
 obtain ⟨z,hz,rfl,gz⟩:=ha s₁ (by
   intro k hk f hf
   obtain ⟨g,_,rfl⟩:=Finset.mem_image.mp hf; exact hc g hk)
 obtain ⟨w,hw,rfl,gw⟩:=hb s₂ (by
   intro k hk f hf
   obtain ⟨g,_,rfl⟩:=Finset.mem_image.mp hf; exact hd g hk)
 refine ⟨z*w,hz.mul hw,hz.val_mul hw,?_⟩
 intro f hf
 refine steep_mul (a:=c ⟨f,hf⟩) (b:=f.b- c ⟨f,hf⟩)
   (gz _ ?_) (gw _ ?_) (by linarith)
 all_goals exact Finset.mem_image.mpr ⟨⟨f,hf⟩,by simp,rfl⟩
variable {G:Frame S}
lemma Steep.cross {g:Fence G} (h:W.Steep z x f)
   (he:F.site f.u= G.site g.u) (hb:f.b= g.b):W.Steep z x g:=by
 obtain ⟨a,h⟩:=h
 refine ⟨a,h.weaken (Eventually.of_forall fun n=> ⟨?_,?_⟩)⟩
 · change G.site (g.loc x n)= F.site (f.loc x n)
   rw [Fence.loc_site,Fence.loc_site,he]
 · change a-n*g.b≤ a-n*f.b
   rw [hb]
lemma band_cross {D} (h:Tandem false F G U D):
  W.band x F U≤ W.band x G D:=by
 suffices ∃ s t,Path U s∧ Path D t∧ ∀ z,W.Keeps z x s→ W.Keeps z x t by
  obtain ⟨s,t,p,q,k⟩:=this
  intro a ha
  obtain ⟨z,hz,rfl,g⟩:=band_rep ha p
  exact (k z g).band q hz
 induction h with
 | univ=> exact ⟨_,_,.start,.start,fun z _=> W.keeps_empty z x⟩
 | @cut _ _ _ u w b h g e _ ih=>
  obtain ⟨s,t,p,q,k⟩:=ih
  refine ⟨_,_,p.cut ⟨u,b,h.dir⟩ h,q.cut ⟨w,b,g.dir⟩ g,fun z hz=> ?_⟩
  obtain ⟨sz,kz⟩:=keeps_insert.mp hz
  exact (k z kz).insert (sz.cross e rfl)
lemma band_one (h:0∈ U):(1:W.A x)∈ W.band x F U:=by
 intro s hs
 refine ⟨1,W.eval_one x,W.val_one x,fun f hf=> ?_⟩
 simpa using W.steep_scalar x 1 ((f.zero_mem.mp (hs h _ hf)).le)
lemma e_fixed (h:IsCell U) {a:W.A x}:W.e x F U a= a↔ a∈ W.band x F U:=
 ⟨fun ha=> ha ▸ (W.grains x F).supported h a,(W.grains x F).fixes h⟩
def action (W:World S v α) (x):Action S L (W.A x) where
 e:=W.e x
 univ F:=(W.grains x F).e_all
 empty F:=(W.grains x F).e_empty
 cut F _ _ _ h:=(W.grains x F).e_cut h
 inter F _ _ h g:=(W.grains x F).e_inter h g
 one _ _ h g:=(e_fixed h).mpr (band_one g)
 one_zero F _ h g:=(W.grains x F).kills_away (fun _=> band_one) h g
 mul _ _ _ _ h g i j _ _ ha hb:=
  (e_fixed i).mpr (band_mul h g j ((e_fixed h).mp ha) ((e_fixed g).mp hb))
 cross h _ ha:=(e_fixed h.symm.cell).mpr (band_cross h ((e_fixed h.cell).mp ha))
end World
end OAI.NumberTheory.RankCircuits.Virtual
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth ScaleSeq Square Igneous Freeze HX Pas
namespace Pas
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {V:C.Obj} {z:G.R} {X Y:V.Flag} {s u v u' v' :V.Aut}
set_option synthInstance.maxSize 2048 in
lemma Mist.unsmul (s:V.Aut) (h:Mist z (s• X) (s• Y)):Mist z X Y:=by
 simpa using h.smul s⁻¹
set_option synthInstance.maxSize 2048 in
lemma Mist.join (h:Mist z (u• Y) (u'• Y)) (h' :Mist z (v• Y) (v'• Y))
  (e:Commute u v') (e' :Commute u' v'):
  Mist z ((u*v)• Y) ((u'*v')• Y):=by
 rw [mul_smul]
 refine (h'.smul u).trans ?_
 rw [← mul_smul,e.eq,e'.eq,mul_smul,mul_smul]
 exact h.smul _
set_option synthInstance.maxSize 2048 in
lemma Mist.still (h:Mist z (u• Y) Y) (h' :Mist z (v• Y) Y):
 Mist z ((u*v)• Y) Y:=by rw [mul_smul]; exact (h'.smul _).trans h
set_option synthInstance.maxSize 2048 in
lemma Draft.still (l:Loft Y) (d:Draft s u v) (hs:Mist 2 (s• Y) Y)
  (h:Mist 2 (u• Y) Y):Mist 2 (v• Y) Y:=by
 refine ((hs.smul v).symm).trans ?_
 rw [← mul_smul]
 exact ((dust_mist l d).symm.mono (by rw [RTrop.grow,Scale.R.val_one,Scale.R.val_ofNat]; exact Grow.weaken B35.twice)).trans (hs.still h)
end Pas
namespace Assembly.Cab
variable [PlaceAPI] {z:Archive} {p:HPrime}
variable {X:z.main.H.Obj} (F:Cab z) (K:Deck z p X)
variable (g:Gear) (j:ℤ) (i o r:Fin 12)
set_option synthInstance.maxSize 2048 in
def trine (k:Steps z):X.Aut:=
 F.ride K g j i (((p.nat:(NSA.fixed ℤ)))• k)*
  F.ride K g (j+1) o ((-(traceP z.E p))• k)*
  F.ride K g (j+2) r k
set_option synthInstance.maxSize 2048 in
private def crowns (k:Steps z):X.Aut:=
 F.cog K g j i (((p.nat:(NSA.fixed ℤ)))• k)*
  F.cog K g (j+1) o ((-(traceP z.E p))• k)*
  F.cog K g (j+2) r k
set_option synthInstance.maxSize 2048 in
private def hymn (k:Steps z):X.Aut:=
 crowns F K g j i o r k*
  K.play (F.torch) (playback (F.torch) p (hpGet F.air.tank) (g.stride• k))
set_option synthInstance.maxSize 2048 in
lemma trine_direct (k):
  F.trine K .direct j i o r k= K.play (F.torch) (triple (F.torch) p (std j) k):=by
 rw [trine,K.play_triple,ride,ride,ride,std_add,std_add]
 rw [show std (1:ℤ)= 1 by simp-failIfUnchanged only [Transfer.Prog.read_impl,Transfer.Prog.push_impl]; rfl,
  show std (2:ℤ)= 2 by simp-failIfUnchanged only [Transfer.Prog.read_impl,Transfer.Prog.push_impl]; rfl]
set_option synthInstance.maxSize 2048 in
structure Voices (i o r:Fin 12):Prop where
 hi:i< 8
 ho:o< 8
 hr:r< 8
 io:i≠ o
 ir:i≠ r
 opr:o≠ r
variable {F g i o r} {k:Steps z}
variable (hp:OAI.NumberTheory.RankCircuits.Growth.Grow (pasFuel) (((p.nat:(NSA.fixed ℤ)):(NSA.fixed ℝ))) (1)) (ha:OAI.NumberTheory.RankCircuits.Growth.Grow (pasFuel) (((-traceP z.E p:(NSA.fixed ℤ)):(NSA.fixed ℝ))) (1))
 (h:Voices i o r)
include hp ha h
set_option synthInstance.maxSize 2048 in
private lemma trine_fact (m:F.Ribbon g k):
  F.trine K g j i o r k=
   crowns F K g j i o r k* F.trine K .direct j i o r (g.stride• k):=by
 have mp:=m.smul hp
 have ma:=m.smul ha
 have s (d:(NSA.fixed ℤ)):d• (g.stride• k)= g.stride• (d• k):=by
  exact smul_comm ..
 rw [trine, ← mp.cog_mul K j h.hi, ← ma.cog_mul K (j+1) h.ho, ← m.cog_mul K (j+2) h.hr,
  trine,ride,ride,ride,s,s (-(traceP z.E p))]
 rw [(ma.cross K mp (j+1) h.ho j).symm.mul_mul_mul_comm,
  ((m.cross K mp (j+2) h.hr j).mul_right (m.cross K ma (j+2) h.hr (j+1))).symm.mul_mul_mul_comm]
 rfl
namespace Boiler
variable {K} (B:Boiler F K)
set_option synthInstance.maxSize 2048 in
private lemma voice (m:F.Ribbon g k):
  Mist 2 ((F.trine K g j i o r) k• (B.steam)) ((F.hymn K g j i o r) k• (B.steam)):=by
 rw [trine_fact K j hp ha h m,trine_direct,mul_smul,hymn,mul_smul]
 exact ((B.accompany (m.tank.smul _) m.stride (m.stride.smul hp)
  (m.stride.smul ha) _).mist.smul _).mono (by rw [RTrop.grow,Scale.R.val_one,Scale.R.val_ofNat]; exact Grow.weaken B35.twice)
include B in
set_option synthInstance.maxSize 2048 in
private lemma slides {b} (hb:g.Fits b):
  Draft (K.helm.shift F.keys (iconst _ b))
   ((F.hymn K g j i o r) (hpNode F.keys))
   ((F.hymn K g j i o r) (hpNode F.keys+ iconst _ b)):=by
 apply Draft.mul _ (B.draft_playback (F.air.orth_tank_wing _ _).symm.get g.stride hb.raw)
 apply Draft.mul ((draft_cog K F g j h.hi hb hp).mul (draft_cog K F g (j+1) h.ho hb ha))
 simpa only [one_smul] using draft_cog K F g (j+2) h.hr hb (d:=1) (by rw [hintCast_one]; exact Grow.refl _)
set_option synthInstance.maxSize 2048 in
lemma extrap
  (u:Mist 2 ((F.ride K g) j i (((p.nat:(NSA.fixed ℤ)))• (hpNode F.keys))• (B.steam)) (B.steam))
  (v:Mist 2 ((F.ride K g) (j+1) o ((-(traceP z.E p))• (hpNode F.keys))• (B.steam)) (B.steam))
  (w:Mist 2 ((F.ride K g) (j+2) r (hpNode F.keys)• (B.steam)) (B.steam))
  {b} (hb:g.Fits b):
  Mist 2 ((F.trine K g j i o r) (iconst _ b)• (B.steam)) (B.steam):=by
 let d:=iconst z.Spect b
 have n:F.Ribbon g (hpNode F.keys):= .node
 have s:F.Ribbon g d:= .const hb
 have t:=n.add s
 have node:Mist 2 ((F.trine K g j i o r) (hpNode F.keys)• (B.steam)) (B.steam):=(u.still v).still w
 have atPlus:Mist 2 ((F.trine K g j i o r) ((hpNode F.keys)+d)• (B.steam)) (B.steam):=
  (B.voice j hp ha h t).trans
    ((B.slides j hp ha h hb).still B.loft
     ((B.linen.shift vol_volExtra (.const hb.raw) (.const ..)).mono (by rw [RTrop.grow,Scale.R.val_one,Scale.R.val_ofNat]; exact Grow.weaken B35.twice))
     ((B.voice j hp ha h n).symm.trans node))
 refine (Mist.trans ?_ atPlus)
 have g₀ {k l e f} (kR:F.Ribbon g k) (lR:F.Ribbon g l) (hf:f< 8)
    (z:Mist 2 ((F.ride K g) e f k• (B.steam)) (B.steam)):
    Mist 2 ((F.ride K g) e f l• (B.steam)) ((F.ride K g) e f (k+l)• (B.steam)):=by
  rw [add_comm k]
  refine Mist.trans ?_ (B.ride_add lR kR e hf)
  rw [mul_smul]
  exact z.symm.smul _
 have u' :=g₀ (n.smul hp) (s.smul hp) h.hi u
 have v' :=g₀ (n.smul ha) (s.smul ha) h.ho v
 rw [← smul_add] at u' v'
 exact (u'.join v'
    ((s.smul hp).ride_comm K (t.smul ha) h.hi h.ho (.inr h.io))
    ((t.smul hp).ride_comm K (t.smul ha) h.hi h.ho (.inr h.io))).join
  (g₀ n s h.hr w)
  (((s.smul hp).ride_comm K t h.hi h.hr (.inr h.ir)).mul_left
    ((s.smul ha).ride_comm K t h.ho h.hr (.inr h.opr)))
  (((t.smul hp).ride_comm K t h.hi h.hr (.inr h.ir)).mul_left
    ((t.smul ha).ride_comm K t h.ho h.hr (.inr h.opr)))
end Boiler
end Assembly.Cab
end OAI.NumberTheory.RankCircuits
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Ballet
open NSA ScaleSeq Growth HX Square Assembly Pas Sticky St
open Prism (lane)
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {κH:HX.Sig G} {H:HX G κH} {t:Roof G} {w:Curve C H t}
 {V:C.Obj} {V' :HPrime→ H.Obj} {a:w.Bundle V V'}
variable {d:Recipe} {q:Strip} {ε:(NSA.fixed ℝ)}
variable {p:Play d q ε V} {z:G.R} {m K:ℝ}
open Velo MeasureTheory Filter
open scoped Topology
section
variable {X:Type*} [MeasurableSpace X]
set_option synthInstance.maxSize 2048 in
structure Funds (μ:Measure X) (f:X→ ℝ) (a:ℝ):Prop where
 integrable:Integrable f μ
 bound:(∫ x,f x ∂μ)≤ a
namespace Funds
variable {μ:Measure X} {f g:X→ ℝ} {a b:ℝ}
set_option synthInstance.maxSize 2048 in
lemma of_mean (m:HasMean μ f a):Funds μ f a:=⟨m.integrable,m.val.le⟩
set_option synthInstance.maxSize 2048 in
lemma const [IsProbabilityMeasure μ] (a):Funds μ (fun _=> a) a:=
 ⟨integrable_const _,by simp⟩
set_option synthInstance.maxSize 2048 in
lemma mono (h:Funds μ f a) (le:a≤ b):Funds μ f b:=
 ⟨h.integrable,h.bound.trans le⟩
set_option synthInstance.maxSize 2048 in
lemma add (h:Funds μ f a) (k:Funds μ g b):
   Funds μ (fun x=> f x+ g x) (a+b):=
 ⟨h.integrable.add k.integrable,by
   rw [integral_add h.integrable k.integrable]; exact add_le_add h.bound k.bound⟩
set_option synthInstance.maxSize 2048 in
lemma scale (h:Funds μ f a) (c:0≤ b):
   Funds μ (fun x=> b* f x) (b*a):=
 ⟨h.integrable.const_mul b,by
   rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left h.bound c⟩
set_option synthInstance.maxSize 2048 in
lemma pay (h:Funds μ f a) (m:HasMean μ g b) (le: ∀ x,g x≤ f x):b≤ a:=
 m.val.ge.trans ((integral_mono m.integrable h.integrable le).trans h.bound)
set_option synthInstance.maxSize 2048 in
lemma down (h:Funds μ f a) (mg:Measurable g) (nn: ∀ x,0≤ g x)
   (le: ∀ x,g x≤ f x):Funds μ g a:=
 let i:=h.integrable.mono' mg.aestronglyMeasurable
   (.of_forall fun x=> by rw [Real.norm_of_nonneg (nn x)]; exact le _)
 ⟨i,(integral_mono i h.integrable le).trans h.bound⟩
set_option synthInstance.maxSize 2048 in
lemma series {f:ℕ→ X→ ℝ} {c:ℕ→ ℝ}
  (m: ∀ i,Measurable (f i)) (nn: ∀ i x,0≤ f i x)
  (fund: ∀ i,Funds μ (f i) (c i)) (sum: ∀ x,Summable (fun i=> f i x))
  (cost:Summable c):
  Funds μ (fun x=> ∑' i,f i x) (∑' i,c i):=by
 let b i:= ∫ x,f i x ∂μ
 have sb:Summable b:=
  cost.of_nonneg_of_le (fun i=> integral_nonneg (nn i)) (fun i=> (fund i).bound)
 have each i:=(fund i).integrable
 have mean n:HasMean μ (fun x=> ∑ i∈ Finset.range n,f i x)
    (∑ i∈ Finset.range n,b i):=
  ⟨integrable_finsetSum _ (fun i _=> each i),integral_finsetSum _ (fun i _=> each i)⟩
 refine (Funds.of_mean (HasMean.monotone_limit mean
  (fun n x=> Finset.sum_nonneg (fun i _=> nn i x)) ?_
  (Measurable.tsum m) (fun x=> (sum x).hasSum.tendsto_sum_nat)
  sb.hasSum.tendsto_sum_nat)).mono (sb.tsum_le_tsum (fun i=> (fund i).bound) cost)
 exact monotone_nat_of_le_succ fun n x=>
  by rw [Finset.sum_range_succ]; exact le_add_of_nonneg_right (nn n x)
end Funds
end
namespace Fit
variable (hp:Fit p z K)
include hp
set_option synthInstance.maxSize 2048 in
lemma speed_fund:Funds hp.plane.law (fun v=> v.1^ 2) (K^2):=by
 refine (Funds.of_mean (hp.plane.square PL.first)).mono ?_
 obtain ⟨A,a,b,h⟩:=hp.base_D
 have e:=hp.plane.render_dir 1 0
 simp only [one_mul,zero_mul,add_zero] at e
 rw [e, ← hp.plane.flat.base]
 simpa [show hp.plane.base= hp.baseLine from rfl,h]
  using (show A^ 2≤ K^ 2 by gcongr)
set_option synthInstance.maxSize 2048 in
lemma signed_fund {c s} (pos:0< c) (sign:IsSign s):
   Funds hp.plane.law (fun v=> hinge (s*v.1-c)) ((K/(1+c)^2)^2):=by
 have x:=hp.draw_line (HasSt.of_std s)
 have tail:=(hp.angle.tail s c sign pos).1
 rw [hp.Y_zero] at tail
 have m:=hp.plane.mean_hinge (x.pl.add (PL.const (-(q.δ d*c)))) (PL.const 0)
 rw [Plane.render_shift _ x.pl,Plane.render_zero] at m
 simp only [sub_zero] at m
 have st:=x.seen.tail hp.see_zero (-(q.δ d*c))
 have cap:D (shift (hp.plane.render (fun v=> q.δ d*s*v.1)) (-(q.δ d*c))⊔ 0) 0
    ≤ (q.δ d*(K/(1+c)^2))^2:=by
   apply Capped.back _ st
   rw [Capped,EmbedStd.pow]
   have s:=tail.square ((p.Y (std s)).unitPt.tail_nonneg p.y.base.unitPt _)
   rwa [Capped,EmbedStd.pow] at s
 convert ((Funds.of_mean m).mono cap).scale (sq_nonneg (q.δ d)⁻¹) using 1
 · funext v
   rw [hinge,hinge,← mul_pow,mul_max_of_nonneg _ _ (inv_nonneg.mpr (q.δ_pos d).le),mul_zero]
   congr 2
   field_simp [(q.δ_pos d).ne']
   rw [sub_eq_add_neg]
 · rw [← mul_pow,inv_mul_cancel_left₀ (q.δ_pos d).ne']
set_option synthInstance.maxSize 2048 in
lemma hinge_fund {c} (pos:0< c):
   Funds hp.plane.law (fun v=> hinge (|v.1|-c)) (2*(K/(1+c)^2)^2):=by
 rw [two_mul]
 refine ((hp.signed_fund pos (Or.inl rfl)).add (hp.signed_fund pos (Or.inr rfl))).down
   (by unfold hinge; fun_prop) (fun _=> sq_nonneg _) (fun v=> ?_)
 rw [one_mul,neg_one_mul]
 rcases abs_cases v.1 with h|h<;> rw [h.1]
 · exact le_add_of_nonneg_right (sq_nonneg _)
 · exact le_add_of_nonneg_left (sq_nonneg _)
end Fit
namespace Kurt
set_option synthInstance.maxSize 2048 in
def piece (n:ℕ) (v:Phase):=(n+1:ℝ)^2* hinge (|v.1|-(n+1))
set_option synthInstance.maxSize 2048 in
lemma nn (n v):0≤ piece n v:=by unfold piece hinge; positivity
set_option synthInstance.maxSize 2048 in
lemma sum (v):Summable (fun n=> piece n v):=by
 obtain ⟨n,h⟩:=exists_nat_gt |v.1|
 refine summable_of_ne_finset_zero (s:=Finset.range n) (fun k hk=> ?_)
 have l:(n:ℝ)≤ k:=by exact_mod_cast le_of_not_gt (mt Finset.mem_range.mpr hk)
 rw [piece,hinge,max_eq_right (by linarith)]
 simp
set_option synthInstance.maxSize 2048 in
lemma majorant (v):(1+v.1^2)^2≤ 1024*(1+∑' n,piece n v):=by
 have pos:0≤ ∑' n,piece n v:=tsum_nonneg fun n=> nn n v
 rw [← sq_abs v.1]
 by_cases l: |v.1| ≤ 4
 · calc
    _≤ (1+(4:ℝ)^2)^2:=by gcongr
    _≤ _:=by linarith
 push Not at l
 let n:= ⌊|v.1|/2⌋₊
 have a:(n:ℝ)≤ |v.1|/2:=Nat.floor_le (by positivity)
 have b: |v.1|/2< (n:ℝ)+1:=Nat.lt_floor_add_one _
 have c:=(sum v).le_tsum n (fun i _=> nn i v)
 rw [piece,hinge] at c
 have d:(|v.1|/2)^2* (|v.1|/4)^2≤ ∑' n,piece n v:=
   le_trans (by gcongr; first | linarith | exact le_max_of_le_left (by linarith)) c
 nlinarith [sq_nonneg (|v.1|^2-1)]
set_option synthInstance.maxSize 2048 in
def diff (n:ℕ):=1/ (n+1:ℝ)- 1/ ((n+1:ℝ)+1)
set_option synthInstance.maxSize 2048 in
lemma diff_sum:Summable diff:=by
 refine summable_of_sum_range_le (c:=1)
  (fun n=> by rw [diff]; apply sub_nonneg.mpr; gcongr; linarith) (fun n=> ?_)
 have h:=Finset.sum_range_sub' (fun i=> 1/ (i+1:ℝ)) n
 simp only [Nat.cast_add,Nat.cast_one] at h
 unfold diff
 rw [h]
 simp; positivity
set_option synthInstance.maxSize 2048 in
lemma piece_pay (hp:Fit p z K) (n:ℕ):
  Funds hp.plane.law (piece n) (2*K^2*diff n):=by
 refine ((hp.hinge_fund (show 0< (n+1:ℝ) by positivity)).scale (sq_nonneg _)).mono ?_
 unfold diff
 apply sub_nonneg.mp
 field_simp
 ring_nf
 positivity
end Kurt
namespace Fit
variable (hp:Fit p z K)
set_option synthInstance.maxSize 2048 in
lemma fourth:
  Integrable (fun v=> (1+v.1^2)^2) hp.plane.law:=by
 have s:=Funds.series (by intro; unfold Kurt.piece hinge; fun_prop) Kurt.nn
  (Kurt.piece_pay hp) Kurt.sum (Kurt.diff_sum.mul_left _)
 exact ((((Funds.const 1).add s).scale (show (0:ℝ)≤ 1024 by norm_num)).down
  (by fun_prop) (fun _=> sq_nonneg _) Kurt.majorant).integrable
set_option synthInstance.maxSize 2048 in
lemma control {e:ℝ} (ep:0< e):
  ∃ c> 0, ∀ {r:ℝ} {f g:Velo.Label} {X Y},
    hp.Read r f X→ hp.Read r g Y→
    (∀ v, |f v-g v| ≤ q.δ d* (c*(1+v.1^2)))→ Capped (X.d Y) e:=by
 obtain ⟨K₀,w⟩: ∃ K₀,Funds hp.plane.law (fun v=> (1+v.1^2)^2) K₀:=
  ⟨_,hp.fourth,le_rfl⟩
 obtain ⟨c,pos,small⟩: ∃ c> 0,(q.δ d*c)^2* K₀≤ e^2:=by
  let f:=fun c=> (q.δ d*c)^2* K₀
  have fc:ContinuousAt f 0:=by unfold f; fun_prop
  have n: ∀ᶠ c in 𝓝[>] (0:ℝ),f c< e^2:=
    fc.tendsto.mono_left nhdsWithin_le_nhds |>.eventually
     (gt_mem_nhds (by simp [f]; positivity))
  obtain ⟨c,cpos,h⟩:=((show ∀ᶠ c in 𝓝[>] (0:ℝ),0<c from self_mem_nhdsWithin).and n).exists
  exact ⟨c,cpos,h.le⟩
 refine ⟨c,pos, ?_⟩
 intro r f g X Y x y le
 have s:=Capped.st (x.distance y) |>.mono
  (((w.scale (sq_nonneg (q.δ d*c))).pay (hp.plane.distance x.pl y.pl)
    (fun v=> by
     rw [← mul_pow,mul_assoc,← sq_abs]
     exact pow_le_pow_left₀ (abs_nonneg _) (le v) 2)).trans small)
 exact Capped.root ep.le s
set_option synthInstance.maxSize 2048 in
lemma lag {f g:Velo.Label} {X Y} (x:hp.Draw f X) (y:hp.Draw g Y)
  (h: ∀ v, |f v- g v| ≤ q.δ d* (d.N* max (|v.1|-q.C) 0+ 4*|v.1|)):
  Capped (X.d Y) (10*room d q K):=by
 have ht:=hp.hinge_fund q.clip
 rw [div_eq_mul_inv, ← Strip.tail] at ht
 let B:=(q.δ d)^2* (2*(d.N:ℝ)^2* (2*(K*q.tail)^2)+ 32*K^2)
 have fund:Funds hp.plane.law (fun v=>
   (q.δ d)^2* (2*(d.N:ℝ)^2* hinge (|v.1|-q.C)+ 32*v.1^2)) B:=
  ((ht.scale (by positivity)).add (hp.speed_fund.scale (by positivity))).scale (sq_nonneg _)
 have cost:D (hp.plane.render f) (hp.plane.render g)≤ B:=by
  refine fund.pay (hp.plane.distance x.pl y.pl) fun v=> ?_
  rw [← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) (h v) 2).trans ?_
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [hinge, ← sq_abs v.1]
  linear_combination sq_nonneg ((d.N:ℝ)*max (|v.1|-q.C) 0- 4*|v.1|)
 have bound:B≤ (10* room d q K)^2:=by
  have:=q.clip
  have:=q.tail_pos
  apply sub_nonneg.mp
  unfold B room
  ring_nf
  positivity
 have s:=(Capped.st (x.seen.D y.seen)).mono (cost.trans bound)
 exact Capped.root (by linarith [(room_bounds d q hp.one).1]) s
end Fit
end OAI.NumberTheory.RankCircuits.Ballet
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
variable {K α:Type} [Field K] [Finite α] [Nonempty α] {v:K →+* L} {W:World S v α}
 {z w:Sig S L α}
namespace World
variable {F:Frame S} {U V:Set F.M} {s:Gates F} {f:Fence F}
 {x y:ℝ}
def trail (T:Lines F) (x h:ℝ) (s:Gates F):Lines F:=
 T∪ s.image (fun f=> f.line x (h-2))
variable {T:Lines F} {h a:ℝ}
lemma trail_mem {p} (hp:p∈ T):p∈ trail T x h s:=
 Finset.mem_union_left _ hp
lemma trail_keeps (g:W.Tapped F z (trail T x h s)):
  W.Keeps z x s:=
 fun _ hf=> ⟨_,g _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hf))⟩
lemma trail_insert (f:Fence F) (s:Gates F):
  trail T x h (insert f s)= insert (f.line x (h-2)) (trail T x h s):=by
 simp [trail]
structure Run (W:World S v α) (T:Lines F) (x h:ℝ) (z:Sig S L α)
  (U:Set F.M) (s:Gates F) (w:Sig S L α):Prop where
 trail_ok:W.Tapped F w (trail T x h s)
 val {y a:ℝ}:axis F y a∈ T→ W.val y w= W.e y F U (W.val y z)
lemma Run.keeps (r:W.Run T x h z U s w):W.Keeps w x s:=trail_keeps r.trail_ok
lemma Run.tapped (r:W.Run T x h z U s w):W.Tapped F w T:=
 fun _ hp=> r.trail_ok _ (trail_mem hp)
lemma start_run (x h) (g:W.Tapped F z T):
   W.Run T x h z univ ∅ z:=
 ⟨by simpa [trail],fun _=> ((W.grains _ _).e_all _).symm⟩
lemma Run.cut (r:W.Run T x h z U s w) (p:Path U s)
   (ok:IsCut U f.u f.b) {l r'}
   (b:W.Branch (trail T x h s) x h f w l r'):
   W.Run T x h z (U∩ f.side) (insert f s) l:=by
 refine ⟨?_,fun {y a} hy=> ?_⟩
 · rw [trail_insert]; exact b.left.insert b.left_line
 · exact ((W.grains y F).left ok
    (((trail_keeps b.left).insert b.left_steep).band (p.cut f ok)
     (b.left.on_axis (trail_mem hy)).eval)
    (((trail_keeps b.right).insert b.right_steep).band (p.cut f.flip ok.flip)
     (b.right.on_axis (trail_mem hy)).eval)
    ((b.add (trail_mem hy)).trans (r.val hy))).symm
lemma execute (p:Path U s) (ax:axis F x h∈ T) (g:W.Tapped F z T):
  ∃ w,W.Run T x h z U s w:=by
 induction p with
 | start=> exact ⟨_,start_run x h g⟩
 | cut p f ok ih=>
  obtain ⟨w,r⟩:=ih
  obtain ⟨l,r',b⟩:=split r.trail_ok (trail_mem ax) f
  exact ⟨_,r.cut p ok b⟩
lemma contraction (W:World S v α) (x) (F:Frame S) {U}
  (hU:IsCell U) (a): ‖W.e x F U a‖ ≤ ‖a‖ :=by
 obtain ⟨z,hz,rfl⟩:=W.exists_eval x a
 refine exp_test (norm_nonneg _) fun b hb=> ?_
 obtain ⟨s,p⟩:=path hU
 have ax:=Finset.mem_singleton_self (axis F x b)
 obtain ⟨w,r⟩:=execute (W:=W) (z:=z) p ax
  (tapped_singleton.mpr (by rw [plot_axis]; exact hz.tap hb))
 rw [← r.val ax]
 exact (r.tapped.on_axis ax).norm_le
def room (W:World S v α) (x):Room S L (W.A x) where
 act:=W.action x
 contraction:=W.contraction x
 unit:=W.norm_unit x
 power:=W.power x
 ultra:=W.ultra x
lemma Tap.lower_bound (hU:IsCell U) (hz:W.Eval x z)
  {u:F.M} (tap:W.Tap z (rod (F.site u) a))
  (d:ℝ) (hd: ∀ k∈ U,d+x*k.fst≤ a+⟪u,k⟫):
  ‖W.e x F U (W.val x z)‖ ≤ exp (-d):=by
 obtain ⟨b,hb⟩:=hz
 obtain ⟨s,p⟩:=path hU
 have g:W.Tapped F z {rod u a}:=tapped_singleton.mpr tap
 have ax:=Finset.mem_insert_self (axis F x b) ({rod u a}:Lines F)
 obtain ⟨w,r⟩:=execute p ax (g.with_axis hb)
 rw [← r.val ax]
 have tw:W.Tap w (rod (F.site u) a):=r.tapped (rod u a) (by simp)
 rw [← p.eq] at hd
 exact r.keeps.guard.transport (r.tapped.on_axis ax).eval (by rw [p.eq]; exact p.dichotomy)
  tw.weak d hd
lemma joint (p:Path U s) (hx:W.Eval x z) (hy:W.Eval y z):
  ∃ w,W.Keeps w x s∧
   W.Eval x w∧ W.val x w= W.e x F U (W.val x z)∧
   W.Eval y w∧ W.val y w= W.e y F U (W.val y z):=by
 obtain ⟨a,hx⟩:=hx
 obtain ⟨b,hy⟩:=hy
 have g:W.Tapped F z {axis F y b}:=tapped_singleton.mpr (by rwa [plot_axis])
 let T:=({axis F x a,axis F y b}:Lines F)
 have ax:axis F x a∈ T:=by simp [T]
 have ay:axis F y b∈ T:=by simp [T]
 obtain ⟨w,r⟩:=execute p ax (g.with_axis hx)
 exact ⟨w,r.keeps,(r.tapped.on_axis ax).eval,r.val ax,(r.tapped.on_axis ay).eval,r.val ay⟩
lemma transport_bound (hx:W.Eval x z) (hy:W.Eval y z) (hU:IsCell U)
  {a} (ha: ‖W.e x F U (W.val x z)‖ ≤ exp (-a))
  {b} (hb: ∀ k∈ U,b+(y-x)*k.fst≤ a):
  ‖W.e y F U (W.val y z)‖ ≤ exp (-b):=by
 obtain ⟨s,p⟩:=path hU
 obtain ⟨w,g,ex,hx,ey,hy⟩:=joint p hx hy
 rw [← hx] at ha; rw [← hy]
 have h:=ex.weak ha
 rw [← site_core F] at h
 refine g.guard.transport ey (by rw [p.eq]; exact p.dichotomy) h b ?_
 rw [p.eq]
 intro k hk
 rw [real_inner_smul_left,Frame.inner_H]
 linarith only [hb k hk]
lemma transport (hx:W.Eval x z) (hy:W.Eval y z) (hU:IsCell U)
  {d} (hd: ∀ k∈ U,(y-x)*k.fst≤ d):
  ‖W.e y F U (W.val y z)‖ ≤ exp d* ‖W.e x F U (W.val x z)‖ :=by
 refine exp_close (P:=fun r=> _≤ exp d* r) (norm_nonneg _)
  (isClosed_le continuous_const (continuous_const.mul continuous_id')) fun a ha=> ?_
 rw [← Real.exp_add,show d+ -a= -(a-d) by ring]
 exact transport_bound hx hy hU ha.le (fun k hk=> by linarith only [hd k hk])
end World
end OAI.NumberTheory.RankCircuits.Virtual
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth ScaleSeq Square Igneous Freeze HX Pas
namespace Assembly.Cab
variable [PlaceAPI] {z:Archive} {p:HPrime}
variable {X:z.main.H.Obj} (F:Cab z) (K:Deck z p X)
set_option synthInstance.maxSize 2048 in
def hum (g:Gear) (j:ℤ) (i:Fin 12) (b:(NSA.fixed ℤ)):X.Aut:=
 F.ride K g j i (iconst _ b)
namespace Boiler
variable {F K} (B:Boiler F K)
set_option synthInstance.maxSize 2048 in
structure Pitch (g:Gear) (step:ℤ→ (NSA.fixed ℝ)) (θ C:ℝ):Prop where
 cap:OAI.NumberTheory.RankCircuits.Growth.Grow (pasFuel) (p.num) (1)
 phase:HasSt (((traceP z.E p):(NSA.fixed ℝ))/hsqrt p.num) (2* Real.cos θ)
 pos j:0< step j
 rise j:step (j+1)= hsqrt p.num* step j
 range j:OAI.NumberTheory.RankCircuits.Growth.Grow (pasFuel) (1/ step j) (g.radius)
 node j:OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (volExtra* step j) (1)
 rate:0≤ C
 speed (j) (hj:0< j∨ g= .rollers) (b:(NSA.fixed ℤ)) (hb:OAI.NumberTheory.RankCircuits.Growth.Grow (2) (b* step j) (1)):
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (2) (((F.hum K g j 2 b• (B.steam)).nd (B.steam)).val) (std C* |b* step j|)
namespace Pitch
variable {B} {g:Gear} {step:ℤ→ (NSA.fixed ℝ)} {θ C:ℝ} (h:B.Pitch g step θ C)
include h
variable {b:(NSA.fixed ℤ)}
set_option synthInstance.maxSize 2048 in
lemma tiny (j):OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (step j) (1):=by
 refine Grow.trans_much (Grow.of_abs_le ?_) (h.node j)
 rw [abs_of_pos (h.pos j)]
 exact (le_mul_of_one_le_left (h.pos j).le (one84 twoSize_volExtra.pos)).trans (le_abs_self _)
set_option synthInstance.maxSize 2048 in
lemma fits {j} (hb:OAI.NumberTheory.RankCircuits.Growth.Grow (2) (b* step j) (1)):g.Fits b:=by
 unfold Pas.Gear.Fits
 have t:=(Grow.weaken hb).mul (h.range j)
 rwa [one_mul,one_div,mul_inv_cancel_right₀ (h.pos j).ne'] at t
set_option synthInstance.maxSize 2048 in
lemma coeff:OAI.NumberTheory.RankCircuits.Growth.Grow (2) (((-(traceP z.E p):(NSA.fixed ℤ)):(NSA.fixed ℝ))) (p.num):=by
 rw [hintCast_neg]
 have a:=(trop_hsqrt p.num).2.trans (max_eq_left p.num_pos.le)
 have c:1≤hsqrt p.num:=by nlinarith [p.num_two_le,(trop_hsqrt p.num).1]
 have m:=h.phase.bdd.mul (Grow.refl (hsqrt p.num))
 rw [div_mul_cancel₀ _ (zero_lt_one.trans_le c).ne',one_mul] at m
 refine (Grow.of_abs_le (abs_neg _).le).trans (m.trans (Grow.of_abs_le ?_))
 rw [abs_of_nonneg (trop_hsqrt p.num).1,abs_of_pos p.num_pos]
 nlinarith
set_option synthInstance.maxSize 2048 in
lemma capP:OAI.NumberTheory.RankCircuits.Growth.Grow (pasFuel) ((((p.nat:(NSA.fixed ℤ))):(NSA.fixed ℝ))) (1):=by rw [hintCast_hnatCast]; exact h.cap
set_option synthInstance.maxSize 2048 in
lemma capA:OAI.NumberTheory.RankCircuits.Growth.Grow (pasFuel) (((-(traceP z.E p):(NSA.fixed ℤ)):(NSA.fixed ℝ))) (1):=(Grow.weaken h.coeff).trans h.cap
set_option synthInstance.maxSize 2048 in
lemma speed_all (j) (hj:0< j∨ g= .rollers) (i)
  (hb:OAI.NumberTheory.RankCircuits.Growth.Grow (2) (b* step j) (1)):
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (2) ((((F.hum K g) j i b• (B.steam)).nd (B.steam)).val) (std C* |b* step j|):=by
 have e:OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (2) (((F.hum K g) j i b• (B.steam)).nd (B.steam)) (((F.hum K g) j 2 b• (B.steam)).nd (B.steam)):=by
  cases g
  · unfold hum; simp only [ride]; exact AlmostEq.refl _
  · have r:=retie_nd (K.retag_tuned F.torch (std j)) B.linen vol_volLong
     (F.axle i) (F.axle 2) (h.fits hb)
    unfold hum; simp only [ride]
    exact fun k=> r (Grow.weaken k)
 have u:AlmostEq (2:fixed ℝ) (((F.hum K g) j i b• B.steam).nd B.steam).val
    (((F.hum K g) j 2 b• B.steam).nd B.steam).val:=e
 exact AlmostLE.trans (AlmostEq.le u) (h.speed j hj b hb)
set_option synthInstance.maxSize 2048 in
private lemma hum_tiny (j) (hj:0< j∨ g= .rollers) (i)
  (hb:OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (b* step j) (1)):Mist 2 ((F.hum K g) j i b• (B.steam)) (B.steam):=by
 have a:=h.speed_all j hj i (b:=b) (Much.grow hb)
 have u:Much 2 (std C* |(b:fixed ℝ)* step j|) 1:=by
  rw [mul_comm]
  exact Much.mul_bounded (Grow.trans_much (Grow.of_abs_le (abs_abs _).le) hb) (HasSt.of_std C).bdd
 let x:=((F.hum K g) j i b• B.steam).nd B.steam
 have e:Much 2 x.val 1:=by
  refine Grow.trans_much (Grow.of_abs_le ?_) (Much.add a u)
  rw [abs_of_nonneg (show 0≤x.val from HX.Obj.Flag.nd_nonneg ..)]
  exact (sub_le_iff_le_add.mp (le_max_left _ _)).trans (le_abs_self _)
 exact e
set_option synthInstance.maxSize 2048 in
private lemma note (j) (hj:0< j∨ g= .rollers) {i} (hi:i< 8)
  {d:(NSA.fixed ℤ)} (hd:OAI.NumberTheory.RankCircuits.Growth.Grow (2) ((d:(NSA.fixed ℝ))) (p.num)):
  Mist 2 (F.ride K g j i (d• hpNode F.keys)• (B.steam)) (B.steam):=by
 apply B.ride_node g j hi ((Grow.weaken hd).trans h.cap)
 intro n
 refine h.hum_tiny j hj i ?_
 rw [hintCast_mul,hintCast_hnatCast]
 have k:0≤ (hval n:(NSA.fixed ℝ))∧ (hval n:(NSA.fixed ℝ))< volExtra:=by
  exact ⟨trop_hnatCast _,hnatCast_lt.mpr (vl84 n)⟩
 have a:=h.node (j+1+1)
 rw [h.rise (j+1),h.rise j,← mul_assoc (hsqrt p.num),← sq,(trop_hsqrt p.num).2,max_eq_left p.num_pos.le,
  ← mul_assoc,mul_comm (volExtra:fixed ℝ)] at a
 have n:Grow 2 (hval n:fixed ℝ) (volExtra:fixed ℝ):=Grow.of_abs_le
  ((abs_of_nonneg k.1).le.trans (k.2.le.trans (le_abs_self _)))
 exact Grow.trans_much ((hd.mul n).mul (Grow.refl _)) a
variable {i o r:Fin 12}
set_option synthInstance.maxSize 2048 in
private lemma warm_trine (j) (hj:0< j∨ g= .rollers) (v:Voices i o r)
  (hb:g.Fits b):Mist 2 (F.trine K g j i o r (iconst _ b)• (B.steam)) (B.steam):=by
 refine B.extrap j h.capP h.capA v
  (h.note j hj v.hi (by rw [hintCast_hnatCast]; exact Grow.refl _))
  (h.note (j+1) (hj.imp (by omega) id) v.ho h.coeff)
  ?_ hb
 simpa only [one_smul] using h.note (j+2) (hj.imp (by omega) id) v.hr
  (d:=1) (by rw [hintCast_one]; exact Grow.of_abs_le (by rw [abs_one,abs_of_pos p.num_pos]; exact one_le_two.trans p.num_two_le))
set_option synthInstance.maxSize 2048 in
lemma fundamental (j) (v:Voices i o r) (hb:g.Fits b):
  Mist 2 ((F.hum K g) j i (((p.nat:(NSA.fixed ℤ)))*b)• (F.hum K g) (j+1) o (-(traceP z.E p)*b)• (F.hum K g) (j+2) r b• (B.steam)) (B.steam):=by
 have c (d):d• iconst z.Spect b= iconst _ (d*b):=by
  apply arr_ext; intro i; rw [s84,iconst_apply,iconst_apply]
 unfold hum
 rw [← c, ← c, ← mul_smul, ← mul_smul]
 change Mist 2 (F.trine K g j i o r (iconst _ b)• (B.steam)) (B.steam)
 cases g with
 | rollers=> exact h.warm_trine j (.inr rfl) v hb
 | direct=>
  rw [F.trine_direct,triple_tag _ K.test _ (std 1),← F.trine_direct K 1 i o r]
  exact h.warm_trine 1 (.inl (by decide)) v hb
set_option synthInstance.maxSize 2048 in
lemma axis (j) {r r' :Fin 12} (hr:r< 8) (hr' :r'< 8) (hb:g.Fits b):
  Mist 2 ((F.hum K g) j r b• (B.steam)) ((F.hum K g) j r' b• (B.steam)):=by
 obtain ⟨i,o,v,v'⟩: ∃ i o,Voices i o r∧ Voices i o r' :=by
  let i:Fin 12:=if r≠ 0∧ r'≠ 0 then 0 else if r≠ 1∧ r'≠ 1 then 1 else 2
  let o:Fin 12:=if r≠ 3∧ r'≠ 3 then 3 else if r≠ 4∧ r'≠ 4 then 4 else 5
  have m:i< 3∧ i≠ r∧ i≠ r' :=by unfold i; split_ifs<;> omega
  have n:3≤ o∧ o< 8∧ o≠ r∧ o≠ r' :=by unfold o; split_ifs<;> omega
  exact ⟨i,o,
   ⟨by omega,n.2.1,hr,by omega,m.2.1,n.2.2.1⟩,
   ⟨by omega,n.2.1,hr',by omega,m.2.2,n.2.2.2⟩⟩
 obtain ⟨j,rfl⟩: ∃ k,j= k+2:=⟨j-2,by omega⟩
 exact Mist.unsmul _ (Mist.unsmul _
  ((h.fundamental j v hb).trans (h.fundamental j v' hb).symm))
end Pitch
section
variable {g:Gear} {i o:Fin 12} {b:(NSA.fixed ℤ)}
set_option synthInstance.maxSize 2048 in
lemma hum_comm {b c} (hi:i< 8) (ho:o< 8) {j j'} (e:j=j'∨ i≠o)
  (hb:g.Fits b) (hc:g.Fits c):Commute ((F.hum K g) j i b) ((F.hum K g) j' o c):=
 (Ribbon.const hb).ride_comm K (.const hc) hi ho e
set_option synthInstance.maxSize 2048 in
lemma hum_add {b c} (hi:i< 8) (j) (hb:g.Fits b) (hc:g.Fits c):
  Mist 2 ((F.hum K g) j i b• (F.hum K g) j i c• (B.steam)) ((F.hum K g) j i (b+c)• (B.steam)):=by
 unfold hum
 rw [← mul_smul,show iconst z.Spect (b+c)= iconst _ b+ iconst _ c by apply arr_ext; intro s; rw [a84,iconst_apply,iconst_apply,iconst_apply]]
 exact B.ride_add (.const hb) (.const hc) j hi
set_option synthInstance.maxSize 2048 in
lemma hum_neg (hi:i< 8) (j) (hb:g.Fits b):
  Mist 2 ((F.hum K g) j i b• (F.hum K g) j i (-b)• (B.steam)) (B.steam):=by
 have u:=B.hum_add hi j hb hb.neg
 unfold hum at u ⊢
 rwa [add_neg_cancel,
  z84 _,ride_zero,one_smul] at u
end
omit [PlaceAPI] in
set_option synthInstance.maxSize 2048 in
private lemma swap {s t:X.Aut} (e:Commute s t) (Z:X.Flag):
 s• t• Z= t• s• Z:=by rw [← mul_smul,e.eq,mul_smul]
namespace Pitch
variable {B} {g:Gear} {step:ℤ→ (NSA.fixed ℝ)} {θ C:ℝ} (h:B.Pitch g step θ C)
include h
variable {b:(NSA.fixed ℤ)}
set_option synthInstance.maxSize 2048 in
lemma relation (j) {i o r} (v:Voices i o r) (hb:g.Fits b):
  Mist 2 ((F.hum K g) j i (((p.nat:(NSA.fixed ℤ)))*b)• (B.steam)) ((F.hum K g) (j+1) o ((traceP z.E p)*b)• (F.hum K g) (j+2) r (-b)• (B.steam)):=by
 have p₁:=hb.mul h.capP
 have p₂:=hb.mul h.capA
 rw [show (traceP z.E p)*b= -(-(traceP z.E p)*b) by ring]
 apply Mist.unsmul ((F.hum K g) (j+2) r b)
 apply Mist.unsmul ((F.hum K g) (j+1) o (-(traceP z.E p)*b))
 rw [swap (hum_comm v.hi v.hr (.inr v.ir) p₁ hb).symm,
   swap (hum_comm v.hi v.ho (.inr v.io) p₁ p₂).symm,
   swap (hum_comm v.ho v.hr (.inr v.opr) p₂.neg hb).symm]
 exact (h.fundamental j v hb).trans
  ((((B.hum_neg v.hr _ hb).smul _).smul _).trans (B.hum_neg v.ho _ p₂)).symm
end Pitch
end Boiler
end Assembly.Cab
end OAI.NumberTheory.RankCircuits
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Ballet
open NSA ScaleSeq Growth HX Square Assembly Pas Sticky St
open Prism (lane)
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {κH:HX.Sig G} {H:HX G κH} {t:Roof G} {w:Curve C H t}
 {V:C.Obj} {V' :HPrime→ H.Obj} {a:w.Bundle V V'}
variable {d:Recipe} {q:Strip} {ε:(NSA.fixed ℝ)}
variable {p:Play d q ε V} {z:G.R} {m K:ℝ}
open Velo Arena
section
variable (d q)
set_option synthInstance.maxSize 2048 in
def content (j:ℕ) (f:Sticky.Label) (i:Bin) (l:lane):Velo.Label:=
 fun v=> q.δ d* (f i (σ d q l* v.1) (air d q l)-
  (riff j i+ d.η* air d q l)* (σ d q l* v.1))
end
namespace Fit
variable (hp:Fit p z K)
set_option synthInstance.maxSize 2048 in
def Labelled (j:ℕ) (a:ℝ) (f:Sticky.Label) (i:Bin) (X:V.Flag):Prop:=
 ∃ L,Shows p z X L∧ ∀ l,hp.Read a (content d q j f i l) (L l)
namespace Labelled
variable {hp} {j:ℕ} {a b:ℝ} {f g:Sticky.Label} {i:Bin} {X Y:V.Flag}
variable (x:hp.Labelled j a f i X)
include x
set_option synthInstance.maxSize 2048 in
lemma ui:X.unitPt.UI p.y.base.unitPt:=
 let ⟨_,showX,h⟩:=x
 showX.ui (hp.base p.live_y) (fun l=> (h l).ui)
set_option synthInstance.maxSize 2048 in
lemma inf (y:hp.Labelled j a g i Y):
  hp.Labelled j a (f⊓g) i (X⊓Y):=by
 obtain ⟨_,sx,h⟩:=x; obtain ⟨_,sy,k⟩:=y
 refine ⟨_,sx.inf sy,fun l=> ((h l).inf (k l)).congr fun v=> ?_⟩
 simp only [content,Pi.inf_apply]
 rw [inf_sub,mul_min_of_nonneg _ _ (q.δ_pos d).le]
set_option synthInstance.maxSize 2048 in
lemma sup (y:hp.Labelled j a g i Y):
  hp.Labelled j a (f⊔g) i (X⊔Y):=by
 obtain ⟨_,sx,h⟩:=x; obtain ⟨_,sy,k⟩:=y
 refine ⟨_,sx.sup sy,fun l=> ((h l).sup (k l)).congr fun v=> ?_⟩
 simp only [content,Pi.sup_apply]
 rw [sup_sub,mul_max_of_nonneg _ _ (q.δ_pos d).le]
set_option synthInstance.maxSize 2048 in
lemma mid (y:hp.Labelled j a g i Y):
  hp.Labelled j a (halfSum f g) i (X.seg Y (std (1/2:ℝ))):=by
 obtain ⟨_,sx,h⟩:=x; obtain ⟨_,sy,k⟩:=y
 refine ⟨_,sx.seg sy _,fun l=> ((h l).seg (k l) half).congr fun v=> ?_⟩
 unfold content halfSum; ring
set_option synthInstance.maxSize 2048 in
lemma order (y:hp.Labelled j b g i Y)
  (le: ∀ v w, |w| ≤ 1→ f i v w+ |b-a| ≤ g i v w):
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (X.ntail Y 0) (1):=by
 obtain ⟨_,sx,h⟩:=x; obtain ⟨_,sy,k⟩:=y
 have o:=(sx.tail_sq sy 0 (Grow.zero _)).tiny fun l=> by
  have z:=(h l).order (k l) fun v=> by
   unfold content
   rw [← mul_add]
   exact mul_le_mul_of_nonneg_left (by
    linarith [le (σ d q l* v.1) _ (air_abs d q l)]) (q.δ_pos d).le
  rw [pow_two]
  exact Much.mul_bounded z (Much.grow z)
 intro e
 apply o
 rw [pow_two]
 simpa only [one_mul] using Grow.mul e e
set_option synthInstance.maxSize 2048 in
lemma trace (y:hp.Labelled j a g i Y) {X' Y' f' g'}
  (x' :hp.Labelled j b f' i X') (y' :hp.Labelled j b g' i Y')
  (eq:f-g=f'-g'):
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (2) (X.ntr-Y.ntr) (X'.ntr-Y'.ntr):=by
 obtain ⟨_,sx,h⟩:=x; obtain ⟨_,sy,k⟩:=y
 obtain ⟨_,sx',h'⟩:=x'; obtain ⟨_,sy',k'⟩:=y'
 refine (sx.tr.sub sy.tr).cmp (sx'.tr.sub sy'.tr) fun l=> ?_
 apply (((h l).trace (k l)).eq ((h' l).trace (k' l))).mp
 congr 2
 funext v
 have e:=congrFun (congrFun (congrFun eq i) (σ d q l* v.1)) (air d q l)
 simp only [Pi.sub_apply] at e
 unfold content
 linear_combination q.δ d* e
end Labelled
set_option synthInstance.maxSize 2048 in
lemma accuracy {e:ℝ} (ep:0< e):
  ∃ c> 0, ∀ {j a f g i X Y},
   hp.Labelled j a f i X→ hp.Labelled j a g i Y→
   (∀ v w, |w| ≤ 1→ |f i v w- g i v w| ≤ c*(1+v^2))→
   Span X Y e:=by
 obtain ⟨c,pos,h⟩:=hp.control ep
 refine ⟨c,pos,?_⟩
 rintro j a f g i X Y ⟨_,sx,x⟩ ⟨_,sy,y⟩ le
 refine sx.span sy fun l=> h (x l) (y l) (fun v=> ?_)
 have t:=le (σ d q l* v.1) _ (air_abs d q l)
 rw [mul_pow,(σ_sign d q l).square,one_mul] at t
 unfold content
 rw [← mul_sub,abs_mul,abs_of_pos (q.δ_pos d),sub_sub_sub_cancel_right]
 exact mul_le_mul_of_nonneg_left t (q.δ_pos d).le
set_option synthInstance.maxSize 2048 in
lemma strand (j k) (A:Card) {a} (nn:0≤ a) (i):
  hp.Labelled j a (A.stripe k) i (p.pose j k p.y A a i):=by
 refine ⟨_,hp.pose p.live_y _ _ _ _ _,fun l=> ?_⟩
 refine ((hp.draw_line (timing_st d q j k i l)).shift (mix_st d q _ _ l)).congr
  (fun v=> ?_) |>.read nn
 unfold content Card.stripe
 ring
end Fit
end OAI.NumberTheory.RankCircuits.Ballet
end
end
end
