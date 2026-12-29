import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D040
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
-- Selected terms adapted from Yao Xu, cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Apex
open Wind Set
variable {ι:Type} [Fintype ι] {A:Problem ι}
namespace Hop.Cert
variable (C:Cert A)
variable (h:ℝ)
def prism:Prism A where
 G:=grouping A
 T:=C.tint h
 K:=A.Y
 F:=C.facet h
lemma fuel (y:A.Y):
  (C.facet h y).fuel= ∑ᶠ i:C.fiber y,C.a h i.1:=by
 change (∑_:Fin 1,∑j:(C.chunk y).Lane,C.a h (C.idAt j))=_
 rw [Fin.sum_univ_one,Works.row]
lemma fuel_sum:
  (∑ᶠ y,(C.facet h y).fuel)=
   (1-4*C.q)*h* ∑ᶠ i,(C.K i).mass:=by
 simp_rw [fuel]
 rw [mul_finsum,←finsum_comp_equiv (Equiv.sigmaFiberEquiv C.y)]
 let:=Fintype.ofFinite A.Y
 let:=Fintype.ofFinite C.I
 simp only [fiber,finsum_eq_sum_of_fintype,Fintype.sum_sigma]
 rfl
lemma single (y:A.Y):Subsingleton (C.chunk y).Col:=
 inferInstanceAs (Subsingleton (Fin 1))
variable {C h}
lemma Works.light {r:ℝ} (g:C.Works h) (hr:r≤C.claim):Light A r:=by
 refine ⟨C.prism h,g.hue,g.cert.range,fun _ _ _=>Iff.rfl,g.facet_good,?_,?_,?_⟩
 · intros;exact ⟨rfl,rfl⟩
 · intro a b c i j r i' r' j' X Y Z he _ _ _ _ _ _
   refine ⟨zero_add _,fun _=>?_⟩
   obtain ⟨e,f⟩:=g.cert.diagonal (C.idAt (y:=a) j) (C.idAt (y:=c) j') b he
   have t:a=c:=((location (y:=a) j).symm.trans
    (congrArg _ e)).trans (location j')
   have hb:a=b:=(location (y:=a) j).symm.trans f
   clear f
   subst b
   subst a
   exact ⟨rfl,rfl,heq_of_eq ((C.single c).allEq i i'),
    heq_of_eq ((C.single c).allEq r r'),
    heq_of_eq ((C.lane c).injective (Subtype.ext e))⟩
 · dsimp [prism,tint]
   rw [fuel_sum]
   have nn:0≤ ∑ᶠ i,(C.K i).mass:=finsum_nonneg fun _=>(Sector.mass_pos _).le
   refine (mul_le_mul_of_nonneg_right hr g.pos.le).trans ?_
   rw [claim]
   calc
    _≤(1-1000*C.q)*(1-4*C.q)*Real.log 2*(∑ᶠ i,(C.K i).mass)*h:=by
     have:=g.pos
     gcongr
     nlinarith only [g.cert.δ_pos,g.cert.δ_le,sq_nonneg C.q]
    _=_:=by ring
end Hop.Cert
theorem Hop.Activates.light {r:ℝ} (h:Hop.Activates A 1 r):Light A r:=by
 obtain ⟨C,g,h⟩:=h
 obtain ⟨_,w⟩:=g.works
 exact w.light h
end OAI.NumberTheory.EllipticRank.Apex
end
end
noncomputable section
section
namespace OAI.NumberTheory.RankCircuits.Assembly
open NSA Growth HX HX.Obj Square Igneous Freeze VF
section
open ScaleSeq
private lemma later71 {s:Slot} {g k:Scale} (h:s.Good g) (e:g≤k):s.Good k:=
 ⟨⟨h.1.1.mono e,h.1.2.1.mono e,h.1.2.2.mono e⟩,h.2.1.mono e,h.2.2.mono e⟩
private lemma small71 {x:fixed ℝ} (h:Grow 2 x (Q 100000)⁻¹):Much 2 x 1:=by
 intro q
 have c:Grow 2 1 (Q 100000)⁻¹:=Grow.trans q h
 apply (Q_large 100000).2
 simpa only [one_mul,inv_mul_cancel₀ (Q_pos 100000).ne'] using c.mul (Grow.refl (Q 100000))
private lemma cash71:0<testCap:=mul_pos (by norm_num) (Q_pos _)
private lemma large71:Much 2 1 testCap:=
 Much.trans_grow (Q_large 30000).2 (Grow.of_abs_le (by
  rw [abs_of_pos (Q_pos _),abs_of_pos cash71]
  unfold testCap
  linarith [Q_pos 30000]))
private lemma mod71:deskScale.Mod testCap:=by
 have c:deskScale.Mod 100:=Scale.mod_iff.mpr ⟨7,by
  rw [abs_of_pos (by norm_num:(0:fixed ℝ)<100)]
  exact (show (100:fixed ℝ)≤2^7 by norm_num).trans (pow_le_pow_left₀ (by norm_num) deskScale.two_le _)⟩
 exact c.mul (QS_cmp 30000).2
private lemma twice71:deskScale.Mod (2*testCap):=by
 have t:deskScale.Mod 2:=Scale.mod_iff.mpr ⟨1,by
  rw [abs_of_pos zero_lt_two,pow_one]
  exact deskScale.two_le⟩
 exact t.mul mod71
private lemma half71:couponCap≤testCap/2:=by
 have h:=Q_strictMono.monotone (by decide:1500≤30000)
 unfold couponCap testCap
 linarith [Q_pos 30000]
end
variable [PlaceAPI] {z:Archive}
open Param
set_option synthInstance.maxSize 2048 in
omit [PlaceAPI] in
theorem Param.charge_panel (z:Archive) (p:Param):
  (p.panel (Dot z.E)).charge+L z.rankR p=J z.rankR p:=by
 rw [J_eq]
 change (Panel.diag _ _ (fun _=>_)).charge+_=_
 simp only [Panel.charge_const,Dot,Fintype.card_fin]
 rfl
namespace Cab
variable (F:Cab z)
set_option synthInstance.maxSize 2048 in
def sky (s:Slot) (p:Param):=(F.orbit s (std p)).unitPt
set_option synthInstance.maxSize 2048 in
def halo (s:Slot) (u:ℝ) (p:Param):=(F.frame s u p).unitPt
variable {s:Slot}
set_option synthInstance.maxSize 2048 in
theorem halo_zero (h:z.main.Live s):F.halo s 0= F.sky s:=by
 funext p;rw [halo,F.frame_zero h,sky]
set_option synthInstance.maxSize 2048 in
theorem halo_own (h:z.main.Live s) (p):
 F.halo s p.θ p= F.owned s (aim s p.θ) p:=by rw [halo,F.frame_self h,owned]
set_option synthInstance.maxSize 2048 in
theorem halo_move (u) (p):
  F.halo s u p=view (F.rod s (aim s u)) (F.sky s (p.shear (-u))):=
 (view_unitPt ..).symm
set_option synthInstance.maxSize 2048 in
theorem halo_short (g:Short z.rankR (F.sky s)) (u):Short z.rankR (F.halo s u):=by
 intro p q
 rw [halo_move,halo_move,Arena.Obj.Iso.d,←ρ_shear _ p q (-u)]
 exact g _ _
variable {F}
set_option synthInstance.maxSize 2048 in
theorem halo_tails (g: ∀p q,(F.sky s p).UI (F.sky s q)) (u p q):
   (F.halo s u p).UI (F.halo s u q):=by
 rw [halo_move,halo_move]
 constructor<;> intro a pos big<;>rw [Arena.Obj.Iso.tail]
 · exact (g ..).pos pos big
 · exact (g ..).neg pos big
variable [SQ.Passage] [SQ.PassagePlus]
set_option synthInstance.maxSize 2048 in
theorem rig
   (coup:F.Coupons) (gg:F.Gauges) (l:F.Lease) (h:Needle s)
   (short:Short z.rankR (F.sky s))
   (ui: ∀p q,(F.sky s p).UI (F.sky s q)):
   Rig z.rankR (F.halo s) (voucher z s (z.main.X s).volumeUnit testCap):=by
 have live:z.main.Live s:=z.main.live
   (later71 h.good (ScaleSeq.QS_strictMono.monotone (by decide:100000≤200000000))).1
 have k:=CalSlot.needle (z:=z) h
 have c:=coup.needle h (k.rent F l)
 have gentle:=h.gentle (z:=z)
 refine Thin.rig (a:=z.torque.body s 0) (b:=testCap)
   ⟨⟨gentle.quiet,large71,cash71,
      mod71.mono (ScaleSeq.QS_strictMono.monotone (by decide:30000≤300000000)),
      k.floor (mul_pos zero_lt_two cash71) twice71⟩,
     z.rankR_pos,F.halo_short short,halo_tails ui,?_,?_,?_⟩
 · intro p hp t ht
   have e:(step z.rankR p t).θ= p.θ:=rfl
   rw [←e,F.halo_own live,e]
   exact c.ray p hp _ (phase_aim h _) t ht
 · intro p
   have e:=c.recover p _ (phase_aim h _)
   rw [one_mul,Param.charge_panel] at e
   rw [F.halo_own live]
   exact e.refine (test:=fun X=>X.box (testCap/2)) (fun _ b=>Flag.box.mono b half71)
 · rw [F.halo_zero live]
   exact gg.needle h
set_option synthInstance.maxSize 2048 in
theorem shelter (gg:F.Gauges) (h:Limp s)
   (sh:Sheet z.rankR (F.sky s)):
   Shelter (z.torque.body s 0) z.rankR (F.sky s):=by
 have g:=h.gentle (z:=z)
 have live:z.main.Live s:=z.main.live
   (later71 h.1 (ScaleSeq.QS_strictMono.monotone (by decide:90000≤200000000))).1
 refine ⟨z.rankR_pos,g.quiet,sh,?_,?_⟩
 · intro p hp
   have e:(p.panel (Dot z.E)).charge=J z.rankR p:=by
    rw [←Param.charge_panel,L,hp];ring
   have t:=F.ticket_ret p
   rw [e] at t
   rw [sky,F.orbit_zero live ((Pin27.mapStd Param.θ p).trans (congrArg std hp))]
   exact g.safe t
 · obtain ⟨c,k⟩:=gg.limp h
   refine ⟨c,fun p r hr=>?_⟩
   rw [sky,F.orbit_zero live (Pin27.mapStd Param.θ {p with θ:=0}),
    show std { p with θ:=0 }=HParam.shear (std p) (std (-p.θ)) by
     refine Eq.trans ?_ (Pin27.mapStd₂ Param.shear p (-p.θ)).symm
     simp [Param.shear],
    F.lamp_shear]
   exact k p r hr
end Cab
end OAI.NumberTheory.RankCircuits.Assembly
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof
open Config Clock Filter
open scoped Topology NumberField
variable {S:Scene} {K:Type} [Field K] [NumberField K] {C:Costs S K}
variable {Ω Ω' α β:Type}
open Spectrum
variable {v:FinPlace K}
abbrev Exams (S:Scene) (v:FinPlace K) (Ω:Type):=
 Multiset (ATest S (Cp v.1) Ω)
structure Session (S:Scene) (v:FinPlace K) (Ω:Type) where
 c:Config S K Ω
 ts:Exams S v Ω
theorem Session.ext {S:Scene} {K:Type} [Field K] [NumberField K] {v:FinPlace K} {Ω:Type} {x y:Session S v Ω}
  (h0:x.c=y.c) (h1:x.ts=y.ts):x=y:=by
 cases x
 cases y
 simp_all
namespace Session
variable {x y z:Session S v Ω} {y' :Session S v Ω'} {h:ℝ} {a:Ω→α}
omit [NumberField K] in
structure Open (x:Session S v Ω) (h:ℝ) (a:Ω→α):Prop where
 valid:Spectrum.Valid x.c x.ts
 held:x.c.Holds (S.core h) a
def Sub (x y:Session S v Ω):Prop:=
 (∃d,y.c=x.c+d)∧(∃us,y.ts=x.ts+us)
structure Grows (x:Session S v Ω) (f:Ω'→Ω) (m:ℝ) (y:Session S v Ω'):Prop where
 surj:Function.Surjective f
 cfg: ∃d,y.c=Config.pull f (Config.shift m x.c)+d
 exams: ∃us,y.ts=(x.ts.map (ATest.shift m)).map (ATest.pull f)+us
def ask (x:Session S v Ω) (us:Exams S v Ω):Session S v Ω:=⟨x.c,x.ts+us⟩
def put (x:Session S v Ω) (c:Config S K Ω):Session S v Ω:=⟨x.c+c,x.ts⟩
abbrev valid (x:Session S v Ω):=Spectrum.Valid x.c x.ts
section
omit [NumberField K]
lemma Open.comp (hx:x.Open h a) (f:α→β):x.Open h (f∘a):=
 ⟨hx.valid,hx.held.comp f⟩
lemma Open.word (hx:x.Open h a) (u:Word S (Cp v.1) α):
  (u.map a).All (x.c.Holds (S.core h)):=
 (Word.all_map ..).mpr (Word.all_of_forall (fun _=>hx.held.comp _) _)
lemma Open.grows {f m} (hx:x.Open h a) (g:x.Grows f m y') (vy:y'.valid):
  y'.Open (h+m) (a∘f):=by
 obtain ⟨d,hc⟩:=g.cfg
 refine ⟨vy,?_⟩
 rw [hc, ←Scene.shift_core]
 exact ((hx.held.shift m).pull f).add
lemma Sub.refl (x:Session S v Ω):x.Sub x:=⟨⟨0,by simp⟩,⟨0,by simp⟩⟩
lemma Sub.trans (a:x.Sub y) (b:y.Sub z):x.Sub z:=by
 obtain ⟨⟨d,d'⟩,u,u'⟩:=a
 obtain ⟨⟨e,e'⟩,w,w'⟩:=b
 exact ⟨⟨d+e,by rw [e',d',add_assoc]⟩,u+w,by rw [w',u',add_assoc]⟩
lemma Sub.grows (q:x.Sub y):x.Grows id 0 y where
 surj:=Function.surjective_id
 cfg:=by rw [Config.shift_zero,Config.pull_id];exact q.1
 exams:=by
  have:ATest.pull (S:=S) (L:=Cp v.1) (id:Ω→Ω)= id:=by ext t;simp [ATest.pull]
  have eq:ATest.shift (S:=S) (L:=Cp v.1) (α:=Ω) 0= id:=by ext t;simp [ATest.shift]
  rw [this,eq,Multiset.map_id,Multiset.map_id]
  exact q.2
lemma Open.sub (hx:x.Open h a) (q:x.Sub y) (vy:y.valid):y.Open h a:=by
 simpa using hx.grows q.grows vy
lemma ask_sub (x:Session S v Ω) (us):x.Sub (x.ask us):=
 ⟨⟨0,by simp [ask]⟩,⟨us,rfl⟩⟩
lemma put_sub (x:Session S v Ω) (d):x.Sub (x.put d):=
 ⟨⟨d,rfl⟩,⟨0,by simp [put]⟩⟩
lemma ask_add (x:Session S v Ω) (us rs):
 x.ask (us+rs)=(x.ask us).ask rs:=by simp [ask,add_assoc]
lemma put_add (x:Session S v Ω) (d e):
 x.put (d+e)=(x.put d).put e:=by simp [put,add_assoc]
@[simp] lemma ask_zero (x:Session S v Ω):x.ask 0=x:=by simp [ask]
@[simp] lemma put_zero (x:Session S v Ω):x.put 0=x:=by simp [put]
lemma valid_ask (hx:x.valid) {us:Exams S v Ω} (hu: ∀t∈us,t.Held x.c):
   (x.ask us).valid:=
 ⟨hx.config,fun t ht=>(Multiset.mem_add.mp ht).elim (hx.held t) (hu t)⟩
private lemma all_add {p:S.Site} {c d:Config S K Ω} {L:Type} {w:Word S L Ω}
  (h:w.All (c.Holds p)):w.All ((c+d).Holds p):=by
 induction w with
 | leaf=>exact Holds.add h
 | add _ _ i j | mul _ _ i j=>exact ⟨i h.1,j h.2⟩
 | cut _ _ _ _ i=>exact i h
lemma valid_put (hx:x.valid) {d:Config S K Ω} (hd:d.Good):(x.put d).valid:=
 ⟨hx.config.add hd,fun t ht=>all_add (hx.held t ht)⟩
end
variable [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω']
variable (R:Spectrum.Arena C v.2)
abbrev cost (x:Session S v Ω):=R.cost x.c x.ts
def signal (x:Session S v Ω) (h:ℝ) (a:Ω→α):Word S (Cp v.1) α→ℝ:=
 R.N x.c x.ts h∘Word.map a
lemma signal_comp (x:Session S v Ω) (h) (a:Ω→α) (f:α→β) (u):
  x.signal R h a (u.map f)=x.signal R h (f∘a) u:=by
 rw [signal,signal,Function.comp_apply,Word.map_map];rfl
lemma Sub.cost (q:x.Sub y) (vx:x.valid) (vy:y.valid):x.cost R≤y.cost R:=by
 obtain ⟨⟨d,hc⟩,u,ht⟩:=q
 change Spectrum.Valid .. at vy
 unfold Session.cost
 rw [hc,ht] at vy ⊢
 exact R.mono vx vy
lemma Open.realizable (hx:x.Open h a):Realizable.{1} (x.signal R h a):=
 R.model hx.valid hx.held
lemma Open.world (hx:x.Open h a): ∃w:World S v.1 α,w.N=x.signal R h a:=by
 obtain ⟨M,z,g⟩:=hx.realizable R
 exact ⟨⟨M,z⟩,funext g⟩
lemma Open.grows_signal (hx:x.Open h a) {f m} (g:x.Grows f m y') (vy:y'.valid) (u):
  y'.signal R (h+m) (a∘f) u≤x.signal R h a u:=by
 obtain ⟨d,hc⟩:=g.cfg
 obtain ⟨us,ht⟩:=g.exams
 unfold signal
 simp only [Function.comp_apply, ←Word.map_map]
 change Spectrum.Valid .. at vy
 rw [hc,ht] at vy ⊢
 exact R.extend hx.valid m g.surj (hx.word u) vy
lemma Open.sub_signal (hx:x.Open h a) (q:x.Sub y) (vy:y.valid) (u):
  y.signal R h a u≤x.signal R h a u:=by
 simpa using hx.grows_signal R q.grows vy u
lemma Open.transport (hx:x.Open h a) {k} (hy:x.Open k a)
  (F:Frame S) (U:Set F.M) (hu:IsCell U) (d:ℝ)
  (hd: ∀q∈U,(k-h)*q.fst≤d) (u):
  x.signal R k a (Word.cut F U hu u)≤Real.exp d*x.signal R h a (Word.cut F U hu u):=
 R.transport hx.valid (hx.word u) (hy.word u) F hu d hd
end Session
end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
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
def Mark (ι:K →+* F) (b:Band) (m:ℕ) (x:Desk P α) (X:α→N→𝓞 K):=
 ∀i,PowerTag ι b m x (fun a=>X a i)
def Sealed (ι:K →+* F) (b:Band) (m:ℕ) (w:ℝ) (x:Batch P K):=
 Mark ι b m x.desk x.signal∧Cubic w x.signal
variable {ι:K →+* F} {b:Band} {m:ℕ} {v w:ℝ}
namespace Mark
variable {x:Desk P α} {X:α→N→𝓞 K}
theorem add (h:Mark ι b m x X) {Y} (g:Mark ι b m x Y):
 Mark ι b m x (X+Y):=fun i=>(h i).add (g i)
theorem sub (h:Mark ι b m x X) {Y} (g:Mark ι b m x Y):
 Mark ι b m x (X-Y):=fun i=>(h i).sub (g i)
theorem blank (h:x.Vanish X):Mark ι b m x X:=
 fun i=>(h.comp (fun f=>f i)).powerTag
theorem narrow (h:Mark ι b m x X) {c:Band} (sub:c⊆b):
 Mark ι c m x X:=fun i=>(h i).narrow sub
variable [Spectrum.WAPI] [IsGalois ℚ K]
theorem holds (h:Mark ι b m x X) {y:Desk P β} {p} (e:Holds x y p):
  Mark ι b m y (X∘p):=
 fun i=>(h i).carry (e.signal _)
variable [Laws P]
theorem joined {y:Desk P β} {Y} (h:Mark ι b m x X) (g:Mark ι b m y Y):
  Mark ι b m (x.pair y) (join X Y):=
 (h.holds (Holds.fst x y)).add (g.holds (Holds.snd x y))
variable [Fintype N] [Nonempty N]
theorem image (h:Mark ι b m x X) (c:Cubic w X):
  ∃y:Batch P K,Sealed ι b m w y∧(Fintype.card N:ℝ)*y.e=x.H X∧(Fintype.card N:ℝ)*y.h≤x.ht:=by
 obtain ⟨y,o,_⟩:=x.image_batch X
 exact ⟨y.batch,⟨o.tagged h,o.cube c⟩,by rw [o.e];exact mul_div_cancel₀ _ (lane_pos N).ne',by
  rw [mul_comm]
  apply (le_div_iff₀ (lane_pos N)).mp
  simpa only [add_div] using o.h⟩
omit [Laws P] in
theorem batch (h:Mark ι b m x X) (c:Cubic w X) (r:Reveal x X)
  {ε:ℝ} (p:0< ε):
  ∃y:Batch P K,Sealed ι b m w y∧(Fintype.card N:ℝ)*y.e=x.H X∧(Fintype.card N:ℝ)*y.h≤r.r+ ε:=by
 obtain ⟨y,o⟩:=r.out (ε/(Fintype.card N:ℝ)) (by positivity)
 exact ⟨y,⟨o.tagged h,o.cube c⟩,by rw [o.e];exact mul_div_cancel₀ _ (lane_pos N).ne',by
  rw [mul_comm]
  apply (le_div_iff₀ (lane_pos N)).mp
  simpa only [add_div] using o.h⟩
theorem harvest [Harvest P] (h:Mark ι b m x X) (r:Reveal x X):
  ((m:ℝ)*b.mu/((Module.finrank ℚ K:ℕ):ℝ))*x.H X≤r.r:=by
 apply le_of_forall_pos_le_add
 intro ε p
 obtain ⟨y,o⟩:=r.out (ε/(Fintype.card N:ℝ)) (by positivity)
 have e:=(o.tagged h).harvest
 rw [Batch.excess,o.e,mul_div_assoc'] at e
 apply (div_le_div_iff_of_pos_right (lane_pos N)).mp
 rw [add_div]
 exact (sub_nonneg.mp e).trans o.h
end Mark
namespace Sealed
variable {x:Batch P K} (h:Sealed ι b m w x)
include h
theorem marked:Mark ι b m x.desk x.signal:=h.1
theorem cubic:Cubic w x.signal:=h.2
theorem tagged:x.Tagged ι b m:=h.1
theorem cube:x.Cube w:=h.2
theorem narrow {c:Band} (sub:c⊆b):Sealed ι c m w x:=
 ⟨h.marked.narrow sub,h.2⟩
theorem mono (le:w≤v):Sealed ι b m v x:=
 ⟨h.1,h.cubic.mono le⟩
theorem copy [Spectrum.WAPI] [IsGalois ℚ K] {y} (c:x.Copy y):Sealed ι b m w y:=
 ⟨c.tagged h.1,c.cube h.2⟩
theorem harvest [Laws P] [Harvest P] [IsGalois ℚ K]:
 0≤x.excess b m:=h.tagged.harvest
end Sealed
omit [NumberField K] in
theorem lane_e (x:Batch P K):(Fintype.card x.I:ℝ)*x.e=x.desk.e:=
 mul_div_cancel₀ _ x.N_pos.ne'
omit [NumberField K] in
theorem lane_h (x:Batch P K):(Fintype.card x.I:ℝ)*x.h=x.desk.ht:=
 mul_div_cancel₀ _ x.N_pos.ne'
theorem lane_excess (x:Batch P K):
  (Fintype.card x.I:ℝ)*x.excess b m=x.desk.ht-((m:ℝ)*b.mu/((Module.finrank ℚ K:ℕ):ℝ))*x.desk.e:=by
 rw [Batch.excess,mul_sub,lane_h,mul_left_comm,lane_e]
theorem copy_excess {x y:Batch P K} (c:x.Copy y):y.excess b m≤x.excess b m:=by
 rw [Batch.excess,Batch.excess,c.e]
 exact sub_le_sub c.h le_rfl
variable [Fintype N] [Nonempty N]
omit [NumberField K] in
theorem lanes_e (x:Batch.On P K N):(Fintype.card N:ℝ)*x.batch.e=x.desk.e:=lane_e x.batch
omit [NumberField K] in
theorem lanes_h (x:Batch.On P K N):(Fintype.card N:ℝ)*x.batch.h=x.desk.ht:=lane_h x.batch
theorem lanes_excess (x:Batch.On P K N):
  (Fintype.card N:ℝ)*x.batch.excess b m=x.desk.ht-((m:ℝ)*b.mu/((Module.finrank ℚ K:ℕ):ℝ))*x.desk.e:=
 lane_excess x.batch
end Sharp.Protocols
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
structure Wing where
 b:Band
 m:ℕ
 L:ℕ
 a:ℝ
 scale:Encoder.Scale m L a
 fit:Encoder.Fit a b
variable (t:Wing)
def Wing.high:=t.b.scale t.L
def Wing.p:=t.a*t.b.mu
def Wing.q:=Encoder.rate t.m t.L t.a t.b
theorem mL:(1:ℝ)≤ t.m∧(t.m:ℝ)≤ t.L∧(t.L:ℝ)≤2*t.m:=by
 have h:=t.scale
 exact ⟨by exact_mod_cast h.pos,by exact_mod_cast h.lower,by exact_mod_cast h.upper⟩
theorem Lm:(t.m:ℝ)≤ t.L:=(mL t).2.1
theorem span:0< t.a∧t.a/2≤ t.b.a∧t.b.b≤2*t.a∧t.b.b≤(17/10)*t.b.a:=
 ⟨t.scale.freq,t.fit.lower,t.fit.upper,t.fit.ratio⟩
instance:NeZero t.L:=⟨(lt_of_lt_of_le t.scale.pos t.scale.lower).ne'⟩
theorem band_ell (b:Band):b.a*b.mu≤b.ell∧b.ell≤b.b*b.mu:=by
 unfold Band.mu Band.ell
 have p:=div_pos b.pos' b.pos
 constructor
 · refine le_trans ?_ (one_sub_inv_le_log_of_pos p)
   rw [inv_div,mul_sub,mul_inv_cancel₀ b.pos.ne',div_eq_mul_inv]
 · refine (log_le_sub_one_of_pos p).trans ?_
   rw [mul_sub,mul_inv_cancel₀ b.pos'.ne',div_eq_mul_inv]
theorem price:0< t.p∧t.p≤2∧t.p≤2*t.b.ell∧t.b.ell≤2*t.p:=by
 have e:t.b.ell≤1:=by
  refine (log_le_sub_one_of_pos (div_pos t.b.pos' t.b.pos)).trans ?_
  have h:t.b.b/t.b.a≤2:=(div_le_iff₀ t.b.pos).mpr
   (by linarith only [t.b.pos,t.fit.ratio])
  linarith only [h]
 unfold Wing.p
 have h:=mul_le_mul_of_nonneg_right t.fit.lower t.b.mu_pos.le
 have j:=mul_le_mul_of_nonneg_right t.fit.upper t.b.mu_pos.le
 refine ⟨mul_pos t.scale.freq t.b.mu_pos,?_,?_,?_⟩<;>
  linarith only [h,j,band_ell t.b,e]
theorem rate:0< t.q∧t.q≤ t.p:=by
 change 0<(t.m:ℝ)/t.L*t.p∧(t.m:ℝ)/t.L*t.p≤ t.p
 have h:(0:ℝ)< t.m:=by linarith only [mL t]
 have j:=h.trans_le (Lm t)
 exact ⟨mul_pos (div_pos h j) (price t).1,
  mul_le_of_le_one_left (price t).1.le ((div_le_one j).mpr (Lm t))⟩
namespace Wing
theorem q_eq:t.q= t.m/(t.L:ℝ)*t.p:=rfl
theorem high_a:t.high.a= t.L*t.b.a:=Band.a_scale _ (by exact_mod_cast (lt_of_lt_of_le t.scale.pos t.scale.lower))
theorem high_b:t.high.b= t.L*t.b.b:=Band.b_scale _ (by exact_mod_cast (lt_of_lt_of_le t.scale.pos t.scale.lower))
theorem high_mu:t.high.mu= t.b.mu/t.L:=Band.mu_scale _ (by exact_mod_cast (lt_of_lt_of_le t.scale.pos t.scale.lower))
theorem high_ell:t.high.ell= t.b.ell:=Band.ell_scale _ (by exact_mod_cast (lt_of_lt_of_le t.scale.pos t.scale.lower))
theorem high_ratio:t.high.b≤2*t.high.a:=by
 rw [high_b,high_a]
 rw [mul_left_comm (2:ℝ)]
 exact mul_le_mul_of_nonneg_left (by linarith only [t.fit.ratio,t.b.pos]) (by positivity)
theorem payment:t.a*(t.m*t.high.mu)= t.q:=by rw [q_eq,p,high_mu];ring
def low:Wing:=
 ⟨t.b,1,1,t.a,⟨by decide,⟨0,rfl⟩,le_rfl,by decide,t.scale.freq⟩,t.fit⟩
theorem low_p:t.low.p= t.p:=rfl
theorem low_q:t.low.q= t.p:=by rw [q_eq,low_p];simp [low]
theorem low_high:t.low.high= t.b:=by simp [high,low]
end Wing
structure Kite where
 base:Wing
 left:base.b.a=base.a
 short:base.b.b≤(3/2)*base.a
 r:ℝ
 small:0<r∧r≤base.p/10000
variable (k:Kite)
theorem Kite.price:k.base.p≤1:=by
 rw [Wing.p,Band.mu,k.left]
 rw [mul_sub,mul_inv_cancel₀ k.base.scale.freq.ne']
 exact sub_le_self _ (mul_nonneg k.base.scale.freq.le (inv_nonneg.mpr k.base.b.pos'.le))
theorem spread:0<k.r∧k.r≤k.base.p/10000∧k.base.p≤1:=
 ⟨k.small.1,k.small.2,k.price⟩
namespace Kite
def drift (u:ℝ):=k.base.a*(k.r*min (max u 0) 2)
theorem slow (u):0≤k.drift u∧k.drift u≤k.base.a/1000:=by
 have h:0≤ min (max u 0) 2∧min (max u 0) 2≤2:=by
  exact ⟨le_min (le_max_right _ _) (by norm_num),min_le_right _ _⟩
 unfold drift;generalize min (max u 0) 2=y at*
 have b:=k.base.scale.freq
 have r:=k.small.1
 refine ⟨mul_nonneg b.le (mul_nonneg r.le h.1),?_⟩
 have e:k.r*y≤1/1000:=by
  linarith only [mul_le_mul_of_nonneg_left h.2 r.le,k.small.2,k.price]
 linarith only [mul_le_mul_of_nonneg_left e b.le]
def band (u:ℝ):Band:=
 ⟨k.base.a-k.drift u,k.base.b.b+k.drift u,
   by linarith only [k.slow u,k.base.scale.freq],
   by linarith only [k.slow u,k.left,k.base.b.lt]⟩
def wing (u:ℝ):Wing:=
 { k.base with
   b:=k.band u
   fit:=by
    constructor<;>dsimp only [band]<;>linarith only [k.slow u,k.short,k.base.scale.freq] }
theorem endpoints (u):
 (k.wing u).b.a=k.base.b.a-k.drift u∧
 (k.wing u).b.b=k.base.b.b+k.drift u:=⟨by rw [k.left];rfl,rfl⟩
theorem drift_eq {u} (h:u∈ Set.Icc (0:ℝ) 2):
  k.drift u=k.base.a*(k.r*u):=by
 rw [drift,max_eq_left h.1,min_eq_left h.2]
theorem start:k.wing 0=k.base:=by
 have e:k.band 0=k.base.b:=by
  have be: ∀x y:Band,x.a=y.a→x.b=y.b→x=y:=by
   rintro ⟨a,b,_,_⟩ ⟨c,d,_,_⟩ h h'
   simp only at h h'
   cases h
   cases h'
   rfl
  apply be<;> simp [band,k.left,drift]
 unfold wing
 apply Wing.mk.injEq .. |>.mpr
 simp [e]
theorem inside (u):k.base.b⊆(k.wing u).b:=
 Band.subset_iff.mpr (by rw [(k.endpoints _).1,(k.endpoints _).2]
                         exact ⟨sub_le_self _ (k.slow u).1,le_add_of_nonneg_right (k.slow u).1⟩)
theorem high (u):k.base.high⊆(k.wing u).high:=by
 obtain ⟨l,r⟩:=Band.subset_iff.mp (k.inside u)
 rw [Band.subset_iff,Wing.high_a,Wing.high_b,Wing.high_a,Wing.high_b]
 exact ⟨mul_le_mul_of_nonneg_left l (by positivity),mul_le_mul_of_nonneg_left r (by positivity)⟩
theorem a (u):(k.wing u).a=k.base.a:=rfl
theorem m (u):(k.wing u).m=k.base.m:=rfl
theorem L (u):(k.wing u).L=k.base.L:=rfl
theorem gap {u v} (lo:0≤u) (mid:u≤v) (hi:v≤2):
  (k.wing v).b.a+(k.r*(v-u))*k.base.a=(k.wing u).b.a∧
  (k.wing u).b.b+(k.r*(v-u))*k.base.a=(k.wing v).b.b:=by
 rw [(k.endpoints v).1,(k.endpoints v).2,(k.endpoints u).1,(k.endpoints u).2,
  k.drift_eq ⟨lo.trans mid,hi⟩,k.drift_eq ⟨lo,mid.trans hi⟩]
 constructor<;>ring
private theorem tick {a x y d:ℝ} (p:0<a) (h:a/2≤x)
  (e:x+d*a=y) (q:0≤d):
  0≤a*(x⁻¹-y⁻¹)∧a*(x⁻¹-y⁻¹)≤4*d:=by
 have xp:0<x:=by linarith only [p,h]
 have hy:x≤y:=by linarith only [e,mul_nonneg q p.le]
 have yp:=xp.trans_le hy
 rw [inv_sub_inv xp.ne' yp.ne',show y-x=d*a by linarith only [e]]
 refine ⟨by positivity,?_⟩
 rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
 have low:=mul_le_mul h (h.trans hy) (by positivity) xp.le
 linarith only [mul_le_mul_of_nonneg_left low q]
theorem increase {u v} (lo:0≤u) (mid:u≤v) (hi:v≤2):
  0≤(k.wing v).p-(k.wing u).p∧
  (k.wing v).p-(k.wing u).p≤8*k.r*(v-u):=by
 rw [Wing.p,Wing.p,k.a,k.a,Band.mu,Band.mu]
 obtain ⟨i,j⟩:=k.gap lo mid hi
 have p:=k.base.scale.freq
 have q:0≤k.r*(v-u):=mul_nonneg k.small.1.le (sub_nonneg.mpr mid)
 have l:=tick p (k.wing v).fit.lower i q
 have r:=tick p ((k.wing u).fit.lower.trans (k.wing u).b.lt.le) j q
 constructor<;>linarith only [l,r]
theorem bounds {u} (h:u∈ Set.Icc (0:ℝ) 2):
  k.base.p≤(k.wing u).p∧
  (k.wing u).p≤k.base.p+16*k.r:=by
 have i:=k.increase le_rfl h.1 h.2
 rw [k.start] at i
 constructor<;>linarith only [i,mul_le_mul_of_nonneg_left h.2 k.small.1.le]
end Kite
end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
end
end
noncomputable section
section
namespace OAI.NumberTheory.RankCircuits.Assembly
open NSA Growth HX HX.Obj Square Igneous Freeze VF
variable [PlaceAPI] {z:Archive}
open Param ScaleSeq
section
omit [PlaceAPI]
set_option synthInstance.maxSize 2048 in
def LeanBand (s:Slot):=s.Good gS∧(Much (2) (s.ell) (1))
end
namespace Cab
variable {F:Cab z} {s:Slot}
set_option synthInstance.maxSize 2048 in
theorem PAS.short (pas:F.PAS) (h:LeanBand s):Short z.rankR (F.sky s):=by
 intro p q
 have t:=pas.upper h.1 h.2 (ns_std p) (ns_std q)
 rw [show HParam.ρ (std z.rankR) (std p) (std q)= std (ρ z.rankR p q) by
  unfold HParam.ρ HParam.dsq hpair hmap₂
  rw [Pin27.mapStd₂ Prod.mk,Pin27.mapStd₂,HParam.root13]
  exact Pin27.mapStd Real.sqrt _,
  Scale.res_std] at t
 exact t
variable (F)
open NSA.ShelfModel NSA.Transfer NSA.P743Read
set_option synthInstance.maxSize 2048 in
theorem orbit_shear (s) (p:HParam) (k):
  F.orbit s (p.shear k)= F.move s (k*hsqrt s.a+p.θ*hsqrt s.a) p:=by
 rw [orbit,show (p.shear k).θ=k+p.θ by
  rw [add_comm]
  obtain ⟨j,x,y,a,b⟩:=pair_rep_hy p k
  exact Rep.unique (Pin27.mapRep Param.θ (Pin27.mapRep₂ Param.shear a b))
   (pa (Pin27.mapRep Param.θ a) b),add_mul,
  move,F.lamp_shear]
 rfl
set_option synthInstance.maxSize 2048 in
theorem sky_eq (s) (p:Param):
  F.sky s p=view (F.glide s (std p.θ*hsqrt s.a)) (F.lamp s (std p)).unitPt:=by
 rw [view_unitPt,sky,orbit,show HParam.θ (std p)= std p.θ from Pin27.mapStd Param.θ _]
 rfl
set_option synthInstance.maxSize 2048 in
theorem sky_diag (h:s.Good gS) (p q:Param) (e:p.θ=q.θ):
  HasSt ((F.sky s p).d (F.sky s q)) (ρ z.rankR p q):=by
 rw [sky_eq,sky_eq,e,Arena.Obj.Iso.d]
 have a:=(F.beacon h).mirror (HParam.ns_dome _ (ns_std p)) (HParam.ns_dome _ (ns_std q))
 have b:hdist (HParam.dome z.E (std p)) (HParam.dome z.E (std q))= std (ρ z.rankR p q):=by
  have d (x:Param):HParam.dome z.E (std x)= std (x.panel (Dot z.E)):=
   Pin27.mapStd (Param.panel (Dot z.E)) x
  rw [d,d,hdist_std]
  rw [Panel.dist_eq,←Panel.dsq_chamber _ _ p.θ,e]
  nth_rw 1 [←e]
  rw [dsq_chamber,show Fintype.card (Dot z.E)=z.E.r by simp [Dot]]
  rfl
 rw [b,Scale.res_std] at a
 exact a
variable {F}
set_option synthInstance.maxSize 2048 in
theorem PAS.ui (pas:F.PAS) (h:LeanBand s) (p q):(F.sky s p).UI (F.sky s q):=by
 refine (pas.short h).ui ?_ p q
 intro x y e
 rw [sky_eq,sky_eq,e]
 have r:=(F.beacon h.1).ui (HParam.ns_dome _ (ns_std x)) (HParam.ns_dome _ (ns_std y))
 exact ⟨fun a ha hb=>by rw [Arena.Obj.Iso.tail];exact r.pos ha hb,
  fun a ha hb=>by rw [Arena.Obj.Iso.tail];exact r.neg ha hb⟩
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1000000 in
theorem PAS.glide (pas:F.PAS) (h:s.Good gS) (p:Param) (k:ℝ):
  (Much (2) ((view (F.glide s (std k*hsqrt s.a)) (F.sky s p)).d (F.sky s (p.shear k))) (1)):=by
 rw [sky,view_unitPt,sky,show std (p.shear k)=HParam.shear (std p) (std k) from (Pin27.mapStd₂ Param.shear p k).symm,
  orbit_shear,orbit]
 rw [show HParam.θ (std p)= std p.θ from Pin27.mapStd Param.θ _]
 have a:(QS 20000000).Mod (hsqrt s.a):=
  h.1.1.root24.mono (QS_strictMono.monotone (by decide:1000000≤20000000))
 have b (x:ℝ):Grow (Q 20000000) (std x*hsqrt s.a) 1:=
  Grow.change (((QS 20000000).mod_std x).mul a) (QS_cmp 20000000).1
 exact fun bad=>(pas.compose h (ns_std p) (b k) (b p.θ)) (Grow.weaken bad)
set_option synthInstance.maxSize 2048 in
theorem PAS.slides (pas:F.PAS) (h:s.Good gS):TailSlip (F.sky s):=by
 intro p q k u
 let g:=view (F.glide s (std k*hsqrt s.a))
 rw [←g.tail (F.sky s p)]
 apply AlmostEq.symm
 have d (x):(Much (2) ((g (F.sky s x)).d (F.sky s (x.shear k))) (1)):=pas.glide h x k
 exact Grow.trans_much (Grow.of_abs_le (((g (F.sky s p)).abs_tail_sub (g (F.sky s q))
  (F.sky s (p.shear k)) (F.sky s (q.shear k)) (z.main.G.ofReal u)).trans (le_abs_self _)))
  (Much.add (d p) (d q))
set_option synthInstance.maxSize 2048 in
structure Lit (F:Cab z):Prop where
 pas:F.PAS
 lease:F.Lease
 gauges:F.Gauges
 coupons:F.Coupons
variable [SQ.Passage] [SQ.PassagePlus]
set_option synthInstance.maxSize 2048 in
theorem Lit.rig (r:F.Lit) (h:Needle s):
  Rig z.rankR (F.halo s) (voucher z s (z.main.X s).volumeUnit testCap):=by
 have k:LeanBand s:=
  ⟨later71 h.good (QS_strictMono.monotone (by decide:100000≤1000000)),small71 h.2.2.1⟩
 exact Cab.rig r.coupons r.gauges r.lease h (r.pas.short k) (r.pas.ui k)
set_option synthInstance.maxSize 2048 in
theorem Lit.needle (r:F.Lit) (h:Needle s):Sheet z.rankR (F.sky s):=by
 have k:LeanBand s:=
   ⟨later71 h.good (QS_strictMono.monotone (by decide:100000≤1000000)),small71 h.2.2.1⟩
 have e:=F.halo_zero (z.main.live (later71 k.1 (QS_strictMono.monotone (by decide:1000000≤200000000))).1)
 rw [←e]
 refine (r.rig h).sheet 0 ?_ ?_
 · rw [e];exact (r.pas.slides k.1).slip (r.pas.short k)
 · rw [e];exact F.sky_diag k.1
end Cab
end OAI.NumberTheory.RankCircuits.Assembly
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof
open Config Clock Filter
open scoped Topology NumberField
variable {S:Scene} {K:Type} [Field K] [NumberField K] {C:Costs S K}
variable {Ω Ω' α β:Type}
open Spectrum
variable {v:FinPlace K}
section
variable {p:Nat.Primes}
def Pass (N:Word S (Cp p) α→ℝ) (l:WLabel S) (h d:ℝ) (f:α→Ainf p):=
 ∀j,l.Ready p j h d→ ∀n<l.k,l.Accepts N f j h d n
lemma accepts_map (N:Word S (Cp p) α→ℝ) (a:α→β) (l:WLabel S)
  (f:β→Ainf p) (j:ℤ) (h d:ℝ) (n:ℕ):
  l.Accepts (N∘Word.map a) f j h d n↔l.Accepts N (f∘a) j h d n:=by
 simp only [WLabel.Accepts,WLabel.test,Meets,Function.comp_apply,Word.map,Word.map_map]
 rfl
lemma pass_map (N:Word S (Cp p) α→ℝ) (a:α→β) (l:WLabel S)
 (h d:ℝ) (f:β→Ainf p):
 Pass (N∘Word.map a) l h d f↔Pass N l h d (f∘a):=by simp only [Pass,accepts_map]
variable {N N' :Word S (Cp p) α→ℝ} {l:WLabel S}
variable {h d:ℝ} {f:α→Ainf p} {j:ℤ} {n:ℕ}
lemma accepts_mono (g:N'≤N) (u:l.Accepts N f j h d n):
  l.Accepts N' f j h d n:=
 fun V s i b e=>(g _).trans (u V s i b e)
lemma Pass.mono (u:Pass N l h d f) (g:N'≤N):Pass N' l h d f:=
 fun j r n hn=>accepts_mono g (u j r n hn)
lemma pass_lim {ι:Type} {w:ι→Word S (Cp p) α→ℝ}
  {F:Filter ι} [F.NeBot] (lim:Tendsto w F (𝓝 N))
  (ev: ∀ᶠ i in F,Pass (w i) l h d f):
  Pass N l h d f:=by
 intro j r n hn V s i b e
 exact le_of_tendsto (tendsto_pi_nhds.mp lim _) (ev.mono fun _ t=>t j r n hn V s i b e)
lemma pass_world [World.Rules S p] (w:World S p α):
   Pass w.N l h d f↔w.Hit l h d f:=by
 constructor
 · obtain ⟨j,r⟩:=(l.eventually_ready p h d).exists
   exact fun t=>(World.Rules.accepts w l j h d r f).mpr (t j r)
 · exact fun t j r=>(World.Rules.accepts w l j h d r f).mp t
end
namespace Session
variable [Finite Ω] [Nonempty Ω] {x y:Session S v Ω} {R:Spectrum.Arena C v.2}
variable {l:WLabel S} {c c' h d:ℝ} {f g:Ω→Ainf v.1} {j:ℤ}
def Has (x:Session S v Ω) (R:Spectrum.Arena C v.2) (c:ℝ) (l:WLabel S)
  (h d:ℝ) (f:Ω→Ainf v.1):Prop:=
 Pass (R.N x.c x.ts c) l h d f
lemma has_comp {a:Ω→α} {b:α→Ainf v.1}:
  x.Has R c l h d (b∘a)↔Pass (x.signal R c a) l h d b:=
 (pass_map ..).symm
lemma has_id:
  x.Has R c l h d f↔Pass (x.signal R c f) l h d id:=
 has_comp (b:=id)
lemma Has.subsession (u:x.Has R c l h d f) (hx:x.Open c f) (q:x.Sub y)
  (vy:y.valid):y.Has R c l h d f:=
 has_id.mpr ((has_id.mp u).mono (hx.sub_signal R q vy))
variable [World.Rules S v.1]
lemma has_world {a:Ω→α} {w:World S v.1 α} (hw:w.N=x.signal R c a)
 (l:WLabel S) (h d) (b:α→Ainf v.1):
 x.Has R c l h d (b∘a)↔w.Hit l h d b:=by rw [has_comp, ←hw,pass_world]
lemma has_id_world {w} (hw:World.N w=x.signal R c f):
  x.Has R c l h d f↔w.Hit l h d id:=
 has_world hw l h d id
lemma Open.has_iff (hx:x.Open c f) (r:l.Ready v.1 j h d):
  x.Has R c l h d f↔ ∀n<l.k,l.Accepts (R.N x.c x.ts c) f j h d n:=by
 obtain ⟨w,hw⟩:=hx.world R
 rw [has_id_world hw,World.Rules.accepts w l j h d r id,hw,signal]
 simp only [accepts_map,Function.id_comp]
lemma Open.installed (hx:x.Open c f) (r:l.Ready v.1 j h d)
  (inst:l.compile f j c h d⊆x.ts):
  x.Has R c l h d f:=by
 rw [hx.has_iff r]
 intro n hn
 have ht:l.test f j c h d n∈x.ts:=
  inst ((l.mem_compile ..).mpr ⟨n,hn,rfl⟩)
 exact R.test hx.valid ht
lemma Has.shift (u:x.Has R c l h d f) (hx:x.Open c f) (hy:x.Open c' f):
  x.Has R c' l h (d-(c'-c)) f:=by
 obtain ⟨w,hw⟩:=hx.world R
 obtain ⟨w',hw'⟩:=hy.world R
 rw [has_id_world hw']
 refine World.Rules.shift_hit ?_ ((has_id_world hw).mp u)
 intro F U i _ b e z
 rw [hw,hw']
 exact hx.transport R hy F U i b e z
lemma Has.recenter (u:x.Has R c l h (d-c) f) (hx:x.Open c f) (hy:x.Open c' f):
  x.Has R c' l h (d-c') f:=by
 rw [show d-c'=d-c-(c'-c) by ring]
 exact u.shift hx hy
lemma Open.has_exact (hx:x.Open c f) (hy:x.Open d f):
  x.Has R c l 0 (d-c) f:=by
 refine Has.recenter (c:=d) ?_ hy hx
 obtain ⟨w,hw⟩:=hy.world R
 rw [has_id_world hw]
 exact World.Rules.hit_free w l _ _ _ (by simp)
lemma Has.mono (u:x.Has R c l h d f) (hx:x.Open c f) {k:ℕ} {h' d' :ℝ}
  (hk:k≤l.k) (le: ∀q∈l.U,h'+q.fst*d'≤h+q.fst*d):
  x.Has R c {l with k} h' d' f:=by
 obtain ⟨w,hw⟩:=hx.world R
 rw [has_id_world hw] at u ⊢
 exact World.Rules.hit_mono u hk le
lemma Has.shallow (u:x.Has R c l h d f) (hx:x.Open c f) {d' :ℝ}
  (le:d'≤d):x.Has R c l h d' f:=by
 obtain ⟨_,_,ha,sub⟩:=l.pos
 exact u.mono hx le_rfl (fun _ hq=>add_le_add le_rfl
  (mul_le_mul_of_nonneg_left le (ha.trans (sub hq).1).le))
lemma Has.diff (u:x.Has R c l h d f) (t:x.Has R c l h d g)
  (hf:x.Open c f) (hg:x.Open c g):
  x.Has R c l h d (f-g):=by
 have hx:x.Open c (fun a=>(f a,g a)):=
  ⟨hf.valid,fun _ _ e=>Prod.ext (hf.held e) (hg.held e)⟩
 obtain ⟨w,hw⟩:=hx.world R
 exact (has_world hw l h d (Prod.fst-Prod.snd)).mpr
  (((has_world hw l h d Prod.fst).mp u).sub ((has_world hw l h d Prod.snd).mp t))
end Session
end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof
open Config Clock Filter
open scoped Topology NumberField
variable {S:Scene} {K:Type} [Field K] [NumberField K] {C:Costs S K}
variable {Ω Ω' α β:Type}
open Spectrum
variable {v:FinPlace K}
structure Sees [Finite Ω] [Nonempty Ω] (R:Spectrum.Arena C v.2)
  (x:Clock→Session S v Ω) (h:ℝ) (a:Ω→α) (w:World S v.1 α):Prop where
 exposed: ∀ᶠ s in horizon,(x s).Open h a
 lim:Tendsto (fun s=>(x s).signal R h a) horizon (𝓝 w.N)
namespace Sees
variable [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω']
variable {x:Clock→Session S v Ω} {y:Clock→Session S v Ω'}
variable {R:Spectrum.Arena C v.2} {h k:ℝ} {a:Ω→α} {b:Ω'→β}
variable {w:World S v.1 α} {u:World S v.1 β}
lemma atWord (hx:Sees R x h a w) (z):
  Tendsto (fun s=>(x s).signal R h a z) horizon (𝓝 (w.N z)):=
 tendsto_pi_nhds.mp hx.lim z
lemma exists_world [Finite α] (R:Spectrum.Arena C v.2) (light:Light x)
  (exp: ∀ᶠ s in horizon,(x s).Open h a):
  ∃w:World S v.1 α,Sees R x h a w:=by
 obtain ⟨N,r,g⟩:=(light.map (fun z=>z.signal R h a)).compact (R.compact α)
  (exp.mono fun _ t=>t.realizable R)
 obtain ⟨M,z,e⟩:=r
 let w:World S v.1 α:=⟨M,z⟩
 exact ⟨w,exp,(show w.N=N from funext e).symm ▸ g⟩
lemma comp (hx:Sees R x h a w) (f:α→β):
  Sees R x h (f∘a) (w.map f) where
 exposed:=hx.exposed.mono fun _ t=>t.comp f
 lim:=by
  rw [tendsto_pi_nhds]
  intro z
  rw [World.N_map]
  simp only [←Session.signal_comp]
  exact hx.atWord _
lemma rest (hx:Sees R x h a w):
   Sees R (fun s=>x s.rest) h a w:=
 ⟨rest_tendsto.eventually hx.exposed,hx.lim.comp rest_tendsto⟩
lemma shift (hx:Sees R x h a w) {b:Ω'→α} {u}
  (hy:Sees R y k b u)
  {g:Ω'→Ω} {m:ℝ} (e:b=a∘g)
  (grow: ∀ᶠ s in horizon,(x s).Grows g m (y s)):
  w.Shift u (k-(h+m)):=by
 subst b
 intro F U i _ d hd z
 apply le_of_tendsto_of_tendsto (hy.atWord _) ((hx.atWord _).const_mul _)
 filter_upwards [hx.exposed,hy.exposed,grow] with s ox oy q
 exact ((ox.grows q oy.valid).transport R oy F U i d hd z).trans
  (mul_le_mul_of_nonneg_left (ox.grows_signal R q oy.valid _) (Real.exp_pos _).le)
private lemma toMap {p:Nat.Primes} (w:World S p α) (f:α→β):
  w.Carries f (w.map f) id where
 zero F U _ _ z:=by rw [World.proj_map];exact id
 xi n F U _ _ z:=by unfold World.Xi;rw [World.proj_map];exact id
private lemma ofMap {p:Nat.Primes} (w:World S p α) (f:α→β):
  (w.map f).Carries id w f where
 zero F U _ _ z:=by rw [World.proj_map];exact id
 xi n F U _ _ z:=by unfold World.Xi;rw [World.proj_map];exact id
variable [World.Rules S v.1]
lemma carries (hx:Sees R x h a w) (hy:Sees R y k b u)
  {g:Ω'→Ω} {m:ℝ}
  (grow: ∀ᶠ s in horizon,(x s).Grows g m (y s))
  {X:Type} {f:α→X} {f' :β→X}
  (e:f'∘b=(f∘a)∘g):
  w.Carries f u f' :=
 (toMap _ _).trans ((World.Rules.shift_carries
  ((hx.comp f).shift (hy.comp f') e grow)).trans (ofMap _ _))
lemma carries_cons [Finite β] (hy:Sees R y k b u) (light:Light y)
  {X:Type} {f:α→X} {g:β→X}
  (step: ∀t, ∀u' :World S v.1 β,Sees R (fun s=>y (Clock.cons t s)) k b u'→
    w.Carries f u' g):
  w.Carries f u g:=by
 apply World.Rules.carries_closed
 rw [mem_closure_iff_nhds]
 intro U hU
 obtain ⟨V,hV,cV,sub⟩:=exists_mem_nhds_isClosed_subset hU
 have ev: ∀ᶠ s in horizon,(y s).signal R k b∈V:=hy.lim hV
 obtain ⟨t,j⟩:=(horizon_cons.mp (hy.exposed.and ev)).exists
 obtain ⟨u',hu'⟩:=exists_world R (light.partial_left t) (j.mono fun _ p=>p.1)
 exact ⟨u'.N,sub (cV.mem_of_tendsto hu'.lim (j.mono fun _ p=>p.2)),u',step t u' hu',rfl⟩
end Sees
end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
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
theorem edge (b:Band):
  b.edge≤b.mu*((1+log (1/(b.a*b.mu)))/2):=by
 have e:b.a⁻¹-b.b⁻¹=b.mu:=rfl
 have e₂:log (1/(b.a*b.mu))=log b.a⁻¹-log b.mu:=by
  rw [←log_div (inv_ne_zero b.pos.ne') b.mu_pos.ne',one_div,mul_inv,div_eq_mul_inv]
 rw [e₂,Band.edge]
 have f:=log_le_sub_one_of_pos (div_pos (inv_pos.mpr b.pos) (inv_pos.mpr b.pos'))
 rw [log_div (inv_ne_zero b.pos.ne') (inv_ne_zero b.pos'.ne'),le_sub_iff_add_le,
  le_div_iff₀ (inv_pos.mpr b.pos')] at f
 rw [←e];linarith only [f]
theorem gaussian:0≤HR.gaussianVol∧HR.gaussianVol≤3:=by
 unfold HR.gaussianVol
 have h:1≤2*π:=by linarith [two_le_pi]
 have u:=log_le_log (zero_lt_one.trans_le h) (show 2*π≤(2:ℝ)^3 by linarith [pi_le_four])
 rw [log_pow] at u
 norm_num at u
 constructor<;>linarith [log_nonneg h,log_le_sub_one_of_pos (by norm_num:(0:ℝ)<2)]
theorem ell_one (b:Band) (r:b.b≤2*b.a):b.ell≤1:=by
 unfold Band.ell
 exact (log_le_sub_one_of_pos (div_pos b.pos' b.pos)).trans
  (sub_le_iff_le_add.mpr ((div_le_iff₀ b.pos).mpr (by linarith)))
theorem target (b:Band) (r:b.b≤2*b.a):
  b.target K≤b.mu*(rdLog K/2+2*log (3/(b.a*b.mu))):=by
 rw [Band.target]
 apply (add_le_add_right (edge b) _).trans
 rw [←mul_add]
 apply mul_le_mul_of_nonneg_left _ b.mu_pos.le
 have pi:0≤log (2*π):=log_nonneg (by linarith [two_le_pi])
 have wt:wt K*b.ell≤1:=by
  unfold DeskTheory.wt
  rw [inv_mul_eq_div,div_le_iff₀ (deg_cast_pos K),one_mul]
  exact (ell_one b r).trans (by exact_mod_cast Module.finrank_pos (R:=ℚ) (M:=K))
 have pp:=mul_pos b.pos b.mu_pos
 have t:=log_nonneg ((one_le_div pp).mpr ((band_ell b).1.trans (ell_one b r)))
 have h:=one_sub_inv_le_log_of_pos (by norm_num:(0:ℝ)<3)
 rw [show 3/(b.a*b.mu)=3*(1/(b.a*b.mu)) by ring,log_mul (by norm_num) (one_div_pos.mpr pp).ne']
 linarith only [pi,wt,one_half_lt_eulerMascheroniConstant,t,h]
theorem coarse_target (b:Band) (r:b.b≤2*b.a):
  b.a*b.target K≤rdLog K/2+10:=by
 apply (mul_le_mul_of_nonneg_left (target b r) b.pos.le).trans
 have h:b.a*b.mu≤1:=(band_ell b).1.trans (ell_one b r)
 rw [←mul_assoc]
 generalize hp:b.a*b.mu= p at h ⊢
 have pp:0< p:=hp ▸ mul_pos b.pos b.mu_pos
 have t:=log_le_sub_one_of_pos (div_pos (by norm_num:(0:ℝ)<3) pp)
 rw [le_sub_iff_add_le,le_div_iff₀ pp] at t
 nlinarith [mul_nonneg (sub_nonneg.mpr h) (rdLog_nonneg K)]
variable (t:Wing)
theorem Wing.ratio:t.b.b≤2*t.b.a:=by linarith only [(span t).2.2.2,t.b.pos]
theorem Wing.target {p:ℝ} (pos:0< p) (small:p≤1) (lo:p≤ t.p):
  t.a*t.b.target K≤ t.p*(rdLog K/2+4*log (3/p)):=by
 apply (mul_le_mul_of_nonneg_left (Protocols.target t.b t.ratio) t.scale.freq.le).trans
 rw [←mul_assoc,←Wing.p]
 apply mul_le_mul_of_nonneg_left _ (price t).1.le
 have h:p≤2*(t.b.a*t.b.mu):=by
  apply lo.trans
  rw [Wing.p]
  nlinarith only [(span t).2.1,t.b.mu_pos]
 have q:=mul_pos t.b.pos t.b.mu_pos
 have e:3/(t.b.a*t.b.mu)≤(3/p)^2:=by
  rw [div_pow,div_le_div_iff₀ q (pow_pos pos _)]
  nlinarith
 have k:=log_le_log (div_pos (by norm_num) q) e
 rw [log_pow] at k
 norm_num at k
 linarith
end Sharp.Protocols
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
namespace Cashbox
variable {k:ℕ}
section
omit [NumberField K]
def roll (n:ℕ) (f:Fin k→𝓞 K):ℕ→𝓞 K
 | 0=>0
 | i+1=>roll n f i*n+if h:i<k then f ⟨i,h⟩ else 0
theorem step (n) (f:Fin k→𝓞 K) {i:ℕ} (h:i<k):
 roll n f (i+1)=roll n f i*n+f ⟨i,h⟩:=by rw [roll,dite_eq_left h]
theorem har_step (n) (f:Fin k→𝓞 K) {i} (h:i<k) (σ:Arch K):
  har σ (roll n f (i+1))=n*har σ (roll n f i)+har σ (f ⟨i,h⟩):=by
 rw [step _ _ h,map_add,←nsmul_eq_mul',map_nsmul,nsmul_eq_mul]
end
def mirror (n k i:ℕ) (a:𝓞 K) (σ:Arch K):ℝ:=
 (har σ a/(n:ℝ)^k)*(n:ℝ)^i
def digit (n:ℕ) (f:Fin k→𝓞 K) (i:Fin k):=
 roll n f i-HR.approx (mirror n k i (roll n f k))
theorem decode {n} {f g:Fin k→𝓞 K}
  (e:roll n f k=roll n g k) (d: ∀i,digit n f i=digit n g i):
  f= g:=by
 have r (j) (h:j≤k):roll n f j=roll n g j:=by
  rcases h.eq_or_lt with rfl | l
  · exact e
  simpa [digit,e] using d ⟨j,l⟩
 funext i
 have h:=r (i.val+1) i.isLt
 rw [step _ _ i.isLt,step _ _ i.isLt,r i i.isLt.le] at h
 exact add_left_cancel h
section Bounds
variable {n:ℕ} (p:2≤n) {f:Fin k→𝓞 K} {w:ℝ}
 (h: ∀i,Encoder.Cube w (f i))
include p h
omit [NumberField K] in
theorem close {i} (le:i≤k) (σ:Arch K):
  |har σ (roll n f i)-mirror n k i (roll n f k) σ| ≤exp w/(n-1)/2:=by
 induction le using Nat.decreasingInduction with
 | self=>
  have nz:(n:ℝ)^k≠0:=by exact pow_ne_zero _ (by exact_mod_cast (show n≠0 by omega))
  rw [mirror,div_mul_cancel₀ _ nz]
  have hn:(2:ℝ)≤n:=by exact_mod_cast p
  rw [sub_self,abs_zero]
  exact div_nonneg (div_nonneg (exp_pos _).le (by linarith)) (by norm_num)
 | @of_succ i lt ih=>
  have s:mirror n k (i+1) (roll n f k) σ=n*mirror n k i (roll n f k) σ:=by
    unfold mirror;rw [pow_succ];ring
  rw [har_step _ _ lt,s] at ih
  have hn:(2:ℝ)≤n:=by exact_mod_cast p
  have u:=abs_le.mp (h ⟨i,lt⟩ σ)
  have v:=abs_le.mp ih
  have c:=div_mul_cancel₀ (exp w) (show (n:ℝ)-1≠0 by linarith)
  rw [abs_le]
  constructor
  · apply le_of_mul_le_mul_left _ (show 0<(n:ℝ) by linarith)
    linarith only [u.2,v.1,c]
  · apply le_of_mul_le_mul_left _ (show 0<(n:ℝ) by linarith)
    linarith only [u.1,v.2,c]
omit [NumberField K] in
theorem last:Encoder.Cube (w+k*log n) (roll n f k):=by
 intro σ
 have i:=close p h (Nat.zero_le _) σ
 rw [roll,map_zero,mirror,pow_zero,mul_one] at i
 have hn:(2:ℝ)≤n:=by exact_mod_cast p
 have hp:0<(n:ℝ):=by linarith
 rw [exp_add,exp_nat_mul,exp_log hp]
 rw [zero_sub,abs_neg,abs_div,abs_of_pos (pow_pos hp _),div_le_iff₀ (pow_pos hp _)] at i
 apply i.trans
 rw [div_mul_eq_mul_div]
 gcongr
 exact div_le_self (exp_pos _).le (by linarith)
theorem smaller {v:ℝ} (e:exp w/(n-1)+2*HR.rad K≤exp v) (i:Fin k):
  Encoder.Cube v (digit n f i):=by
 intro σ
 rw [digit,map_sub]
 have c:=close p h i.isLt.le σ
 have q:=HR.approx_close (mirror n k i (roll n f k)) σ
 refine (abs_sub_le _ (mirror n k i (roll n f k) σ) _).trans ?_
 rw [abs_sub_comm _ (har σ (HR.approx _))]
 linarith only [c,q,e]
end Bounds
variable {ι:K →+* F} {b:Band} {m:ℕ} {x:Desk P α} {f:α→Fin k→𝓞 K}
theorem tag_roll (h:Mark ι b m x f) (n i):
  PowerTag ι b m x (fun a=>roll n (f a) i):=by
 induction i with
 | zero=>simpa [roll] using (PowerTag.const x (0:𝓞 K))
 | succ i ih=>
  by_cases e:i<k
  · simp_rw [step _ _ e]
    exact (ih.mul_const n).add (h ⟨i,e⟩)
  · simp_rw [roll,dite_eq_right e,add_zero]
    exact ih.mul_const n
theorem tag_digit (h:Mark ι b m x f) {n:ℕ}
  (v:x.Vanish (fun a=>roll n (f a) k)):
  Mark ι b m x (fun a=>digit n (f a)):=
 fun i=>(tag_roll h n i).sub
  (v.comp (fun z=>HR.approx (mirror n k i z))).powerTag
end Cashbox
end Sharp.Protocols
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
variable {I:Type} [Laws P]
theorem joint_cap [Fintype I] (x:Desk P α) (f:I→α→A):
  x.H (fun a i=>f i a)≤ ∑i,x.H (f i):=by
 have h:=cold_sum x 0 Finset.univ (d:=fun _=>1) (fun _=>zero_le_one) f
 simp only [zero_add,cold_zero,one_mul] at h
 change cold x (Test.exact 1 _)≤_
 apply le_trans _ h
 refine cold_mono x (Test.exact_le.mpr fun _ _ t=>funext fun i=> ?_)
 exact t.eq (Test.le_sum (T:=fun j=>Test.exact 1 (f j)) (Finset.mem_univ i))
variable [Spectrum.WAPI] [IsGalois ℚ K]
open NumberField
theorem dock (ι:K →+* F) (x:Desk P α) (t:Finset I)
  (f:I→α→𝓞 K) (b:I→Band):
  ∃y:Desk P α,y.Dom id x id∧x.Carries id y id∧
    x.e≤y.e+ ∑i∈ t,(b i).ell∧
    ∀i∈ t,PowerTag ι (b i) 1 y (f i):=by
 classical
 induction t using Finset.induction_on with
 | empty=>exact ⟨x,.refl _ _,.refl _ _,by simp⟩
 | @insert i t hi ih=>
  obtain ⟨y,d,c,e,m⟩:=ih
  obtain ⟨z,h⟩:=Sensors.sensor y (b i) (RingOfIntegers.mapRingHom ι∘f i)
  refine ⟨z,h.dom.trans d,c.trans h.carry,?_,?_⟩
  · rw [Finset.sum_insert hi,←add_assoc];linarith only [e,h.loss]
  · intro j hj
    rcases Finset.mem_insert.mp hj with rfl|in_t
    · exact PowerTag.one_iff.mpr h.tag
    exact (m j in_t).carry (h.carry.comp (f j))
theorem land [Fintype N] (ι:K →+* F) (x:Desk P α) (t:Finset I)
   (f:I→α→N→𝓞 K) (b:I→Band) (r: ∀i,(b i).b≤2*(b i).a)
   {ε:ℝ} (p:0< ε):
   ∃(c:I→Band) (y:Desk P α),(∀i,b i⊆c i∧2*(c i).a<(c i).b)∧
     y.Dom id x id∧x.Carries id y id∧
     x.e≤y.e+(Fintype.card N:ℝ)*(t.card*log 2+ ε)∧
     ∀i∈ t,Mark ι (c i) 1 y (f i):=by
 let δ:=ε/(t.card+1:ℝ)
 have q:0< δ:=by unfold δ;positivity
 have big (a:ℝ) (h:0<a):2*a<2*a*exp δ:=lt_mul_of_one_lt_right (by positivity) (one_lt_exp_iff.mpr q)
 let c:I→Band:=fun i=>⟨(b i).a,2*(b i).a*exp δ,(b i).pos,
   (lt_of_lt_of_le ((b i).lt) (r i)).trans (big _ (b i).pos)⟩
 have w (i):(c i).ell=log 2+ δ:=by
   simp only [Band.ell,c]
   rw [mul_right_comm,mul_div_cancel_right₀ _ (b i).pos.ne',
     log_mul (by norm_num) (exp_pos _).ne',log_exp]
 obtain ⟨y,d,e,h,m⟩:=dock ι x (t×ˢ (Finset.univ:Finset N))
   (fun j a=>f j.1 a j.2) (fun j=>c j.1)
 refine ⟨c,y,?_,d,e,h.trans ?_,fun i hi l=>
   m (i,l) (Finset.mem_product.mpr ⟨hi,Finset.mem_univ _⟩)⟩
 · exact fun i=>⟨Band.subset_iff.mpr ⟨le_rfl,(r i).trans (big _ (b i).pos).le⟩,
     big _ (b i).pos⟩
 · simp only [w,Finset.sum_const,Finset.card_product,Finset.card_univ,nsmul_eq_mul,Nat.cast_mul]
   have lo:t.card* δ≤ ε:=by
     rw [show δ= ε/(t.card+1:ℝ) from rfl,←mul_div_assoc,div_le_iff₀ (by positivity)]
     linarith only [p]
   linarith only [mul_le_mul_of_nonneg_left lo (Nat.cast_nonneg (α:=ℝ) (Fintype.card N))]
end Sharp.Protocols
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
open Spectrum
structure Overlap (b l r:Band):Prop where
 left:l.a=b.a
 right:r.b=b.b
 overlap:r.a<l.b
variable {b l r:Band} {ι:K →+* F} {m:ℕ}
theorem Overlap.tag (h:Overlap b l r) {x:Desk P α} {X:α→𝓞 K}
   (left:PowerTag ι l m x X) (right:PowerTag ι r m x X):
   PowerTag ι b m x X:=by
 obtain ⟨z,p,q⟩:=exists_between h.overlap
 intro v G c hc
 rcases le_or_gt z c.a with low|low
 · exact right v G c ⟨p.trans_le low,by rw [h.right];exact hc.2⟩
 rcases le_or_gt c.b z with high|high
 · exact left v G c ⟨by rw [h.left];exact hc.1,high.trans_lt q⟩
 let i:Band:=⟨c.a,z,c.pos,low⟩
 let j:Band:=⟨z,c.b,c.pos.trans low,high⟩
 have e:G.slab c∩half G.H z= G.slab i:=by
   ext k
   rw [Set.mem_inter_iff,G.mem_slab,G.mem_slab,mem_half,G.inner_H]
   exact ⟨fun h=>⟨h.1.1,h.2⟩,fun h=>⟨⟨h.1,h.2.trans high⟩,h.2⟩⟩
 have f:G.slab c∩half (-G.H) (-z)= G.slab j:=by
   ext k
   rw [Set.mem_inter_iff,G.mem_slab,G.mem_slab,mem_half,inner_neg_left,G.inner_H,
    neg_lt_neg_iff]
   exact ⟨fun h=>⟨h.2,h.1.2⟩,fun h=>⟨⟨low.trans h.1,h.2⟩,h.1⟩⟩
 have cut:IsCut (G.slab c) G.H z:=⟨G.slab_cell _,G.H_ne_zero,fun _=>j.pos.ne'⟩
 let component (b:Band):=(x.world v).M.oe G (G.slab b) ((x.world v).signal X)
 have eq:component i+component j=component c:=by
   apply Over.ext (Module.Free.chooseBasis ℤ (𝓞 K))
   intro a
   rw [map_add]
   unfold component
   rw [Model.coord_oe,Model.coord_oe,Model.coord_oe,←e,←f]
   exact (x.world v).M.wact.cut G cut _
 unfold component at eq
 rw [World.Tag,←eq]
 exact add_mem (left v G i ⟨by rw [h.left];exact hc.1,q⟩)
   (right v G j ⟨p,by rw [h.right];exact hc.2⟩)
theorem Overlap.batch (h:Overlap b l r) {x:Batch P K}
 (left:x.Tagged ι l m) (right:x.Tagged ι r m):
 x.Tagged ι b m:=fun a=>h.tag (left a) (right a)
structure HalfBand (b c:Band):Prop where
 short:c.b≤(3/2)*c.a
 length:b.ell≤16*c.ell
private theorem tangent (b:Band):
  (b.b-b.a)/b.b≤b.ell∧b.ell≤(b.b-b.a)/b.a:=by
 rw [Band.ell,sub_div,sub_div]
 have p:=div_pos b.pos' b.pos
 rw [div_self b.pos'.ne',div_self b.pos.ne']
 exact ⟨by rw [←inv_div];exact one_sub_inv_le_log_of_pos p,log_le_sub_one_of_pos p⟩
private theorem length (b c:Band)
  (endpt:c.b≤2*b.a) (span:(b.b-b.a)/2≤c.b-c.a):
  b.ell≤16*c.ell:=by
 apply (tangent b).2.trans
 rw [div_le_iff₀ b.pos]
 have q:=(div_le_iff₀ c.pos').mp (tangent c).1
 nlinarith [mul_le_mul_of_nonneg_left endpt c.ell_pos.le,mul_pos c.ell_pos b.pos]
open Filter Topology
theorem split_band (b:Band) (ratio:b.b≤2*b.a)
   {ε:ℝ} (p:0< ε) (x:ℝ):
   ∃l r,HalfBand b l∧HalfBand b r∧Overlap b l r∧
     l.ell+r.ell≤b.ell+ ε∧(l.mu+r.mu)*x≤b.mu*(x+1):=by
 let l:Band:=⟨b.a,(b.a+b.b)/2,b.pos,by linarith only [b.lt]⟩
 have mid:l.b=(b.a+b.b)/2:=rfl
 have m:(2/3)*b.b<l.b:=by linarith only [mid,ratio,b.pos]
 have i: ∀ᶠ t in 𝓝 l.b,log l.b-log t< ε:=
   ((continuousAt_const.sub (continuousAt_id.log l.pos'.ne')).eventually
     (gt_mem_nhds (by simpa using p)))
 have j: ∀ᶠ t in 𝓝 l.b,(t⁻¹-l.b⁻¹)*x<b.mu:=
   (((continuousAt_id.inv₀ l.pos'.ne').sub continuousAt_const).mul continuousAt_const).eventually
     (gt_mem_nhds (by simpa using b.mu_pos))
 obtain ⟨t,hi,⟨ht,he⟩,hf⟩:=(self_mem_nhdsWithin (a:=l.b) (s:=Set.Iio l.b)
   |>Eventually.and <| (((lt_mem_nhds m).and i).and j).filter_mono nhdsWithin_le_nhds).exists
 change t<l.b at hi
 let r:Band:=⟨t,b.b,by linarith only [ht,b.pos'],by linarith only [hi,mid,b.lt]⟩
 refine ⟨l,r,⟨?_,length b l ?_ ?_⟩,⟨?_,length b r ratio ?_⟩,⟨rfl,rfl,hi⟩,?_,?_⟩
 · dsimp only [l];linarith only [ratio]
 · linarith only [ratio,mid,b.pos]
 · dsimp only [l];linarith
 · dsimp only [r];linarith only [ht]
 · dsimp only [r];linarith only [mid,hi]
 · rw [Band.ell_eq,Band.ell_eq,Band.ell_eq]
   dsimp only [l,r] at he ⊢
   linarith only [he]
 · unfold Band.mu at hf ⊢
   dsimp only [l,r] at hf ⊢
   linarith only [hf]
end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
end
end
noncomputable section
section
namespace OAI.NumberTheory.RankCircuits.Assembly
open NSA Growth HX HX.Obj Square Igneous Freeze VF
variable [PlaceAPI] {z:Archive}
open Param St Filter Real
section
omit [PlaceAPI]
namespace Bench
variable {g:Scale} {A:Arena g} {V:A.Obj} {F:Type*} {B:Bench V F}
 {X:V.Pt} {k L:ℝ}
set_option synthInstance.maxSize 2048 in
lemma ray_reach (hk:0<k) (hL:0≤L)
  (ray: ∀t:ℝ,0< t→ ∃Y:V.Pt,Capped (X.d Y) (√k*t)∧
    B.Moreau Y (L/(2*t)) (L*(1+k*t/2)))
  {D H} (f:B.Reach X D H):
  L≤H+L*√k*D:=by
 have u: ∀ᶠ t:ℝ in atTop,L≤H+L*√k*D+(L*D^2/2)/t:=by
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  obtain ⟨Y,d,m⟩:=ray t ht
  have e:=m.lower (by positivity) (f.trans d)
  field_simp at e ⊢
  linear_combination e+L*t^2*Real.sq_sqrt hk.le
 have:=ge_of_tendsto (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)) u
 simpa
set_option synthInstance.maxSize 2048 in
lemma Floor.ray {y:g.R} (hk:0<k) (nn:0≤y) (st:HasSt y L) (r:B.Floor)
   (ray:L≠0→ ∀t:ℝ,0< t→ ∃Y:V.Pt,Capped (X.d Y) (√k*t)∧
     B.Moreau Y (L/(2*t)) (L*(1+k*t/2)))
   {f} (h:B.test f):
   (AlmostLE (2) (y) (B.cost f+y*g.ofReal (√k)*(B.pt f).d X)):=by
 have n:=r f h
 have p:0< g.ofReal (√k):=(St.cast_lt ..).mpr (by positivity)
 have l:0≤L:=(HasSt.le .zero st).mpr (AlmostLE.of_le nn)
 by_cases hz:L=0
 · subst L
   apply AlmostLE.trans (AlmostEq.le st)
   rw [EmbedStd.zero]
   exact AlmostLE.trans n (.of_le (le_add_of_nonneg_right (mul_nonneg (mul_nonneg nn p.le) (Arena.Pt.d_nonneg ..))))
 by_contra e
 have d:=Arena.Pt.d_nonneg (B.pt f) X
 have b:=lt_of_not_ge (fun q=>e (AlmostLE.of_le q))
 have u:=Much.abs_lt n
 rw [abs_one] at u
 have low: -(1:g.R)≤B.cost f:=by
   have w:=(le_max_left (0-B.cost f) 0).trans ((le_abs_self _).trans u.le)
   rw [zero_sub] at w
   exact neg_le.mp w
 have coeff:=st.mul (HasSt.ofReal g (√k))
 have nz:=mul_ne_zero hz (Real.sqrt_pos.mpr hk).ne'
 have i:=coeff.inv nz
 have pos:0<y*g.ofReal (√k):=lt_of_le_of_ne (mul_nonneg nn p.le) fun h=>nz (coeff.unique (by rw [←h];exact HasSt.zero))
 have w:=(st.add HasSt.one).mul i
 have q:(B.pt f).d X≤(y+1)*(y*g.ofReal (√k))⁻¹:=by
   rw [←div_eq_mul_inv,le_div_iff₀ pos,mul_comm]
   linarith only [b,low]
 have s:=has_sts ((Grow.of_abs_le ((abs_of_nonneg d).le.trans (q.trans (le_abs_self _)))).trans w.bdd)
 have upper:B.cost f≤y:=(le_add_of_nonneg_right (mul_nonneg pos.le d)).trans b.le
 have fbound:=st.add HasSt.one
 have ab:|B.cost f|≤|y+1|:=by
   rw [abs_of_nonneg (add_nonneg nn zero_le_one)]
   exact abs_le.mpr ⟨by linarith only [low,nn],by linarith only [upper]⟩
 have v:=has_sts ((Grow.of_abs_le ab).trans fbound.bdd)
 have t:=ray_reach hk l (ray hz) (Reach.of_test h (.st s) (.st v))
 exact e ((st.le (v.add (coeff.mul s))).mp t)
end Bench
end
namespace Cab
variable {F:Cab z}
set_option synthInstance.maxSize 2048 in
lemma owned_d (j:(NSA.fixed ℤ)) (p q:Param) (e:p.θ=q.θ):
  HasSt ((F.owned boot j p).d (F.owned boot j q)) (ρ (z.rankR) p q):=by
 have h:=F.sky_diag (s:=boot) (later71 boot_good (ScaleSeq.QS_strictMono.monotone (by decide:50000≤1000000))) p q e
 rw [F.sky_eq,F.sky_eq,e,Arena.Obj.Iso.d] at h
 rw [owned,owned,Flag.smul_eq,Flag.smul_eq,←view_unitPt,←view_unitPt,Arena.Obj.Iso.d]
 exact h
set_option synthInstance.maxSize 2048 in
omit [PlaceAPI] in
def rate (z:Archive) (p:Param):=z.rankR*exp (p.v+p.c)
set_option synthInstance.maxSize 2048 in
omit [PlaceAPI] in
lemma rate_pos (z:Archive) (p:Param):0<rate z p:=
 mul_pos z.rankR_pos (exp_pos _)
variable [SQ.Passage] [SQ.PassagePlus]
set_option synthInstance.maxSize 2048 in
lemma Lit.boot_scalar (rays:F.Lit) (p:Param) (e:p.θ=0)
  {j:(NSA.fixed ℤ)} (h:(Grow (2) (phase 1 j) (1))):
  let y:=((z.main.G)).ofReal (rate z p)*(((z.main.G)).res (phase 1 j))^2
  (∃Y:ℝ,HasSt y Y∧
    (voucher z boot (z.main.G.res boot.nu) couponCap).Recovery (F.owned boot j p) Y)∧
  (∀F',(voucher z boot (z.main.G.res boot.nu) testCap).test F'→
    (AlmostLE (2) (y) ((voucher z boot (z.main.G.res boot.nu) testCap).cost F'+
     y*((z.main.G)).ofReal (√(b (z.rankR)))*F'.unitPt.d (F.owned boot j p)))):=by
 intro y
 let q:=p.shear (sts (phase 1 j))
 have s:HasSt (phase 1 j) q.θ:=by
  simpa [q,shear,e] using has_sts h
 have eq:F.owned boot j q= F.owned boot j p:=by
  rw [owned,owned,show std q=HParam.shear (std p) (std (sts (phase 1 j))) from (Pin27.mapStd₂ Param.shear p _).symm,
    F.lamp_shear]
 have t:HasSt (((z.main.G)).res (phase 1 j)) q.θ:=by
  have g:=Scale.res_approx (B35.unif h z.main.G)
  have m:AlmostEq 2 (phase 1 j) (z.main.G.res (phase 1 j)).val:=
    fun v=>g v.weaken
  exact HasSt.val.mp (AlmostEq.trans m.symm s)
 have u:HasSt y (L (z.rankR) q):=by
  rw [show L (z.rankR) q=rate z p*q.θ^2 by unfold L rate;simp [q,shear];ring]
  exact (HasSt.ofReal _ _).mul (t.pow 2)
 rw [←eq]
 have a:=CalSlot.boot' (z:=z)
 have c:=rays.coupons.boot' (a.rent F rays.lease)
 refine ⟨⟨_,u,by simpa using c.recover q j s⟩,fun F' hf=>?_⟩
 have hp:=b_pos z.rankR_pos
 refine Bench.Floor.ray hp (mul_nonneg ((St.cast_lt ..).mpr (rate_pos ..)).le (sq_nonneg _)) u
  (a.floor cash71 mod71) ?_ hf
 intro l x hx
 have hz:q.θ≠0:=fun w=>l (by simp [L,w])
 refine ⟨_,Capped.st ?_,c.ray q hz j s x hx⟩
 have st:=owned_d (F:=F) j q (step (z.rankR) q x) rfl
 rwa [ρ,dsq_step z.rankR_pos,sqrt_mul hp.le,sqrt_sq hx.le] at st
end Cab
end OAI.NumberTheory.RankCircuits.Assembly
end
end
noncomputable section
section
namespace OAI.NumberTheory.RankCircuits.Assembly
open NSA Growth HX HX.Obj Square Igneous Freeze VF ScaleSeq NSA.Pin35
variable [PlaceAPI] {z:Archive}
section
omit [PlaceAPI] in
set_option synthInstance.maxSize 2048 in
theorem std_has (z:Archive) (p:Nat.Primes):z.main.Has (std p):=
 Camp.main.standard_mem p
set_option synthInstance.maxSize 2048 in
theorem std_pays (z:Archive) (p:Nat.Primes):std p∈z.torque.roof.pays:=
 (z.torque.pays_iff _).mpr ⟨std_has _ _,fun h=>h.not_small (Archive.numStd p)⟩
variable {p:Nat.Primes} (h:p∉z.E.bad)
include h
omit [PlaceAPI] in
set_option synthInstance.maxSize 2048 in
theorem clean_test:TestPrime z.E (std p):=by
 have cap:std (p.val:ℝ)≤ master z.E:=by
  have m:Much 2 1 (master z.E):=fun r=>(master_size z.E).2.1 r.weaken
  have b:=((grow_std (p.val:ℝ)).trans_much m).abs_lt
  rw [abs_of_pos (master_pos _)] at b
  exact (le_abs_self _).trans b.le
 revert cap
 refine (ask (ad start (job z.E)) _).use ?_
 rintro ⟨_,J⟩ u
 exact ⟨h,by exact_mod_cast u⟩
omit [PlaceAPI] in
set_option synthInstance.maxSize 2048 in
theorem clean_separate (q:Nat.Primes) (w:q.val<11):std p≠std q:=
 Archive.sepStd _ _ (w.trans_le (z.E.clean_large _ h)).ne'
set_option synthInstance.maxSize 2048 in
theorem clean_not₀:std p≠z.torque.p₀:=
 clean_separate h _ (by decide)
set_option synthInstance.maxSize 2048 in
theorem clean_coat:z.torque.coat (std p)= .canon:=by
 have n₁:std p≠z.torque.p₁:=clean_separate h _ (by decide)
 have n₂:std p≠z.torque.p₂:=clean_separate h _ (by decide)
 have g: ¬z.main.k.Ram (std p):=by
  intro r
  have i:=z.staff.ram _ r
  apply h
  exact ((Transfer.Prog.tr_readProp _ (fun u:(_:Unit)×Nat.Primes=>u.2∈z.E.bad) _ _
   (Transfer.Prog.models_push _ (fun _=>Nat.Primes) (fixed Nat.Primes) _ (std p) _ _
    Transfer.Prog.models_empty (rep_std .first p))).mp i).exists.choose_spec
 rw [z.torque.coat_off (clean_not₀ h),z.torque.base_at]
 simp [clean_not₀ h,n₁,n₂,g]
omit [PlaceAPI] in
set_option synthInstance.maxSize 2048 in
theorem clean_landing {s} (l:z.main.Live s):
   Landing z s (std p) .canon:=
 ⟨l,std_has _ _,clean_test h,by
   have e:Mode.canon.shift=0:=by
    refine (ask start _).use ?_
    rintro _
    rfl
   unfold Station.PilotMode
   rw [e,Params.load_zero,abs_zero]
   exact zero_le_two.trans z.main.d.two_le⟩
end
variable {s:Slot}
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 510000 in
lemma coat_barDy (hs:z.main.Live s) {p} (hp:z.main.Has p) (h):
  (z.torque.body s 0).barDy p h=z.main.barDy s p (z.torque.coat p) h:=by
 have hm:=z.torque.ready_coat.worn p hp
 funext X
 apply HX.Obj.Flag.ext
 intro u
 have r:=z.torque.slot_red (M:=z.torque.coat) hs hp 0 hm
 refine ((z.torque.body s 0).cut_barDy h X hp u).trans ?_
 refine Eq.trans ?_ (z.main.cut_barDy (s:=s) (h:=h) hp (z.torque.coat p) X u).symm
 exact congrArg ((z.main.Y s p (z.torque.coat p)).toBar h).image (congrFun r (X.cut u))
set_option synthInstance.maxSize 2048 in
def Thick (z:Archive) (h:Camp.main.G.R):=
 0<h∧h≤z.main.G.res z.main.bar∧Grow (2) (1) (h)
variable {p:HPrime} {h:Camp.main.G.R}
omit [PlaceAPI] in
set_option synthInstance.maxSize 2048 in
lemma thick_volume (hp:z.main.Has p) (hs:s.Good gS) (d:Thick z h) (m:Mode):
  ((z.main.Y s p m).bar h).volumeUnit=h*(z.main.X s).volumeUnit:=by
 have a:s.Good z.main.u:=Slot.good37 hs (QS_strictMono.monotone (by decide:1000000≤200000000))
 have eq:=(z.main.barDye_homothetic (s:=s) hp d.1.le d.2.1 m).total
 rw [z.main.volumeUnit_X_eq_dim a,←eq]
 apply volumeUnit_eq
 rw [eq,←z.main.volumeUnit_X_eq_dim a,z.main.volumeUnit_X a]
 have g:gS<z.main.G:=gS_brisk.trans_le (brisk_G z)
 have d0:Denom gS (z.main.G.res s.mu):=(Denom.res g.le s.mu_pos (Slot.mu35 hs.1) (Slot.miMu37 hs)).1
 apply C38.unit g (mul_nonneg d.1.le d0.pos.le)
 have k:gS.Mod h.val⁻¹:=(C38.changeG (x:=h⁻¹) (y:=1) g.le).mp d.2.2.inv_bounded.weaken
 apply C38.nz _ (show 0<(h*(z.main.G.res s.mu)).val from mul_pos d.1 d0.pos)
 rw [Scale.R.val_mul,mul_inv]
 exact k.mul d0.regular
omit [PlaceAPI] in
set_option synthInstance.maxSize 2048 in
lemma thick_nd (hp:z.main.Has p) (hs:s.Good gS) (d:Thick z h) (m:Mode)
   (X Y:(z.main.X s).Flag):
   (z.main.barDy s p m h X).nd (z.main.barDy s p m h Y)≤X.nd Y:=by
 have hm:=z.main.barDye_homothetic (s:=s) hp d.1.le d.2.1 m
 unfold Station.barDy
 rw [(z.main.home s m).barDy_eq _ _ hp,(z.main.home s m).barDy_eq _ _ hp]
 apply Arena.Pt.d_le_of_owe_le<;> intro a _
 · exact hm.nowe (thick_volume hp hs d m) X Y a
 · exact hm.nowe (thick_volume hp hs d m) Y X a
namespace Cab
variable {F:Cab z}
set_option synthInstance.maxSize 2048 in
def afterglow (F:Cab z) (s) (p:HPrime) (h) (a:Param):=
 (z.main.barDy s p .canon h (F.orbit s (std a))).unitPt
set_option synthInstance.maxSize 2048 in
theorem PAS.afterglow_slip (r:F.PAS) (land:Landing z s p .canon)
  (hs:s.Good gS) (d:Thick z h):
  Slip (F.afterglow s p h):=by
 intro a b k
 let w:=std k*hsqrt s.a
 let i:=land.deck.swing F.torch F.air.home (iconst _ w)
 let j:=view (i.bar h)
 let u:=F.afterglow s p h
 have taxi:land.Taxi (F.glide s w) i:=
  land.taxi_swing_const _ Pas.vol_volLong (by
   exact Grow.change (((QS 25000000).mod_std k).mul
    (hs.1.1.root24.mono (QS_strictMono.monotone (by decide:1000000≤25000000)))) (QS_cmp _).1)
 have n (x:Param):Much (2) ((j (u x)).d (u (x.shear k))) (1):=by
  have cold:=r.glide hs x k
  rw [sky,sky,view_unitPt] at cold
  unfold j u afterglow
  rw [view_unitPt,Station.barDy,←taxi.spec.barDy_move]
  apply OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.trans_much _ cold
  apply OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.of_abs_le
  rw [abs_of_nonneg (Arena.Pt.d_nonneg ..),abs_of_nonneg (Arena.Pt.d_nonneg ..)]
  exact thick_nd land.prime hs d _ _ _
 change AlmostEq (2) ((u _).d (u _)) ((u a).d (u b))
 rw [←j.d (u a)]
 exact AlmostEq.symm (Grow.trans_much (Grow.of_abs_le
  ((Arena.Pt.abs_d_sub_pair (j (u a)) (u (a.shear k)) (j (u b)) (u (b.shear k))).trans
   (le_abs_self _))) (Much.add (n a) (n b)))
set_option synthInstance.maxSize 2048 in
theorem Lit.afterglow [SQ.Passage] [SQ.PassagePlus] (r:F.Lit)
  {P:Nat.Primes} (hp:P∉z.E.bad) (hs:Limp s) (d:Thick z h)
  (sh:Sheet z.rankR (F.sky s)):
  Sheet z.rankR (F.afterglow s (std P) h):=by
 have band:LeanBand s:=⟨Slot.good37 hs.1 (QS_strictMono.monotone (by decide:90000≤1000000)),hs.2.1⟩
 have l:=clean_landing hp (z.main.live (Slot.later35 band.1.1 (QS_strictMono.monotone (by decide:1000000≤200000000))))
 have k:=Shelter.hot (a:=z.torque.body s 0) (std_pays z P) d.1 d.2.1 d.2.2
  (fun a=>F.orbit s (std a)) (shelter r.gauges hs sh) (r.pas.ui band)
 rw [coat_barDy l.slot l.prime,clean_coat hp] at k
 exact k (r.pas.afterglow_slip l band.1 d)
end Cab
end OAI.NumberTheory.RankCircuits.Assembly
end
end
noncomputable section
section
namespace OAI.NumberTheory.RankCircuits.Assembly
open NSA Growth HX HX.Obj Square Igneous Freeze VF
variable [PlaceAPI] {z:Archive}
open Param ScaleSeq Filter
open scoped Whisk
section
omit [PlaceAPI]
open Cardinal NSA.ShelfModel in
set_option synthInstance.maxSize 2048 in
instance:Common (fixed Param):=⟨by
 change Truth (Lift.map (fun A=>#A≤ 𝔠) (std Param))
 obtain ⟨j,_,_⟩:=exists_rep_hy (fixed Param)
 refine (rep_truth (Lift.rep_map (fun A=>#A≤ 𝔠) (rep_std j Param))).mpr
  (Eventually.of_forall fun _=>?_)
 have e:Function.Injective (fun p:Param=>(p.h,p.v,p.θ,p.c)):=by
  intro p q h;cases p;cases q;simpa using h
 exact (mk_le_of_injective e).trans (by simp [mk_prod,mk_real])⟩
set_option synthInstance.maxSize 2048 in
def MCoords (ω:(NSA.fixed ℝ)) (p:HParam):=
 (Grow (ω) (p.h) (1))∧(Grow (ω) (p.v) (1))∧(Grow (ω) (p.θ) (1))∧(Grow (ω) (p.c) (1))
set_option synthInstance.maxSize 2048 in
theorem mcoords (ω) {p:HParam} (hp:NS p):MCoords ω p:=by
 rw [HParam.ns_iff] at hp
 exact ⟨Grow.weaken hp.1,Grow.weaken hp.2.1,Grow.weaken hp.2.2.1,Grow.weaken hp.2.2.2⟩
set_option synthInstance.maxSize 2048 in
def MF (ω:(NSA.fixed ℝ)) (s:Slot):=
 (Grow (ω) (s.a) (1))∧(Grow (ω) (1) (s.a))
set_option synthInstance.maxSize 2048 in
def Tack (ω:(NSA.fixed ℝ)) (s:Slot):=
 s.Good gS∧MF ω s∧(Grow (2) (s.ell) (thread))∧(Grow (2) (thread) (s.ell))∧thread≤ s.t
end
namespace Cab
variable {F:Cab z} {s:Slot} {p q:HParam} {a b:Param}
set_option synthInstance.maxSize 2048 in
theorem PAS.near_sky (r:F.PAS) (h:LeanBand s) (hp:Near p a):
  (Much (2) ((F.orbit s p).unitPt.d (F.sky s a)) (1)):=by
 have e:=HParam.ρ_near (.of_std z.rankR) hp (near_std a)
 simp only [Param.ρ_self] at e
 have E:HasSt (z.main.G.res (HParam.ρ (std z.rankR) p (std a))) 0:=by
  apply HasSt.val.mp
  apply e.of_approx
  exact fun g=>(Scale.res_approx (G:=z.main.G) (Grow.weaken e.bdd)).symm (Grow.weaken g)
 have X:=(r.upper h.1 h.2 (show NS p from ⟨_,hp⟩) (ns_std a)).trans
  (AlmostEq.le (show AlmostEq 2 _ (0:z.main.G.R) from (E.eq HasSt.zero).mp rfl))
 unfold AlmostLE at X
 rw [sub_zero,max_eq_left (Arena.Pt.d_nonneg ..)] at X
 exact X
set_option synthInstance.maxSize 2048 in
theorem PAS.near (r:F.PAS) (h:LeanBand s) (sh:Sheet z.rankR (F.sky s))
  (hp:Near p a) (hq:Near q b):
  HasSt ((F.orbit s p).nd (F.orbit s q)) (ρ z.rankR a b):=by
 apply (sh a b).of_approx
 exact Grow.trans_much (Grow.of_abs_le (((F.orbit s p).unitPt.abs_d_sub_pair
  (F.sky s a) (F.orbit s q).unitPt (F.sky s b)).trans (le_abs_self _)))
  (Much.add (r.near_sky h hp) (r.near_sky h hq))
set_option synthInstance.maxSize 2048 in
theorem PAS.exact (r:F.PAS) (h:LeanBand s) (sh:Sheet z.rankR (F.sky s))
  (hp:NS p) (hq:NS q):
  (AlmostEq (2) (((F.orbit s p).nd (F.orbit s q)).val) (HParam.ρ (std z.rankR) p q)):=by
 obtain ⟨_,a⟩:=hp
 obtain ⟨_,b⟩:=hq
 exact AlmostEq.trans (HasSt.val.mpr (r.near h sh a b))
  (AlmostEq.symm (HParam.ρ_near (.of_std z.rankR) a b))
variable [SQ.Passage] [SQ.PassagePlus]
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 850000 in
theorem Lit.spread (r:F.Lit):
   ∀ᶠ ω in Swell,∀s:Slot,∀p q,MF ω s→((Grow (ω) (s.ell) (thread)))→((Grow (ω) (thread) (s.ell)))→
   s.t= thread→MCoords ω p→MCoords ω q→
   (AlmostEq (ω) (((F.orbit s p).nd (F.orbit s q)).val) (HParam.ρ (std z.rankR) p q)):=by
 have hG: ⊥ <Camp.main.G:=bot_le.trans_lt (gS_brisk.trans_le (brisk_G z))
 unfold MF MCoords
 apply swPair
 apply swPair
 apply swIntro
 intro f
 refine Whisk.overspill ?_ ?_
 · rw [Whisk.Test.mk_all]
   apply (Whisk.Test.legal_all.app (legal_auto ShelfGrid)).app (legal_auto (inferInstance:Testable ShelfGrid)) |>.app
   simp only [Whisk.Test.mk_imp,Whisk.Test.mk_nand,Whisk.Test.neg_const,
    Whisk.Test.mk_ngrow,Whisk.Test.mk_much,
    ←OAI_S2Pin.NumberTheory.RankCircuits.Growth.almostEq_eq,Whisk.Test.mk_eq,HParam.ρ,HParam.root13]
   refine legal_fun fun I _ x=>?_
   have y:=(legal_ieval_const f).map x
   have b:=legal_ifst.map y
   have a:=legal_ifst.map b
   have c:=legal_isnd.map b
   have d:=legal_isnd.map y
   have e:=Lift.plot_map Stamp.toBand a
   have u:=Lift.plot_map Band.a e
   have v:=Lift.plot_map Band.ell e
   have t:=Lift.plot_map Stamp.t a
   have ne:=legal_not.map (((legal_internal_eq.map (legal_auto (fixed ℝ) I)).app t).app (legal_auto thread I))
   have g:=z.main.legal_X.map a
   have l:=F.legal_orbit.map a
   have m:=((Flag.legal_nd.map g).app (l.app c)).app (l.app d)
   have w:=(Whisk.legal_res hG).map m
   have q:=(Whisk.legal_flake.map (Lift.plot_map Real.sqrt
    (Lift.plot_map₂ (fun η:ℝ×Param=>Param.dsq η.1 η.2)
     (Lift.plot_map₂ Prod.mk (legal_auto (std z.rankR) I) c) d)))
   have one:=legal_auto (1:fixed ℝ) I
   have th:=legal_auto thread I
   let either:=Whisk.Test.legal_either
   let mc:=Whisk.Test.legal_much
   let le:=Whisk.Test.legal_le
   have right:=(Whisk.Test.legal_both.map ((le.map w).app q)).app ((le.map q).app w)
   have axes {r:I→HParam} (h:Plot r):Plot (fun i=>Whisk.Test.either
      (Whisk.Test.much 1 (r i).h) (Whisk.Test.either (Whisk.Test.much 1 (r i).v)
       (Whisk.Test.either (Whisk.Test.much 1 (r i).θ) (Whisk.Test.much 1 (r i).c)))):=
    (either.map ((mc.map one).app (Lift.plot_map Param.h h))).app
     ((either.map ((mc.map one).app (Lift.plot_map Param.v h))).app
       ((either.map ((mc.map one).app (Lift.plot_map Param.θ h))).app ((mc.map one).app (Lift.plot_map Param.c h))))
   exact (either.map ((either.map ((mc.map one).app u)).app ((mc.map u).app one))).app
    ((either.map ((mc.map th).app v)).app ((either.map ((mc.map v).app th)).app
      ((either.map (Whisk.Test.legal_const.map ne)).app
        ((either.map (axes c)).app ((either.map (axes d)).app right)))))
 intro i a b c d hp hq
 have n:Needle (ifst (ifst (f i))):=⟨a.1,a.2,b,c,d⟩
 exact r.pas.exact ⟨later71 n.good (QS_strictMono.monotone (by decide:100000≤1000000)),small71 b⟩ (r.needle n)
   (HParam.ns_iff.mpr hp) (HParam.ns_iff.mpr hq)
set_option synthInstance.maxSize 2048 in
theorem Lit.tack (r:F.Lit):
  ∀ᶠ ω in Swell,∀s,Tack ω s→Sheet z.rankR (F.sky s):=by
 filter_upwards [r.spread] with ω e
 intro s h p q
 rcases h with ⟨gs,m,b,c,d⟩
 let k:=Slot.mk s.I thread (inv_pos.mpr (Q_pos _)) s.b_le
 have i:k.I= s.I:=Slot.I_mk ..
 have j:k.t= thread:=Slot.t_mk ..
 have a:k.a= s.a:=congrArg HB.a i
 have w:k.ell= s.ell:=congrArg HB.ell i
 have gk:k.Good gS:=by
  unfold Slot.Good Slot.Mod
  rw [a,j,w]
  have i:=N36.mq (by decide:100000≤1000000)
  exact ⟨⟨gs.1.1,gs.1.2.1,B35.down gS.mod_one (inv_pos.mpr (Q_pos _)).le
   (inv_le_one_of_one_le₀ (by simpa only [abs_one,abs_of_pos (Q_pos 100000)] using (Much.abs_lt (Q_large 100000).2).le))⟩,by rw [thread,inv_inv];exact i,gs.2.2⟩
 have sharp:HasSt ((F.sky k p).d (F.sky k q)) (ρ z.rankR p q):=by
  apply HasSt.val.mp
  unfold sky
  have h:MF ω k:=by unfold MF;rw [a];exact m
  have i:=e k _ _ h (by rw [w];exact b.weaken) (by rw [w];exact c.weaken) j
   (mcoords ω (ns_std p)) (mcoords ω (ns_std q))
  exact AlmostEq.trans (fun v=>i v.weaken) (HParam.ρ_near (.of_std z.rankR) (near_std p) (near_std q))
 exact AlmostLE.antisymm (r.pas.short ⟨gs,small71 b⟩ p q)
  ((AlmostEq.symm sharp).le.trans (r.pas.thicker gk gs a (congrArg HB.b i)
   (by rw [w];exact small71 b) (j.trans_le d) (ns_std p) (ns_std q)))
end Cab
end OAI.NumberTheory.RankCircuits.Assembly
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof
open Config Clock Filter
open scoped Topology NumberField
variable {S:Scene} {K:Type} [Field K] [NumberField K] {C:Costs S K}
variable {Ω Ω' α β:Type}
open Spectrum
variable {v:FinPlace K}
open scoped RealInnerProductSpace Pointwise
def Far (x:Clock→Session S v Ω) (h:ℝ) (f:Ω→α) (F:Frame S) (U:Set F.M):=
 ∀B:ℝ, ∀ᶠ s in horizon, ∃z:F.M,
  (x s).c.Holds (Scene.shift h (F.site z)) f∧ ∀q∈U,B≤ ⟪z,q⟫
variable [Finite Ω] [Nonempty Ω]
variable {x:Clock→Session S v Ω} {R:Spectrum.Arena C v.2}
variable {h:ℝ} {a:Ω→α} {w:World S v.1 α}
variable {f:α→β} {F:Frame S} {U:Set F.M}
lemma Sees.wall (hx:Sees R x h a w) (i:IsCell U) (d:Far x h (f∘a) F U)
  (g:β→Cp v.1) (hg: ∀b, ‖g b‖ ≤1):
  w.N ((Word.leaf (g∘f)).cut F U i)=0:=by
 refine le_antisymm ?_ (norm_nonneg _)
 apply ge_of_tendsto' Real.tendsto_exp_neg_atTop_nhds_zero
 intro B
 apply le_of_tendsto (hx.atWord _)
 filter_upwards [hx.exposed,d B] with s o t
 obtain ⟨z,hz,e⟩:=t
 exact R.wall o.valid h F z _ (o.held.comp (g∘f)) (hz.comp g) (fun _=>hg _) i B e
lemma Sees.proj_zero (hx:Sees R x h a w) (i:IsCell U) (d:Far x h (f∘a) F U)
  (g:β→Ainf v.1):
  w.proj F U (g∘f)=0:=by
 rw [World.proj_eq_zero_iff _ F i]
 intro j
 let t:=(v.1.val:ℝ)^j
 have ht:0< t:=Model.scale_pos _ _
 have dz:Far x h (f∘a) F (t•U):=by
  intro B
  filter_upwards [d (B/t)] with _ k
  obtain ⟨z,m,e⟩:=k
  refine ⟨z,m,?_⟩
  rintro _ ⟨q,hq,rfl⟩
  rw [real_inner_smul_right]
  exact (div_le_iff₀' ht).mp (e q hq)
 exact hx.wall (i.smul ht) dz (fun b=>W.ghost j (g b)) (fun _=>W.norm_ghost_le ..)
omit [Finite Ω] [Nonempty Ω] [NumberField K] in
lemma far_ray {g:Ω→α} (n:F.M)
   (hn: ∃b>0, ∀q∈U,b≤ ⟪n,q⟫)
   (ray: ∀e:ℝ,0≤e→ ∀ᶠ s in horizon, ∃t:ℝ,e≤ t∧
    (x s).c.Holds (Scene.shift h (t•F.site n)) g):
   Far x h g F U:=by
 intro B
 obtain ⟨b,bp,bq⟩:=hn
 filter_upwards [ray (max 0 (B/b)) (le_max_left ..)] with s r
 obtain ⟨t,ht,m⟩:=r
 obtain ⟨tp,tq⟩:=max_le_iff.mp ht
 refine ⟨t•n,?_,?_⟩
 · rw [Frame.site,Scene.Apt.site_smul _ tp]
   exact m
 · intro q hq
   rw [real_inner_smul_left]
   exact ((div_le_iff₀ bp).mp tq).trans (mul_le_mul_of_nonneg_left (bq q hq) tp)
lemma Sees.vanish (hx:Sees R x h a w)
  (d: ∀e:ℝ, ∀ᶠ s in horizon, ∃t:ℝ,e≤ t∧
   (x s).c.Holds (S.core t) (f∘a)):
  w.Vanish f:=by
 rintro F U i ⟨u,_,up,uq⟩
 apply hx.proj_zero i
 apply far_ray F.H ⟨u,up,fun q hq=>by rw [F.inner_H];exact (uq hq).1.le⟩
 intro e ep
 filter_upwards [d (e+h)] with _ r
 obtain ⟨t,ht,m⟩:=r
 have le:=le_sub_iff_add_le.mpr ht
 refine ⟨t-h,le,?_⟩
 rw [Frame.site_H,Scene.smul_core (ep.trans le),Scene.shift_core,mul_one,
  sub_add_cancel]
 exact m
lemma Sees.forward [Finite α] {z:Reel C Ω α}
   (hx:Sees R x h z.port w) (hz:z.Behind)
   (add: ∀ᶠ s in horizon, ∃d,(x s).c=(z.shot s).cfg+d):
   w.Forward:=by
 apply w.forward_of_sep
 intro F i j ne
 obtain ⟨f,t,n⟩:=hz ne
 let g:Bool→Cp v.1:=fun b=>if b then 1 else 0
 refine ⟨g∘f, ?_, ?_⟩
 · rintro U c ⟨u,un,uq⟩
   have dz:Far x h (f∘z.port) F U:=by
    apply far_ray (-F.H) ⟨-u,neg_pos.mpr un,fun q hq=>by
     rw [inner_neg_left,F.inner_H];exact neg_le_neg (uq q hq).le⟩
    intro e ep
    filter_upwards [add,t (h-e)] with s p t
    obtain ⟨d,r⟩:=p
    obtain ⟨b,le,m⟩:=t
    have l:e≤h-b:=by linarith
    refine ⟨h-b,l,?_⟩
    rw [Frame.site_neg_H,Scene.smul_core (ep.trans l),Scene.shift_core,
     show (h-b)*-1+h=b by ring,r]
    exact m.add
   exact norm_eq_zero.mp (hx.wall c dz g (by rintro (_|_)<;> simp [g]))
 · simp only [Function.comp_apply]
   revert n
   cases f i<;>cases f j<;> simp [g]
end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof
open Config Clock Filter
open scoped Topology NumberField
variable {S:Scene} {K:Type} [Field K] [NumberField K] {C:Costs S K}
variable {Ω Ω' α β:Type}
open Spectrum
variable {v:FinPlace K}
section
open MeasureTheory Momentum
open scoped Pointwise
lemma mass_moment_scale (F:Frame S) (U:Set F.M) {t:ℝ} (ht:0< t):
   t*F.mass (t•U)= F.mass U∧F.moment (t•U)= F.moment U:=by
 have e:MeasurableEmbedding (fun x:F.M=>t•x):=
   (Homeomorph.smulOfNeZero t ht.ne').measurableEmbedding
 have q:(fun x=>t•x) ⁻¹' (t•U)=U:=
   Set.preimage_image_eq U e.injective
 constructor
 · have m:=congrArg ENNReal.toReal (e.map_apply (Λ F.M) (t•U))
   rw [q,map_Λ _ ht,Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal ht.le] at m
   exact m
 · have m:=e.setIntegral_map (μ:=Λ F.M) (fun x=>x.fst) (t•U)
   rw [q,map_Λ _ ht,Measure.restrict_smul,integral_smul_measure,
    ENNReal.toReal_ofReal ht.le] at m
   change t*F.moment (t•U)= ∫x in U,t*x.fst ∂Λ F.M at m
   rw [integral_const_mul] at m
   exact mul_left_cancel₀ ht.ne' m
end
open scoped Pointwise
def Slack (l:WLabel S) (a b:ℝ):= ∀q∈l.U,0≤a+q.fst*b
def scanFee (l:WLabel S) (a b:ℝ):=l.F.mass l.U*a+l.F.moment l.U*b
lemma Slack.ready {p:Nat.Primes} {l:WLabel S} {j h d} {a b:ℝ}
  (s:Slack l a b) (r:l.Ready p j h d):l.Ready p j (h-a) (d-b):=by
 intro q hq
 refine le_trans (mul_le_mul_of_nonneg_left ?_ (Model.scale_pos p j).le) (r q hq)
 linarith [s q hq]
namespace Session
variable [Finite Ω] [Nonempty Ω] {x:Session S v Ω} {R:Spectrum.Arena C v.2}
variable {f:Ω→Ainf v.1} {l:WLabel S} {j:ℤ} {c h d:ℝ}
lemma Open.one_test (hx:x.Open c f) (r:l.Ready v.1 j h d)
   {a b:ℝ} (s:Slack l a b) (p:x.Has R c l (h-a) (d-b) f)
   {n:ℕ} (hn:n<l.k):
   (x.ask {l.test f j c h d n}).cost R≤x.cost R+scanFee l a b:=by
 let t:=l.test f j c h d n
 have ht:t.Held x.c:=hx.word _
 let z:=(v.1.val:ℝ)^j
 have hz:0<z:=Model.scale_pos _ _
 have fee:t.F.mass t.U*(z*a)+t.F.moment t.U*b= scanFee l a b:=by
   obtain ⟨m,w⟩:=mass_moment_scale l.F l.U hz
   unfold scanFee
   rw [←m, ←w, ←mul_assoc,mul_comm _ z]
   rfl
 rw [←fee]
 refine R.add_test hx.valid ht (z*a) b ?_ ?_
 · rintro _ ⟨q,hq,rfl⟩
   change 0≤z*a+b*(z*q.fst)
   linarith only [mul_nonneg hz.le (s q hq)]
 · have e:t.h-z*a=z*(h-a):=(mul_sub ..).symm
   rw [e]
   exact p j (s.ready r) n hn
def first (l:WLabel S) (f:Ω→Ainf v.1) (j:ℤ) (c h d:ℝ) (m:ℕ):
  Exams S v Ω:=
 WLabel.compile {l with k:=m} f j c h d
lemma Open.further (hx:x.Open c f) (r:l.Ready v.1 j h d)
  {a b:ℝ} (s:Slack l a b) (p:x.Has R c l (h-a) (d-b) f)
  {m n:ℕ} (hm:m≤n) (hn:n≤l.k):
  (x.ask (first l f j c h d n)).cost R≤
  (x.ask (first l f j c h d m)).cost R+((n-m:ℕ):ℝ)*scanFee l a b:=by
 induction n,hm using Nat.le_induction with
 | base=>simp
 | succ n le ih=>
  let u:=first l f j c h d n
  have e:first l f j c h d (n+1)=u+{l.test f j c h d n}:=by
    simp only [u,first,compile_eq,Multiset.range_succ,Multiset.map_add,Multiset.map_singleton,
     ←Multiset.singleton_add]
    exact add_comm ..
  have vld:(x.ask u).valid:=valid_ask hx.valid
    (WLabel.compile_held _ _ _ _ _ _ _ hx.held)
  have one:=(hx.sub (x.ask_sub _) vld).one_test r s
    (p.subsession hx (x.ask_sub _) vld) (show n<l.k from hn)
  rw [e,ask_add,Nat.succ_sub le,Nat.cast_succ,add_mul,one_mul, ←add_assoc]
  exact one.trans (add_le_add (ih (by omega)) le_rfl)
lemma Open.scan (hx:x.Open c f) (r:l.Ready v.1 j h d)
  {a b:ℝ} (s:Slack l a b) (p:x.Has R c l (h-a) (d-b) f):
  (x.ask (l.compile f j c h d)).cost R≤x.cost R+l.k*scanFee l a b:=by
 have t:=hx.further r s p (Nat.zero_le l.k) le_rfl
 rw [show first l f j c h d 0=0 by simp [first,compile_eq],
  ask_zero,Nat.sub_zero] at t
 exact t
lemma Open.partial_scan (hx:x.Open c f) (r:l.Ready v.1 j h d)
  {a b a' b' :ℝ} (s:Slack l a b) (p:x.Has R c l (h-a) (d-b) f)
  {m:ℕ} (hm:m≤l.k)
  (s' :Slack l a' b') (p' :x.Has R c {l with k:=m} (h-a') (d-b') f):
  (x.ask (l.compile f j c h d)).cost R≤
    x.cost R+m*scanFee l a' b'+((l.k-m:ℕ):ℝ)*scanFee l a b:=
 (hx.further r s p hm le_rfl).trans <| add_le_add
  (hx.scan (l:={l with k:=m}) r s' p') le_rfl
lemma Open.scan_free (hx:x.Open c f) (r:l.Ready v.1 j h d)
  (p:x.Has R c l h d f):
  (x.ask (l.compile f j c h d)).cost R≤x.cost R:=by
 simpa [scanFee] using hx.scan (R:=R) r (a:=0) (b:=0) (by simp [Slack]) (by simpa)
end Session
end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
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
variable [Laws P]
theorem H_determine (x:Desk P α) (X:α→A) {R:α→B} (gone:x.Vanish R)
  (recover: ∀a b,X a=X b→R a=R b→a=b):
  x.H X=x.e:=by
 have inj:Function.Injective (fun a=>(X a,R a)):=
  fun _ _ h=>recover _ _ (Prod.mk.inj h).1 (Prod.mk.inj h).2
 refine le_antisymm (x.H_le_e X) ?_
 rw [←x.H_inj inj]
 calc
  _≤x.H X+x.H R:=x.ctx.ent_pair_le X R
  _=_:=by rw [gone.H_zero,add_zero]
namespace Sealed
variable [IsGalois ℚ K] [Spectrum.WAPI] [Harvest P]
variable {ι:K →+* F} {b:Band} {m n:ℕ} {w v:ℝ}
private theorem move {k:ℕ} [NeZero k] [Fintype N] [Nonempty N]
   {x:Batch.On P K (N×Fin k)}
   (h:Sealed ι b m w x.batch) (big:4*HR.rad K≤exp w)
   (p:2≤n) (size:exp w/(n-1)+2*HR.rad K≤exp v):
   ∃y:Batch P K,Sealed ι b m v y∧y.excess b m≤x.batch.excess b m∧
     x.batch.e≤y.e+((Module.finrank ℚ K:ℕ):ℝ)*(log n+(w+1)/k):=by
 let f (i:N) a j:=x.signal a (i,j)
 let R a i:=Cashbox.roll n (f i a) k
 let Y a (ij:N×Fin k):=Cashbox.digit n (f ij.1 a) ij.2
 have width i a j:Encoder.Cube w (f i a j):=h.cubic _ _
 have tagged i:Mark ι b m x.desk (f i):=fun j=>h.marked (i,j)
 have mR:Mark ι b m x.desk R:=fun i=>Cashbox.tag_roll (tagged i) n k
 have cR:Cubic (w+k*log n) R:=fun a i=>Cashbox.last p (width i a)
 let r:=x.desk.reveal R
 have income:r.k.H Y=x.desk.e-x.desk.H R:=by
   rw [←r.kernel.e]
   apply H_determine _ _ r.kernel.vanish
   intro a b ab cd
   apply x.inj
   funext ⟨i,j⟩
   exact congrFun (Cashbox.decode (f:=f i a) (g:=f i b) (congrFun cd i)
     (fun l=>congrFun ab (i,l))) j
 have mY:Mark ι b m r.k Y:=fun ⟨i,j⟩=>
   Cashbox.tag_digit ((tagged i).holds r.holds)
     (r.kernel.vanish.comp (fun z=>z i)) j
 have cY:Cubic v Y:=fun _ _=>Cashbox.smaller p (width _ _) size _
 obtain ⟨y,yok,e,c⟩:=mY.image cY
 rw [income] at e
 refine ⟨y,yok,?_,?_⟩
 · apply le_of_mul_le_mul_left _ (lane_pos (N×Fin k))
   rw [lanes_excess,Batch.excess,mul_sub,mul_left_comm ((Fintype.card (N×Fin k):ℝ)) (_/_),e]
   nlinarith [mR.harvest r,r.kernel.ht',c]
 · apply le_of_mul_le_mul_left _ (lane_pos (N×Fin k))
   rw [lanes_e,mul_add,e,sub_add_eq_add_sub,le_sub_iff_add_le,add_le_add_iff_left,
     Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,mul_assoc,mul_left_comm (k:ℝ)]
   have hw:4*HR.rad K≤exp (w+k*log n):=by exact big.trans (exp_le_exp.mpr (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by exact_mod_cast (show 1≤n by omega))))))
   refine (cR.cap x.desk hw).trans (mul_le_mul_of_nonneg_left
     (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity))
   have hk:(0:ℝ)<k:=by exact_mod_cast NeZero.pos k
   have hu:=(div_le_one (exp_pos _)).mpr hw
   rw [mul_add,mul_div_cancel₀ _ hk.ne']
   linarith only [hu,rdLog_nonneg K]
omit [Laws P] [IsGalois ℚ K] [Spectrum.WAPI] [Harvest P] in
private theorem radix (big:4*HR.rad K≤exp v):
   ∃n:ℕ,2≤n∧exp w/(n-1)+2*HR.rad K≤exp v∧
    log n≤w-v+(4*HR.rad K/exp v+2*exp (v-w)):=by
 let t:=exp w/(exp v-2*HR.rad K)
 let n:= ⌈t⌉₊+1
 have s:0<exp v-2*HR.rad K:=by linarith [HR.rad_pos K]
 have tp:0<t:=div_pos (exp_pos w) s
 have lo:t≤n-1:=by simp only [n,Nat.cast_add,Nat.cast_one,add_sub_cancel_right];exact Nat.le_ceil _
 have hi:(n:ℝ)≤t+2:=by simp only [n,Nat.cast_add,Nat.cast_one];linarith [Nat.ceil_lt_add_one tp.le]
 have p:2≤n:=by
   have h:0<⌈t⌉₊:=Nat.ceil_pos.mpr tp
   unfold n;omega
 refine ⟨n,p,?_,?_⟩
 · rw [←le_sub_iff_add_le,div_le_iff₀ (tp.trans_le lo),mul_comm]
   exact (div_le_iff₀ s).mp lo
 have q:t/exp (w-v)≤1+4*HR.rad K/exp v:=by
   unfold t
   rw [exp_sub]
   field_simp
   nlinarith [HR.rad_pos K,mul_nonneg (HR.rad_pos K).le (sub_nonneg.mpr big)]
 have r:(n:ℝ)/exp (w-v)≤
    (1+4*HR.rad K/exp v)+2*exp (v-w):=by
   apply (div_le_div_of_nonneg_right hi (exp_pos _).le).trans
   rw [add_div]
   exact add_le_add q (by rw [show v-w= -(w-v) by ring,exp_neg,div_eq_mul_inv])
 have np:0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
 have h:=log_le_sub_one_of_pos (div_pos np (exp_pos (w-v)))
 rw [log_div np.ne' (exp_pos _).ne',log_exp] at h
 linarith
theorem descend {x:Batch P K} (h:Sealed ι b m w x)
  (le:v≤w) (big:4*HR.rad K≤exp v):
  ∃y:Batch P K,Sealed ι b m v y∧y.excess b m≤x.excess b m∧
   x.e≤y.e+((Module.finrank ℚ K:ℕ):ℝ)*(w-v+(4*HR.rad K/exp v+3*exp (v-w))):=by
 obtain ⟨n,p,size,cost⟩:=radix (w:=w) big
 obtain ⟨k,kbig⟩:=exists_nat_gt ((w+1)/exp (v-w))
 have wp:0<w:=lt_of_lt_of_le (exp_lt_exp.mp (by rw [exp_zero];linarith [HR.one_le_rad K]:exp 0<exp v)) le
 have kp:0<(k:ℝ):=(div_pos (by linarith) (exp_pos _)).trans kbig
 have:NeZero k:=⟨by exact_mod_cast kp.ne'⟩
 have copy:=x.copy_spread (Equiv.refl (x.I×Fin k))
 obtain ⟨y,yok,c,e⟩:=move (h.copy copy) (big.trans (exp_le_exp.mpr le)) p size
 refine ⟨y,yok,c.trans (copy_excess copy),?_⟩
 rw [←copy.e]
 apply e.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left _ (by positivity)))
 have l:(w+1)/k≤exp (v-w):=(div_le_iff₀ kp).mpr (by rw [mul_comm];exact ((div_lt_iff₀ (exp_pos _)).mp kbig).le)
 linarith only [cost,l]
end Sealed
end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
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
set_option synthInstance.maxSize 2048 in
omit [PlaceAPI] in
def clipBoot (j:(NSA.fixed ℤ)):(NSA.fixed ℤ):=
 if |phase 1 j| ≤1 then j else 0
set_option synthInstance.maxSize 2048 in
omit [PlaceAPI] in
lemma clipBoot_ok (j):(Grow (2) (phase 1 (clipBoot j)) (1)):=by
 rw [clipBoot]
 split
 · rename_i h
   exact Grow.of_abs_le (by rwa [abs_one])
 · rw [show phase 1 0=0 by unfold phase;simp]
   exact Grow.zero _
set_option synthInstance.maxSize 2048 in
def mastLamp (F:Cab z) (p:Param) (j:(NSA.fixed ℤ)):((z.main.X boot)).Flag:=
 F.rod boot j•F.lamp boot (std p)
set_option synthInstance.maxSize 2048 in
lemma legal_mastLamp (p:Param):Legal (F.mastLamp p):=by
 exact legal_fun fun I _ w=>((Flag.legal_smul.map (legal_auto (z.main.X boot) I)).app
  ((F.legal_rod.app (legal_all boot)).map w)).app
  (((F.legal_lamp.app (legal_all boot)).app (legal_all (std p))).plot)
set_option synthInstance.maxSize 2048 in
def meter (z:Archive) (p:Param) (j:(NSA.fixed ℤ)):=
 z.main.G.ofReal (rate z p)*
  z.main.G.res (phase 1 j)^2
set_option synthInstance.maxSize 2048 in
def incline (z:Archive):=
 z.main.G.ofReal (Real.sqrt (b z.rankR))
set_option synthInstance.maxSize 2048 in
omit [PlaceAPI] in
set_option maxHeartbeats 850000 in
lemma legal_meter_clip (z:Archive) (p:Param):
  Legal (fun j=>meter z p (clipBoot j)):=by
 have a:=z.main.G.legal_res_of_mod (f:=fun j=>phase 1 (clipBoot j))
  (legal_fun fun _ _ h=>railPhase71.map (railClip71.map h))
  (fun j=>B35.unif (clipBoot_ok j) _)
 exact legal_fun fun I _ h=>(Scale.legal_mul.map (legal_auto (z.main.G.ofReal (rate z p)) I)).app
  ((Scale.legal_pow 2).map (a.map h))
set_option synthInstance.maxSize 2048 in
def lowGrid (z:Archive):Quoin z.main.G couponCap:=
 (Quoin.nonempty (Q_pos _).le ((N36.mq (by decide:1500≤1000000)).mono (gS_G z))).some
set_option synthInstance.maxSize 2048 in
def topGrid (z:Archive):Quoin z.main.G testCap:=
 (Quoin.nonempty cash71.le (mod71.mono
  ((QS_strictMono.monotone (by decide:30000≤1000000)).trans (gS_G z)))).some
set_option synthInstance.maxSize 2048 in
def rentBoot (A:((z.main.X boot)).Flag):= -((z.torque.body boot 0)).dg A*((z.main.G.res boot.nu))⁻¹
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 850000 in
lemma legal_rentBoot:Legal (@rentBoot _ z):=by
 let a:=z.torque.body boot 0
 have d:=((Curve.Bundle.legal_dg.app (legal_all (z.main.X boot))).app a.legal_hot).app (legal_all a)
 exact legal_fun fun _ _ f=>(Scale.legal_mul.map (Scale.legal_neg.map
  ((d.map f).app (legal_all _).plot))).app (legal_all (z.main.G.res boot.nu)⁻¹).plot
set_option synthInstance.maxSize 2048 in
structure Ladder (F:Cab z) (p:Param) (ε:(NSA.fixed ℝ)):Prop where
 top (j:(NSA.fixed ℤ)): |phase 1 j| ≤1→
  ∀A:((z.main.X boot)).Flag,A.On (topGrid z).mesh→
   meter z p j≤rentBoot A+
    meter z p j*incline z*A.nd (F.mastLamp p j)+z.main.G.res ε^10
 low (j:(NSA.fixed ℤ)): |phase 1 j| ≤1→
  ∃A:((z.main.X boot)).Flag,A.On (lowGrid z).mesh∧
   rentBoot A≤ meter z p j+z.main.G.res ε^10∧
   A.nd (F.mastLamp p j)≤z.main.G.res ε^10
variable [SQ.Passage] [SQ.PassagePlus]
set_option synthInstance.maxSize 2048 in
lemma Lit.approx_top (r:F.Lit) (p:Param) (hp:p.θ=0) (j:(NSA.fixed ℤ))
  (h:(Grow (2) (phase 1 j) (1))) {A:((z.main.X boot)).Flag} (hw:A.box testCap):
  (AlmostLE (2) (meter z p j) (rentBoot A+meter z p j*incline z*A.nd (F.mastLamp p j))):=by
 rw [rentBoot,←div_eq_mul_inv]
 exact (r.boot_scalar p hp h).2 A hw
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 850000 in
lemma Lit.approx_low (r:F.Lit) (p:Param) (hp:p.θ=0) (j:(NSA.fixed ℤ))
  (h:(Grow (2) (phase 1 j) (1))) (δ:z.main.G.R) (pd:0< δ) (md:(Grow (2) (1) (δ))):
  ∃A:((z.main.X boot)).Flag,A.On (lowGrid z).mesh∧
   (AlmostLE (2) (rentBoot A) (meter z p j+ δ))∧(AlmostLE (2) (A.nd (F.mastLamp p j)) (δ)):=by
 let e:=sts (min δ 1)
 obtain ⟨s,pe⟩:=railMin71 pd md
 obtain ⟨Y,st,recov⟩:=(r.boot_scalar p hp h).1
 obtain ⟨B,hb,d,c⟩:=recov e pe
 change Capped (-((z.torque.body boot 0)).dg B/((z.main.G.res boot.nu))) _ at c
 rw [zero_add] at d
 have price:(AlmostLE (2) (rentBoot B) (meter z p j+ δ)):=by
  rw [rentBoot,←div_eq_mul_inv]
  change HasSt (meter z p j) Y at st
  unfold Capped at c
  exact AlmostLE.trans c (AlmostLE.trans (AlmostEq.le (AlmostEq.symm (st.add s)))
   (AlmostLE.of_le (add_le_add le_rfl (min_le_left ..))))
 have small:(AlmostLE (2) (B.nd (F.mastLamp p j)) (δ)):=by
  change Capped (B.nd (F.mastLamp p j)) e at d
  exact AlmostLE.trans d (AlmostLE.trans (AlmostEq.le (AlmostEq.symm s))
   (AlmostLE.of_le (min_le_left ..)))
 obtain ⟨A,g,n,k⟩:=(lowGrid z).snap ((z.torque.body boot 0)) hb
 have p0:0≤z.main.G.v⁻¹:=(inv_pos.mpr z.main.G.v_pos).le
 have w:=nudged_nd n p0 (B35.down z.main.G.mod_one p0
  (inv_le_one_of_one_le₀ (one_le_two.trans z.main.G.two_le)))
 have gt:⊥<z.main.G:=bot_le.trans_lt (gS_brisk.trans_le (brisk_G z))
 have e:=AlmostLE.trans (AlmostLE.of_le w) (railTiny71 gt)
 refine ⟨A,g,(AlmostLE.of_le (mul_le_mul_of_nonneg_right (neg_le_neg k)
  (inv_pos.mpr (CalSlot.boot' (z:=z)).denom.pos).le)).trans price,?_⟩
 exact (AlmostLE.of_le (A.nd_triangle B (F.mastLamp p j))).trans
  (by simpa only [zero_add] using AlmostLE.add e small)
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 650000 in
lemma Lit.ladder (r:F.Lit) (p:Param) (hp:p.θ=0):
  ∀ᶠ ε in Slow,Ladder F p ε:=by
 let y:(NSA.fixed ℤ)→z.main.G.R:=fun j=>meter z p (clipBoot j)
 have ly:Legal y:=legal_meter_clip z p
 have lamp:Legal (fun j=>F.mastLamp p (clipBoot j)):=
  legal_fun fun _ _ u=>(legal_mastLamp (F:=F) p).map (railClip71.map u)
 suffices ∀ᶠ ε in Slow,∀j:(NSA.fixed ℤ),|phase 1 j| ≤1→
  (∀A:((z.main.X boot)).Flag,A.On (topGrid z).mesh→
    meter z p j≤rentBoot A+
     meter z p j*incline z*A.nd (F.mastLamp p j)+z.main.G.res ε^10)∧
  (∃A:((z.main.X boot)).Flag,A.On (lowGrid z).mesh∧
    rentBoot A≤ meter z p j+z.main.G.res ε^10∧
    A.nd (F.mastLamp p j)≤z.main.G.res ε^10) from
  this.mono (fun _ h=>⟨fun j k=>(h j k).1,fun j k=>(h j k).2⟩)
 apply slowIntro
 intro f
 have cn (j):0≤y j*incline z:=by
  apply mul_nonneg
  · apply mul_nonneg _ (sq_nonneg _)
    rw [←cast_zero z.main.G]
    exact ((cast_lt ..).mpr (rate_pos ..)).le
  · rw [←cast_zero z.main.G]
    exact (cast_le ..).mpr (Real.sqrt_nonneg _)
 have np:0≤(z.main.G.res boot.nu)⁻¹:=(inv_pos.mpr (CalSlot.boot' (z:=z)).denom.pos).le
 have gt:⊥<z.main.G:=bot_le.trans_lt (gS_brisk.trans_le (brisk_G z))
 have lf:=legal_ieval_const f
 have lyf:Legal (fun i=>y (f i)):=legal_fun fun _ _ u=>ly.map (lf.map u)
 have ll:Legal (fun i=>F.mastLamp p (clipBoot (f i))):=
  legal_fun fun _ _ u=>lamp.map (lf.map u)
 have lc:Legal (fun i=>y (f i)*incline z):=
  legal_fun fun I _ u=>(Scale.legal_mul.map (lyf.map u)).app (legal_auto _ I)
 have h:=flat71 (V:=z.main.X boot) gt (topGrid z).mesh (lowGrid z).mesh
  (fun i=>y (f i)) (fun i=>y (f i)*incline z)
  (fun i=>F.mastLamp p (clipBoot (f i))) rentBoot lyf lc ll legal_rentBoot
  (fun h=>railRent71 (z.torque.body boot 0) _ np h)
  (fun i=>⟨cn _,railCoeff71 (clipBoot_ok (f i)) z.main.G (rate z p) (Real.sqrt (b z.rankR))⟩)
  (fun i A a=>r.approx_top p hp _ (clipBoot_ok (f i)) (a.elim
    (fun h=>(topGrid z).box h) (fun h=>((lowGrid z).box h).mono (half71.trans (half_le_self cash71.le)))))
  (fun i=>r.approx_low p hp _ (clipBoot_ok (f i)))
 filter_upwards [h] with ε t
 intro j a
 have e:=t j
 unfold y at e
 rw [clipBoot,if_pos a] at e
 exact e
end Cab
end OAI.NumberTheory.RankCircuits.Assembly
end
end
noncomputable section
section
namespace OAI.NumberTheory.RankCircuits.Assembly
open NSA Growth HX HX.Obj Square Igneous Freeze VF
variable [PlaceAPI] {z:Archive}
open Param ScaleSeq Filter
section
omit [PlaceAPI]
set_option synthInstance.maxSize 2048 in
abbrev yard:=QS 90000
set_option synthInstance.maxSize 2048 in
def Macro (ω:(NSA.fixed ℝ)) (s:Slot):=
 s.Good yard∧MF ω s∧(Much (2) (s.ell) (1))
variable {ω:(NSA.fixed ℝ)} {s:Slot} {n:(NSA.fixed ℕ)}
set_option synthInstance.maxSize 2048 in
theorem Macro.narrow (h:Macro ω s):LeanBand s:=by
 exact ⟨later71 h.1 (QS_strictMono.monotone (by decide:90000≤1000000)),h.2.2⟩
set_option synthInstance.maxSize 2048 in
private theorem Macro.weave (h:Macro ω s):
  ∃n:(NSA.fixed ℕ),Nonempty (HFin n)∧gS.Mod n∧ ∀i,Tack ω (s.sector (n:=n) i):=by
 obtain ⟨n,b,m,t⟩:=weave71 h.1 h.2.2 h.2.1.1 h.2.1.2
 exact ⟨n,b,m,fun i=>⟨s.sector_good h.narrow.1 m i,t i⟩⟩
set_option synthInstance.maxSize 2048 in
def aperture (s t:Slot):=hsqrt s.a/hsqrt t.a
variable {t:Slot}
set_option synthInstance.maxSize 2048 in
lemma aperture_bounds (h:t≤ s):
  0≤aperture s t∧aperture s t≤1∧1-aperture s t≤ s.ell:=by
 have e:=HB.subset.mp ((Slot.le_def ..).mp h).1
 have v:=ratio71 s
 have sq:aperture s t^2= s.a/t.a:=by
  unfold aperture
  rw [div_pow,(trop_hsqrt _).2,(trop_hsqrt _).2,max_eq_left s.a_pos.le,
   max_eq_left t.a_pos.le]
 have a:0≤aperture s t:=div_nonneg (trop_hsqrt _).1 (trop_hsqrt _).1
 have lo:s.a/s.b≤ s.a/t.a:=
  div_le_div_of_nonneg_left s.a_pos.le t.a_pos (t.lt.trans_le e.2).le
 have hi:s.a/t.a≤1:=(div_le_one t.a_pos).mpr e.1
 have u:aperture s t≤1:=by nlinarith only [a,sq,hi]
 exact ⟨a,u,by nlinarith only [a,u,v,sq,lo]⟩
set_option synthInstance.maxSize 2048 in
lemma aperture_tiny (h:t≤ s) (n:(Much (2) (s.ell) (1))):
  HasSt (aperture s t) 1:=by
 unfold HasSt;rw [EmbedStd.one]
 have a:=aperture_bounds h
 apply Grow.trans_much _ n
 apply Grow.of_abs_le
 rw [abs_of_nonpos (sub_nonpos.mpr a.2.1),neg_sub,abs_of_pos s.ell_pos]
 exact a.2.2
set_option synthInstance.maxSize 2048 in
lemma weak {G:Scale} {x y v:G.R} (e:(AlmostEq (v) (x) (y))):(AlmostEq (2) (x) (y)):=fun r=>e r.weaken
end
namespace Cab
variable {F:Cab z} {s t:Slot} {n:(NSA.fixed ℕ)}
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 550000 in
theorem PAS.through (r:F.PAS) (narrow:(Much (2) (s.ell) (1))) (e:t≤ s) (h:LeanBand t)
  (sh:Sheet z.rankR (F.sky t)) (p q:Param):
  HasSt ((F.move t (std p.θ*hsqrt s.a) (std p)).nd
   (F.move t (std q.θ*hsqrt s.a) (std q))) (ρ z.rankR p q):=by
 let atp (u:Param):=HParam.shear (std u) (std u.θ*aperture s t-std u.θ)
 have near (u):Near (atp u) u:=by
  have:=HParam.shear_near (near_std u)
   (((HasSt.of_std u.θ).mul (aperture_tiny e narrow)).sub (.of_std u.θ))
  simpa [Param.shear] using this
 have k (u):F.orbit t (atp u)= F.move t (std u.θ*hsqrt s.a) (std u):=by
  unfold atp
  rw [orbit_shear,←add_mul,
   show HParam.θ (std u)= std u.θ from Pin27.mapStd Param.θ _,
   sub_add_cancel,mul_assoc,aperture,div_mul_cancel₀ _ (by
    intro z
    have b:=(trop_hsqrt t.a).2
    rw [z,zero_pow (by decide:2≠0),max_eq_left t.a_pos.le] at b
    exact t.a_pos.ne' b.symm)]
 rw [←k,←k]
 exact r.near h sh (near p) (near q)
set_option synthInstance.maxSize 2048 in
theorem orbit_eq (F:Cab z) (s) (p:Param):
  F.orbit s (std p)= F.move s (std p.θ*hsqrt s.a) (std p):=by
 rw [orbit,show HParam.θ (std p)= std p.θ from Pin27.mapStd Param.θ _]
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 490000 in
theorem Lit.largeScale [SQ.Passage] [SQ.PassagePlus] (r:F.Lit):
  ∀ᶠ ω in Swell,∀s,Macro ω s→Sheet z.rankR (F.sky s):=by
 filter_upwards [r.tack] with ω sharp
 intro s h p q
 obtain ⟨n,ne,m,hj⟩:=h.weave
 have speed:=r.pas.short h.narrow
 have u:=speed.finite p q
 have v:=speed.nonneg p q
 unfold sky at u v ⊢
 rw [F.orbit_eq s p,F.orbit_eq s q] at u v ⊢
 refine cross71 (z:=z) (s:=s) (n:=n)
  (F.project_move (ns_std p) (std p.θ*hsqrt s.a))
  (F.project_move (ns_std q) (std q.θ*hsqrt s.a)) h.narrow.1 m (ρ_nonneg ..) u v ?_
 intro i
 exact r.pas.through (s:=s) (t:=s.sector i) h.2.2 (s.sector_le i)
  ⟨(hj i).1,small71 (hj i).2.2.1⟩ (sharp _ (hj i)) p q
end Cab
end OAI.NumberTheory.RankCircuits.Assembly
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof
open Config Clock Filter
open scoped Topology NumberField
variable {S:Scene} {K:Type} [Field K] [NumberField K] {C:Costs S K}
variable {Ω Ω' α β:Type}
open Spectrum
variable {v:FinPlace K}
variable [Finite Ω] [Nonempty Ω]
variable {x:Clock→Session S v Ω} {R:Spectrum.Arena C v.2}
variable {h:ℝ} {a:Ω→α} {w:World S v.1 α}
namespace Sees
lemma stable (hx:Sees R x h a w) {z:Word S (Cp v.1) α} {F:Frame S} {U g}
  (window:F.Window U) (cont:Continuous g)
  (m:Meets w.N z F U g) {ε:ℝ} (he:0< ε):
  ∀ᶠ s in horizon,Meets ((x s).signal R h a) z F U (fun r=>g r- ε):=by
 filter_upwards [hx.exposed,hx.lim.eventually (R.stable window cont m ε he)] with s o t
 exact t (o.realizable R)
variable {l:WLabel S} {f:α→Ainf v.1} {j:ℤ} {e d ε:ℝ}
lemma accepts (hx:Sees R x h a w) {n:ℕ} (m:l.Accepts w.N f j e d n) (he:0< ε):
  ∀ᶠ s in horizon,l.Accepts ((x s).signal R h a) f j (e-ε) d n:=by
 let z:=(v.1.val:ℝ)^j
 let t:=l.test f j 0 e d n
 have zm:Meets w.N t.word t.F t.U (fun r=>z*e+d*r):=m
 have hp:0<z*ε:=mul_pos (Model.scale_pos _ _) he
 filter_upwards [hx.stable t.window (by fun_prop) zm hp] with s g
 change Meets _ t.word t.F t.U (fun r=>z*(e-ε)+d*r)
 simpa only [mul_sub,sub_add_eq_add_sub] using g
section
variable [World.Rules S v.1]
lemma to_hit (hx:Sees R x h a w)
  (ev: ∀ᶠ s in horizon,(x s).Has R h l e d (f∘a)):
  w.Hit l e d f:=
 (pass_world w).mp (pass_lim hx.lim (ev.mono fun _ t=>Session.has_comp.mp t))
lemma exact (hx:Sees R x h a w)
  (ev: ∀ᶠ s in horizon,(x s).c.Holds (S.core d) (f∘a)):
  w.Hit l 0 (d-h) f:=by
 apply hx.to_hit
 filter_upwards [hx.exposed,ev] with s o t
 exact (o.comp f).has_exact ⟨o.valid,t⟩
lemma of_hit (hx:Sees R x h a w) (hit:w.Hit l e d f) (he:0< ε):
  ∀ᶠ s in horizon,(x s).Has R h l (e-ε) d (f∘a):=by
 obtain ⟨j,j₀,j₁⟩:=
  ((l.eventually_ready v.1 e d).and (l.eventually_ready v.1 (e-ε) d)).exists
 have ev: ∀ᶠ s in horizon, ∀n∈ Set.Iio l.k,
   l.Accepts ((x s).signal R h a) f j (e-ε) d n:=
  (eventually_all_finite (Set.finite_Iio _)).mpr
   (fun n hn=>hx.accepts ((pass_world w).mpr hit j j₀ n hn) he)
 filter_upwards [hx.exposed,ev] with s o t
 rw [(o.comp f).has_iff j₁]
 exact fun n hn=>(accepts_map ..).mp (t n hn)
end
variable {y:Clock→Session S v Ω}
def Spectator (x y:Clock→Session S v Ω):=
 ∀ᶠ s in horizon,(x s).Sub (y s)∧(y s).valid
lemma scan_le [World.Rules S v.1] (hx:Sees R x h a w) (hy:Spectator x y)
   (r:l.Ready v.1 j 0 d) {b c:ℝ} (sl:Slack l b c) {m:ℕ} (hm:m≤l.k)
   (low:w.Hit {l with k:=m} 0 d f)
   (full:w.Hit l (-b) (d-c) f)
   {z:ℝ} (lim:Tendsto (fun s=>
     ((y s).ask (l.compile (f∘a) j h 0 d)).cost R-(y s).cost R) horizon (𝓝 z)):
   z≤((l.k-m:ℕ):ℝ)*scanFee l b c:=by
 let fee (ε:ℝ):=
   m*scanFee l ε 0+((l.k-m:ℕ):ℝ)*scanFee l (b+ε) c
 have cont:Continuous fee:=by unfold fee scanFee;fun_prop
 suffices z≤ fee 0 by simpa [fee,scanFee] using this
 apply ge_of_tendsto (cont.continuousWithinAt (s:=Set.Ioi 0) (x:=0))
 filter_upwards [self_mem_nhdsWithin] with ε he
 change 0< ε at he
 apply le_of_tendsto lim
 filter_upwards [hy,hx.exposed,hx.of_hit low he,hx.of_hit full he] with s sy o vl vf
 unfold fee
 rw [sub_le_iff_le_add', ←add_assoc]
 refine ((o.comp f).sub sy.1 sy.2).partial_scan r ?_ ?_ hm ?_ ?_
 · intro q hq
   linarith only [sl q hq,he]
 · rw [show 0-(b+ε)= -b-ε by ring]
   exact vf.subsession (o.comp f) sy.1 sy.2
 · intro q hq
   simpa using he.le
 · rw [sub_zero]
   exact vl.subsession (o.comp f) sy.1 sy.2
lemma bit_le (hx:Sees R x h a w) (hy:Spectator x y)
   (F:Frame S) (hd:h≤d) (g:α→Bool)
   (bit: ∀b:Band,w.N ((Word.leaf (fun j=>if g j then 1 else 0)).cut F
     (F.slab b) (F.slab_cell b))≤Real.exp (-((d-h)*b.a)))
   {z:ℝ} (lim:Tendsto (fun s=>
     ((y s).put (send d (g∘a))).cost R-(y s).cost R) horizon (𝓝 z)):
   z≤0:=by
 rcases hd.eq_or_lt with rfl|lt
 · apply le_of_tendsto lim
   filter_upwards [hy,hx.exposed] with s sy o
   exact sub_nonpos.mpr (R.free sy.2 (((o.sub sy.1 sy.2).comp g).held)).le
 refine le_of_forall_gt_imp_ge_of_dense ?_
 intro ε he
 obtain ⟨bs,copy⟩:=R.copy_bit F (d-h) ε (by linarith) he
 let t (b:Band):Word S (Cp v.1) α:=
   (Word.leaf (fun j=>if g j then 1 else 0)).cut F (F.slab b) (F.slab_cell b)
 have ev: ∀ᶠ s in horizon, ∀b∈(↑bs:Set Band),
     (x s).signal R h a (t b)≤Real.exp (ε-(d-h)*b.a):=by
   refine (eventually_all_finite bs.finite_toSet).mpr fun b _=>
     (hx.atWord (t b)).eventually (ge_mem_nhds ((bit b).trans_lt ?_))
   exact Real.exp_lt_exp.mpr (by linarith)
 apply le_of_tendsto lim
 filter_upwards [hy,hx.exposed,ev] with s sy o r
 rw [sub_le_iff_le_add',show d=h+(d-h) by ring]
 refine copy sy.2 ((o.sub sy.1 sy.2).comp g).held ?_
 exact fun i hi=>(o.sub_signal R sy.1 sy.2 (t i)).trans (r i hi)
end Sees
end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof
open Config Clock Filter
open scoped Topology NumberField
variable {S:Scene} {K:Type} [Field K] [NumberField K] {C:Costs S K}
variable {Ω Ω' α β:Type}
open Spectrum
variable {v:FinPlace K}
abbrev Hot (S:Scene) (v:FinPlace K):=ports S (some v)
structure Translator (S:Scene) (v:FinPlace K) where
 c:ℝ
 dial:WLabel S→ℝ→ℤ
namespace Translator
variable (T U:Translator S v)
def wick (c:ℝ):Translator S v where
 c:=c
 dial l d:=(l.eventually_ready v.1 0 (d-c)).exists.choose
def fixed (c:ℝ) (j:ℤ):Translator S v:=⟨c,fun _ _=>j⟩
def scan (q:Query (Hot S v) Ω):Exams S v Ω:=
 WLabel.compile q.l q.f (T.dial q.l q.d) T.c 0 (q.d-T.c)
def translate:Tape (Hot S v) Ω →+Exams S v Ω where
 toFun w:=w.bind T.scan
 map_zero' :=by simp
 map_add' _ _:=by simp
def run (d:Config S K Ω) (w:Tape (Hot S v) Ω):Session S v Ω:=
 ⟨d,T.translate w⟩
def Ready (w:Tape (Hot S v) Ω):=
 ∀q∈w,WLabel.Ready v.1 q.l (T.dial q.l q.d) 0 (q.d-T.c)
variable {w u:Tape (Hot S v) Ω} {x:Config S K Ω}
section
omit [NumberField K]
lemma wick_ready (c) (w:Tape (Hot S v) Ω):(wick c).Ready w:=by
 intro q _
 exact (WLabel.eventually_ready v.1 q.l 0 (q.d-c)).exists.choose_spec
lemma fixed_ready (c) (w:Tape (Hot S v) Ω): ∀ᶠ j in atBot,(fixed c j).Ready w:=by
 classical
 have e: ∀ᶠ j in atBot, ∀q∈(↑w.toFinset:Set (Query (Hot S v) Ω)),WLabel.Ready v.1 q.l j 0 (q.d-c):=
  (eventually_all_finite w.toFinset.finite_toSet).mpr
   (fun _ _=>WLabel.eventually_ready ..)
 exact e.mono fun _ t q h=>t q (by simpa)
lemma single (q:Query (Hot S v) Ω):T.translate {q}=T.scan q:=
 Multiset.singleton_bind ..
lemma read (d) (l:WLabel S) (f:Ω→Ainf v.1):
  T.translate (Tape.read d l f)=l.compile f (T.dial l d) T.c 0 (d-T.c):=
 T.single ⟨d,l,f⟩
lemma pull (a:Ω'→Ω) (w:Tape (Hot S v) Ω):
  T.translate (Tape.pull a w)=(T.translate w).map (ATest.pull a):=by
 change (Multiset.map _ _).bind _=((Multiset.bind ..).map _)
 rw [Multiset.bind_map,Multiset.map_bind]
 apply congrArg (Multiset.bind w)
 funext q
 exact (WLabel.compile_pull (p:=v.1) q.l q.f (T.dial q.l q.d) T.c 0 (q.d-T.c) a).symm
lemma mem (t):t∈T.translate w↔ ∃q∈w,t∈T.scan q:=Multiset.mem_bind
lemma valid (h:Legit T.c x w):(T.run x w).valid:=by
 refine ⟨h.valid,?_⟩
 intro t ht
 obtain ⟨q,hq,i⟩:=(T.mem _).mp ht
 exact WLabel.compile_held _ _ _ _ _ _ _ (h.held q hq) t i
lemma exposed (h:Legit T.c x w) {q} (hq:q∈w):(T.run x w).Open T.c q.f:=
 ⟨T.valid h,h.held q hq⟩
lemma fixed_mix (c:ℝ) (j:ℤ) {t:ℝ} {r:Tape (Hot S v) Ω}
  (m:Tape.Mix t w u r):
  ATest.Mix t ((fixed c j).translate w) ((fixed c j).translate u)
   ((fixed c j).translate r):=by
 induction m with
 | refl=>exact .refl _
 | add _ _ i k=>
  rw [map_add,map_add,map_add]
  exact .add i k
 | read d e l f=>
  erw [read,read,read]
  have g:=WLabel.compile_mix l f j c t 0 0 (d-c) (e-c)
  rw [show (1-t)*0+t*0=0 by ring,
   show (1-t)*(d-c)+t*(e-c)=((1-t)*d+t*e)-c by ring] at g
  exact g
end
variable [Finite Ω] [Nonempty Ω] {R:Spectrum.Arena C v.2}
lemma free_tape {y:Session S v Ω} (r:T.Ready w)
  (h: ∀q∈w,y.Open T.c q.f∧y.Has R T.c q.l 0 (q.d-T.c) q.f):
  (y.ask (T.translate w)).cost R≤y.cost R:=by
 induction w using Multiset.induction_on generalizing y with
 | empty=>simp
 | @cons q w ih=>
  rw [←Multiset.singleton_add,map_add,single,Session.ask_add]
  have hq:q∈q::ₘ w:=by simp
  have sub:w⊆q::ₘ w:=fun _ i=>Multiset.mem_cons.mpr (Or.inr i)
  obtain ⟨o,p⟩:=h q hq
  have vy:=Session.valid_ask (us:=T.scan q) o.valid
   (WLabel.compile_held _ _ _ _ _ _ _ o.held)
  refine (ih (fun a i=>r a (sub i)) ?_).trans (o.scan_free (r q hq) p)
  intro a i
  obtain ⟨s,u⟩:=h a (sub i)
  exact ⟨s.sub (y.ask_sub _) vy,u.subsession s (y.ask_sub _) vy⟩
variable (R) [World.Rules S v.1]
lemma installed (r:T.Ready w) (h:Legit T.c x w) {q} (hq:q∈w):
  (T.run x w).Has R T.c q.l 0 (q.d-T.c) q.f:=
 (T.exposed h hq).installed (r q hq) (fun _ i=>(T.mem _).mpr ⟨q,hq,i⟩)
lemma cost_le (r:T.Ready w) (s:U.Ready w) (h:Legit T.c x w)
  (k:Legit U.c x w):
  (T.run x w).cost R≤(U.run x w).cost R:=by
 have sub:(T.run x w).Sub ((U.run x w).ask (T.translate w)):=
  ⟨⟨0,(add_zero x).symm⟩,U.translate w,add_comm ..⟩
 have vy:=Session.valid_ask (us:=T.translate w) (U.valid k) (T.valid h).held
 refine (sub.cost R (T.valid h) vy).trans (T.free_tape r ?_)
 intro q i
 have o:(U.run x w).Open T.c q.f:=⟨U.valid k,h.held q i⟩
 exact ⟨o,(U.installed R s k i).recenter (U.exposed k i) o⟩
lemma cost_eq (r:T.Ready w) (s:U.Ready w) (h:Legit T.c x w)
  (k:Legit U.c x w):
  R.cost x (T.translate w)=R.cost x (U.translate w):=
 le_antisymm (T.cost_le U R r s h k) (U.cost_le T R s r k h)
omit [World.Rules S v.1] in
lemma wick_add (c:ℝ) (x:Config S K Ω) (w:Tape (Hot S v) Ω) {d l f}
  (o:((wick c).run x w).Open c f)
  (p:((wick c).run x w).Has R c l 0 (d-c) f):
  R.cost x ((wick c).translate (w+Tape.read d l f))≤
  R.cost x ((wick c).translate w):=by
 rw [map_add,read]
 exact o.scan_free ((l.eventually_ready v.1 0 (d-c)).exists.choose_spec) p
end Translator
open Translator
variable [World.Rules S v.1]
def hotLab (R:Spectrum.Arena C v.2):Lab C (.fin v) (Hot S v) where
 cost h x w:=R.cost x ((wick h).translate w)
 base _ _ hx:=by rw [map_zero];exact R.base hx
 prod {α β} _ _ _ _ {h} _ _ hx _ _ hy:=by
  rw [Tape.prod,map_add,Translator.pull,Translator.pull]
  exact R.prod ((wick h).valid hx) ((wick h).valid hy)
 pull {α β} _ _ _ _ {h} _ _ hx e:=by
  rw [Translator.pull]
  exact R.pull ((wick h).valid hx) e
 mono {α} _ _ {h} _ _ _ _ hx hy:=by
  have g:Spectrum.Valid _ ((wick h).translate _):=(wick h).valid hy
  rw [map_add] at g ⊢
  exact R.mono ((wick h).valid hx) g
 free {α} _ _ {h} _ _ hx _ _ _ hp:=R.free ((wick h).valid hx) hp
 anchor hx hy:=cost_eq _ _ R (wick_ready _ _) (wick_ready _ _) hx hy
 convex {α} _ _ {h} _ _ _ {w u r} hx hy hz _ hs mix tm:=by
  obtain ⟨j,rx,ry,rz⟩:=((fixed_ready h w).and ((fixed_ready h u).and (fixed_ready h r))).exists
  rw [cost_eq _ _ R (wick_ready h w) rx hx hx,
   cost_eq _ _ R (wick_ready h u) ry hy hy,cost_eq _ _ R (wick_ready h r) rz hz hz]
  exact R.convex ((fixed h j).valid hx) ((fixed h j).valid hy) ((fixed h j).valid hz)
   hs mix (fixed_mix h j tm)
 exact {α} _ _ {h x w} hx {d l f} ha hd:=by
  have o:((wick h).run x w).Open h f:=⟨(wick h).valid hx,ha⟩
  exact wick_add R h x w o (o.has_exact ⟨o.valid,hd⟩)
 shallow {α} _ _ {h x w} hx {d e l f} hf le:=by
  have o:((wick h).run x w).Open h f:=(wick h).exposed hx hf
  exact wick_add R h x w o
   (((wick h).installed R (wick_ready h w) hx hf).shallow o (sub_le_sub_right le h))
 diff {α} _ _ {h x w} hx {d l f g} hf hg:=by
  have o:((wick h).run x w).Open h f:=(wick h).exposed hx hf
  have u:((wick h).run x w).Open h g:=(wick h).exposed hx hg
  exact wick_add R h x w ⟨o.valid,fun _ _ e=>congrArg₂ (·-·) (o.held e) (u.held e)⟩
   (((wick h).installed R (wick_ready h w) hx hf).diff
    ((wick h).installed R (wick_ready h w) hx hg) o u)
end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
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
namespace Wing
variable (t:Wing) (K:Type) [Field K] [NumberField K] (N:Type) [Fintype N]
def eu:=1/((Fintype.card N:ℝ)*((Module.finrank ℚ K:ℕ):ℝ)*t.L)
def hu:=t.a/((Fintype.card N:ℝ)*t.L)
def fuel (w:ℝ):=(w-rdLog K/2-t.m*t.b.ell/((Module.finrank ℚ K:ℕ):ℝ))/t.L
variable {K}
def e (x:Batch P K):=x.e/(((Module.finrank ℚ K:ℕ):ℝ)*t.L)
def h (x:Batch P K):=t.a*x.h/t.L
def cost (x:Batch P K):=t.h x-t.q*t.e x
def deficit (w:ℝ) (x:Batch P K):=t.fuel K w-t.e x
def pair (w:ℝ) (x:Batch P K):LP.Pair:=
 ⟨t.cost x,t.deficit w x⟩
abbrev Fly (ι:K →+* F):=Sealed (P:=P) ι t.high t.m
variable (P) in
def lot (ι:K →+* F) (w:ℝ):Set LP.Pair:=
 { r | ∃x:Batch P K,t.Fly ι w x∧t.pair w x=r }
theorem fuel_sub (v w:ℝ):
 t.fuel K v-t.fuel K w=(v-w)/t.L:=by unfold fuel;ring
theorem fuel_bounds (w:ℝ):
   w/t.L-rdLog K/2-1≤ t.fuel K w∧t.fuel K w≤w/t.L:=by
 have l:t.b.ell≤1:=ell_one _ t.ratio
 have e:t.fuel K w=w/t.L-rdLog K/2/t.L-(t.m*t.b.ell/((Module.finrank ℚ K:ℕ):ℝ))/t.L:=by
   unfold fuel;ring
 have hL:1≤(t.L:ℝ):=(mL t).1.trans (Lm t)
 have i:=div_le_self (div_nonneg (rdLog_nonneg K) (show (0:ℝ)≤2 by norm_num)) hL
 have j:t.m*t.b.ell/((Module.finrank ℚ K:ℕ):ℝ)/t.L≤1:=by
   rw [div_le_iff₀ (by linarith:0<(t.L:ℝ)),one_mul]
   exact (div_le_self (mul_nonneg (Nat.cast_nonneg _) t.b.ell_pos.le)
    (by exact_mod_cast (show 1≤Module.finrank ℚ K from Module.finrank_pos))).trans
    ((mul_le_of_le_one_right (Nat.cast_nonneg _) l).trans (Lm t))
 constructor
 · linarith only [i,j,e]
 · rw [e]
   have:=rdLog_nonneg K
   have:=t.b.ell_pos
   exact (sub_le_self _ (by positivity)).trans (sub_le_self _ (by positivity))
theorem fuel_upper (w:ℝ):
  t.fuel K w≤(w-rdLog K/2)/t.L:=
 div_le_div_of_nonneg_right (sub_le_self _ (div_nonneg (mul_nonneg (by positivity) t.b.ell_pos.le) (by positivity))) (by positivity)
private theorem Lpos:0<(t.L:ℝ):=
 zero_lt_one.trans_le ((mL t).1.trans (Lm t))
theorem fuel_gap (w:ℝ):
  (w-rdLog K/2)/t.L≤ t.fuel K w+t.b.ell:=by
 unfold fuel
 rw [sub_div (w-_)]
 have h:t.m*t.b.ell/((Module.finrank ℚ K:ℕ):ℝ)/t.L≤t.b.ell:=by
   rw [div_le_iff₀ (Lpos t)]
   exact (div_le_self (mul_nonneg (Nat.cast_nonneg _) t.b.ell_pos.le)
    (by exact_mod_cast (show 1≤Module.finrank ℚ K from Module.finrank_pos))).trans
    ((mul_le_mul_of_nonneg_right (Lm t) t.b.ell_pos.le).trans_eq (mul_comm ..))
 linarith only [h]
theorem cost_eq (x:Batch P K):
  t.cost x= t.a*x.excess t.high t.m/t.L:=by
 rw [cost,e,h,←t.payment,Batch.excess]
 ring
theorem copy {x y:Batch P K} (c:x.Copy y):
  t.e y= t.e x∧t.h y≤ t.h x∧t.cost y≤ t.cost x:=by
 have e:t.e y= t.e x:=by rw [Wing.e,Wing.e,c.e]
 have h:t.h y≤ t.h x:=by
  rw [Wing.h,Wing.h]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left c.h (span t).1.le) (by positivity)
 exact ⟨e,h,sub_le_sub h (by rw [e])⟩
theorem units:t.hu N/t.a= t.eu K N*((Module.finrank ℚ K:ℕ):ℝ):=by
 unfold eu hu
 have p:0< t.a:=(span t).1
 have d:0<((Module.finrank ℚ K:ℕ):ℝ):=deg_cast_pos K
 field_simp
variable [Nonempty N]
theorem per_lane:
 (t.eu K N*(Fintype.card N:ℝ)=1/(((Module.finrank ℚ K:ℕ):ℝ)*t.L))∧
 (t.hu N*(Fintype.card N:ℝ)= t.a/t.L):=by unfold eu hu;constructor<;> field_simp
theorem eu_pos:0< t.eu K N:=div_pos zero_lt_one (mul_pos (mul_pos (lane_pos N) (deg_cast_pos K)) (Lpos t))
theorem hu_pos:0< t.hu N:=div_pos (span t).1 (mul_pos (lane_pos N) (Lpos t))
variable {N}
theorem energy (x:Batch.On P K N):
  t.eu K N*x.desk.e= t.e x.batch:=by
 rw [←lanes_e,←mul_assoc,(t.per_lane N).1,e];ring
theorem height (x:Batch.On P K N):
  t.hu N*x.desk.ht= t.h x.batch:=by
 rw [←lanes_h,←mul_assoc,(t.per_lane (K:=K) N).2,h];ring
variable {t} {ι:K →+* F} {v w:ℝ}
theorem cash_out [Spectrum.WAPI] [IsGalois ℚ K]
   {x:Desk P α} {X:α→N→𝓞 K}
   (m:Mark ι t.high t.m x X) (c:Cubic w X) (r:Reveal x X)
   {ε:ℝ} (p:0< ε):
   ∃y:Batch P K,t.Fly ι w y∧t.e y= t.eu K N*x.H X∧
     t.h y≤ t.hu N*r.r+ ε:=by
 obtain ⟨y,h,e,c⟩:=m.batch c r (div_pos p (t.hu_pos N))
 refine ⟨y,h,?_,?_⟩
 · rw [Wing.e,←e,←mul_assoc,(t.per_lane N).1];ring
 · have b:=mul_le_mul_of_nonneg_left c (t.hu_pos N).le
   rw [←mul_assoc,(t.per_lane (K:=K) N).2,mul_add,mul_div_cancel₀ _ (t.hu_pos N).ne'] at b
   rwa [Wing.h,mul_div_right_comm]
variable [Laws P] [IsGalois ℚ K] [Harvest P] {x:Batch P K}
theorem Fly.nonneg (h:t.Fly ι w x):0≤ t.cost x:=by
 rw [cost_eq]
 exact div_nonneg (mul_nonneg (span t).1.le h.harvest) (by positivity)
theorem Fly.descend [Spectrum.WAPI] (h:t.Fly ι w x)
   (le:v≤w) (big:4*HR.rad K≤exp v):
   ∃y:Batch P K,t.Fly ι v y∧t.cost y≤ t.cost x∧
    t.deficit v y≤ t.deficit w x+(4*HR.rad K/exp v+3*exp (v-w))/t.L:=by
 obtain ⟨y,i,c,e⟩:=Sealed.descend h le big
 refine ⟨y,i,?_,?_⟩
 · rw [cost_eq,cost_eq]
   exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left c (span t).1.le) (Lpos t).le
 · generalize 4*HR.rad K/exp v+3*exp (v-w)=l at*
   have g:t.e x≤ t.e y+((w-v)+l)/t.L:=by
    have q:=div_le_div_of_nonneg_right e (show 0≤((Module.finrank ℚ K:ℕ):ℝ)*t.L by positivity)
    rw [add_div,mul_div_mul_left _ _ (deg_cast_pos K).ne'] at q
    exact q
   unfold deficit
   rw [add_div (w-v)] at g
   linarith only [g,t.fuel_sub (K:=K) w v]
end Wing
def Kite.region (t:Kite) (P:Setup F S) {K:Type} [Field K] [NumberField K]
  (ι:K →+* F):LP.Region:=
 fun u=>(t.wing u).lot P ι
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
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX Dense Obj Glaze NSA.Transfer NSA.Transfer.Prog NSA.Pin35
open NSA.ShelfModel hiding Letter
open scoped Classical
namespace Params
variable (z:Params)
def depth:Hy ℕ:=Lift.map (fun I:Type=>Nat.log 2 (Nat.card I)) z.coords
private abbrev deck59 (I:Type):=HX.Dense.Layout I (Nat.log 2 (Nat.card I))
private abbrev ctx59:=push Unit (fun _=>Type) (fixed Type) empty z.coords
def layouts:NSA.Obj:=readType _ (fun r=>deck59 r.2) z.ctx59
private theorem ly59 {j:Stage} {I:Sample→Type} (p:Rep j z.coords I):
  Rep j z.layouts (fun k=>deck59 (I k)):=
 rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty p)
instance:Nonempty z.layouts:=by
 obtain ⟨j,D,h⟩:=exists_rep_hy z.coords
 have n:Nonempty z.coords:=z.coords_nonempty
 have a:=(rep_finite h).mp (inferInstance:HFinite z.coords).out
 have b:=(tr_nonempty _ _ h).mp n
 refine (tr_nonempty _ _ (z.ly59 h)).mpr ?_
 filter_upwards [a,b] with i hi he
 exact Layout.exists_layout
def spot:z.layouts:=Classical.ofNonempty
def paddles:NSA.Obj:=ProdObj (HFin (z.depth+1)) (fixed (Bool×Bool×Bool))
private abbrev ctxL59:=push _ (fun r=>deck59 r.2) z.layouts z.ctx59 z.spot
private theorem take59:
  ∃j,∃D:Sample→Type,∃L:∀ i,deck59 (D i),Rep j z.coords D∧Rep j z.spot L:=by
 obtain ⟨j,D,h⟩:=exists_rep_hy z.coords
 obtain ⟨r,L,l⟩:=(z.ly59 h).exists_rep z.spot
 exact ⟨_,_,_,h.reidx r,l⟩
private theorem pair59 {j:Stage} {I:Sample→Type} {L:∀ i,deck59 (I i)}
  (p:Rep j z.coords I) (q:Rep j z.spot L):
  Models j z.ctxL59 (fun i=>⟨⟨(),I i⟩,L i⟩):=
 models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty p) q
def run (d:Hy ℕ) (A:Hy Letter):z.intGrid:=
 Prog.read _ (fun r=>Matrix r.1.1.1.2 r.1.1.1.2 ℤ)
  (fun r=>Layout.run r.1.1.2 r.1.2 r.2)
  (push _ (fun _=>Letter) (fixed Letter) (push _ (fun _=>ℕ) (fixed ℕ) z.ctxL59 d) A)
  z.intGrid (by
   obtain ⟨j,D,L,h,l⟩:=z.take59
   obtain ⟨r,x,p⟩:=(rep_std j ℕ).exists_rep d
   obtain ⟨s,y,q⟩:=(rep_std r.stage Letter).exists_rep A
   have f:=(h.reidx r).reidx s
   exact Prog.fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
    (models_push _ _ _ _ _ _ _ (z.pair59 f ((l.reidx r).reidx s)) (p.reidx s)) q) (rep_gridAt f))
private abbrev menu59 (I:Type):=Fin (Nat.log 2 (Nat.card I)+1)×Bool×Bool×Bool
private def play59 {I:Type} (l:deck59 I) (i:menu59 I):Matrix I I ℤ:=
 let m:=if i.1.val=Nat.log 2 (Nat.card I) then l.endMic i.2.1 else l.flipMic i.1.val i.2.1 i.2.2.1
 if i.2.2.2 then m.mat.transpose else m.mat
private theorem menuRep59 {j:Stage} {I:Sample→Type} (p:Rep j z.coords I):
  Rep j z.paddles (fun i=>menu59 (I i)):=
 rep_prod (rep_hfin (pa (Lift.rep_map (fun t:Type=>Nat.log 2 (Nat.card t)) p) (po _)))
  (rep_std _ (Bool×Bool×Bool))
def paddle (i:z.paddles):z.intGrid:=
 Prog.read _ (fun r=>Matrix r.1.1.2 r.1.1.2 ℤ) (fun r=>play59 r.1.2 r.2)
  (push _ (fun r=>menu59 r.1.2) z.paddles z.ctxL59 i) z.intGrid (by
   obtain ⟨j,D,L,h,l⟩:=z.take59
   obtain ⟨r,x,p⟩:=(z.menuRep59 h).exists_rep i
   exact Prog.fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (z.pair59 (h.reidx r) (l.reidx r)) p)
    (rep_gridAt (h.reidx r)))
lemma paddle_guard (i:z.paddles):z.Scoped 0 (z.gloss (z.paddle i)):=by
 obtain ⟨j,D,L,h,l⟩:=z.take59
 obtain ⟨r,x,p⟩:=(z.menuRep59 h).exists_rep i
 have d:=h.reidx r
 have m:Rep r.stage (z.paddle i) (fun t=>play59 (L (r t)) (x t)):=
   rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (z.pair59 d (l.reidx r)) p)
 have g:Rep r.stage (z.gloss (z.paddle i)) (fun t=>pushZ (play59 (L (r t)) (x t))):=
   rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty d) m)
 have a:Tr r.stage (z.Scoped 0 (z.gloss (z.paddle i)))
    (fun t=>Guard 0 (pushZ (play59 (L (r t)) (x t)))):=
   tr_readProp _ _ _ _ (models_push _ _ _ _ _ _ _
    (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty d) (rep_std r.stage (0:ℝ))) g)
 refine a.mpr ?_
 filter_upwards [(rep_finite d).mp (inferInstance:HFinite z.coords).out] with t e
 letI:=Fintype.ofFinite (D (r t))
 unfold play59
 dsimp only
 split
 · exact Mic.mat_guard' _
 · exact Mic.mat_guard _
instance:HFinite z.paddles:=by unfold paddles;infer_instance
lemma card_paddles:hcard z.paddles=(z.depth+1)*8:=by
 rw [paddles,hcard_prod,hcard_hFin]
 congr 1
 exact ((rep_hcard (rep_std .first (Bool×Bool×Bool))).eq_iff (rep_std .first (8:ℕ))).mpr
  (.of_forall fun _=>by simp [Nat.card_eq_fintype_card])
instance:SMul (fixed ℤ) z.intGrid:=⟨fun x M=>
 Prog.read _ (fun r=>Matrix r.1.1.2 r.1.1.2 ℤ) (fun r=>r.1.2•r.2)
  (push _ (fun r=>Matrix r.1.2 r.1.2 ℤ) z.intGrid
   (push _ (fun _=>ℤ) (fixed ℤ) z.ctx59 x) M) z.intGrid (by
    obtain ⟨j,I,h⟩:=exists_rep_hy z.coords
    obtain ⟨r,X,p⟩:=(rep_std j ℤ).exists_rep x
    obtain ⟨s,A,q⟩:=(rep_gridAt (α:=ℤ) (h.reidx r)).exists_rep M
    have d:=(h.reidx r).reidx s
    exact Prog.fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
     (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty d) (p.reidx s)) q) (rep_gridAt d))⟩
open scoped Matrix
def wing (s r:Bool):z.intGrid:=
 Prog.read _ (fun t=>Matrix t.1.2 t.1.2 ℤ)
  (fun t=>if r then (Layout.endMic t.2 s).matᵀ else (Layout.endMic t.2 s).mat) z.ctxL59 z.intGrid (by
   obtain ⟨j,D,L,h,l⟩:=z.take59
   exact Prog.fits _ _ _ _ _ _ (z.pair59 h l) (rep_gridAt h))
def finial (d:Hy ℕ) (s a r:Bool):z.intGrid:=
 Prog.read _ (fun t=>Matrix t.1.1.2 t.1.1.2 ℤ)
  (fun t=>if r then (Layout.flipMic t.1.2 t.2 s a).matᵀ else (Layout.flipMic t.1.2 t.2 s a).mat)
  (push _ (fun _=>ℕ) (fixed ℕ) z.ctxL59 d) z.intGrid (by
   obtain ⟨j,D,L,h,l⟩:=z.take59
   obtain ⟨r,x,p⟩:=(rep_std j ℕ).exists_rep d
   exact Prog.fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (z.pair59 (h.reidx r) (l.reidx r)) p) (rep_gridAt (h.reidx r)))
set_option maxHeartbeats 850000 in
lemma wing_eq (s r):∃ i,z.wing s r=z.paddle i:=by
 refine (ask (ad (ad start z.coords) z.spot) _).use ?_
 rintro ⟨⟨_,D⟩,L⟩
 exact ⟨(⟨_,Nat.lt_succ_self _⟩,s,false,r),by simp [play59]⟩
set_option maxHeartbeats 850000 in
lemma finial_eq {d:Hy ℕ} (hd:d<z.depth) (s a r):∃ i,z.finial d s a r=z.paddle i:=by
 revert hd
 refine (ask (ad (ad (ad start z.coords) z.spot) d) _).use ?_
 rintro ⟨⟨⟨_,D⟩,L⟩,d⟩ h
 have q:d<Nat.log 2 (Nat.card D):=h
 exact ⟨(⟨d,Nat.lt_succ_of_lt q⟩,s,a,r),by simp [play59,q.ne]⟩
private structure P59 (z:Params) (j:Stage) where
 D:Sample→Type
 L:∀ i,deck59 (D i)
 p:Rep j z.coords D
 q:Rep j z.spot L
 e:∀ i,Finite (D i)
private theorem get59:∃ j,Nonempty (P59 z j):=by
 obtain ⟨j,D,L,h,l⟩:=z.take59
 obtain ⟨r,_,a⟩:=reindex_of_eventually ((rep_finite h).mp (inferInstance:HFinite z.coords).out)
 exact ⟨_,⟨⟨_,_,h.reidx r,l.reidx r,a⟩⟩⟩
def flourish (M:z.intGrid) (s t:Bool):Hy Letter:=
 Prog.read _ (fun _=>Letter) (fun r=>letI:=@Fintype.ofFinite _ r.2;Layout.spanLetter r.1.1.2 r.1.2 s t)
  (assumeProof _ (fun r=>Finite r.1.1.2) _
   (push _ (fun r=>Matrix r.1.2 r.1.2 ℤ) z.intGrid z.ctxL59 M) (inferInstance:HFinite z.coords).out)
  (fixed Letter) (by
   obtain ⟨j,⟨p⟩⟩:=z.get59
   obtain ⟨r,A,x⟩:=(rep_gridAt (α:=ℤ) p.p).exists_rep M
   exact Prog.fits _ _ _ _ _ _ (models_assumeProof _ _ _ _ _ _ (by exact fun i=>p.e (r i))
    (models_push _ _ _ _ _ _ _ (z.pair59 (p.p.reidx r) (p.q.reidx r)) x)) (rep_std _ Letter))
set_option maxHeartbeats 1000000 in
lemma run_add (d A B):z.run d (A+B)=z.run d A+z.run d B:=by
 refine (ask (ad (ad (ad (ad (ad start z.coords) z.spot) d) A) B) _).use ?_
 rintro ⟨⟨⟨⟨⟨_,D⟩,L⟩,d⟩,A⟩,B⟩
 exact Layout.run_add L d A B
set_option maxHeartbeats 1000000 in
lemma run_scale (d x A):z.run d (scaleLetter x A)=x•z.run d A:=by
 refine (ask (ad (ad (ad (ad (ad start z.coords) z.spot) d) x) A) _).use ?_
 rintro ⟨⟨⟨⟨⟨_,D⟩,L⟩,d⟩,x⟩,A⟩
 exact Layout.run_smul L d x A
set_option maxHeartbeats 1000000 in
lemma run_zero (A):∃ x:Hy ℤ,z.run 0 A=x•z.wing false false:=by
 refine (ask (ad (ad (ad start z.coords) z.spot) A) _).use ?_
 rintro ⟨⟨⟨_,D⟩,L⟩,A⟩
 exact ⟨_,Layout.run_zero L A⟩
section
variable {z} {j:Stage} (p:P59 z j)
private def P59.pull (r:Reidx j):P59 z r.stage:=
 ⟨_,_,p.p.reidx r,p.q.reidx r,fun i=>p.e (r i)⟩
private abbrev P59.M (i:Sample):=Matrix (p.D i) (p.D i) ℤ
private lemma P59.grid:Rep j z.intGrid p.M:=rep_gridAt p.p
private lemma P59.dep:Rep j z.depth (fun i=>Nat.log 2 (Nat.card (p.D i))):=
 Lift.rep_map (fun D:Type=>Nat.log 2 (Nat.card D)) p.p
private lemma P59.zr:Rep j (0:z.intGrid) (fun i=>(0:p.M i)):=
 rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty p.p)
private lemma P59.ones:Rep j (1:z.intGrid) (fun i=>(1:p.M i)):=
 rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty p.p)
variable {A B:z.intGrid} {X Y:∀ i,p.M i} {d:Hy ℕ} {m:Sample→ℕ}
private lemma P59.add (x:Rep j A X) (y:Rep j B Y):Rep j (A+B) (fun i=>X i+Y i):=
 rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
  (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty p.p) x) y)
private lemma P59.mul (x:Rep j A X) (y:Rep j B Y):
  Rep j (A*B) (fun i=>letI:=@Fintype.ofFinite _ (p.e i);X i*Y i):=
 rep_read _ _ _ _ _ _ _ (models_assumeProof _ _ _ _ _ _ (by exact p.e) (models_push _ _ _ _ _ _ _
  (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty p.p) x) y))
private lemma P59.sm {a:Hy ℤ} {b:Sample→ℤ} (l:Rep j a b) (x:Rep j A X):
  Rep j (a•A) (fun i=>b i•X i):=
 rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
  (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty p.p) l) x)
private lemma P59.run {a:Hy Letter} {b:Sample→Letter} (l:Rep j d m) (x:Rep j a b):
  Rep j (z.run d a) (fun i=>(p.L i).run (m i) (b i)):=
 rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
  (models_push _ _ _ _ _ _ _ (z.pair59 p.p p.q) l) x)
private lemma P59.wing (s r:Bool):Rep j (z.wing s r)
  (fun i=>if r then ((p.L i).endMic s).matᵀ else ((p.L i).endMic s).mat):=
 rep_read _ _ _ _ _ _ _ (z.pair59 p.p p.q)
private lemma P59.finial (l:Rep j d m) (s a r:Bool):Rep j (z.finial d s a r)
  (fun i=>if r then ((p.L i).flipMic (m i) s a).matᵀ else ((p.L i).flipMic (m i) s a).mat):=
 rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (z.pair59 p.p p.q) l)
private lemma P59.flourish (x:Rep j A X) (s t:Bool):
  Rep j (z.flourish A s t) (fun i=>letI:=@Fintype.ofFinite _ (p.e i);(p.L i).spanLetter (X i) s t):=
 rep_read _ _ _ _ _ _ _ (models_assumeProof _ _ _ _ _ _ (by exact p.e) (models_push _ _ _ _ _ _ _ (z.pair59 p.p p.q) x))
end
set_option maxHeartbeats 1200000 in
lemma flourish_span (M):
  let f:=fun s t=>z.wing s false*z.run z.depth (z.flourish M s t)*z.wing t true
  (f false false+f false true)+(f true false+f true true)=M:=by
 obtain ⟨j,⟨p⟩⟩:=z.get59
 obtain ⟨r,X,x⟩:=p.grid.exists_rep M
 let q:=p.pull r
 have h (s t:Bool):=q.mul (q.mul (q.wing s false)
  (q.run q.dep (q.flourish (A:=M) (X:=X) x s t))) (q.wing t true)
 refine ((q.add (q.add (h false false) (h false true)) (q.add (h true false) (h true true))).eq_iff x).mpr ?_
 filter_upwards with i
 letI:=@Fintype.ofFinite _ (q.e i)
 exact Layout.span (q.L i) (X i)
set_option maxHeartbeats 1500000 in
lemma recovery {d} (hd:d<z.depth) (a b A):
   let f:=fun s t=>z.finial d s a false*z.run d (hbit A s t)*z.finial d t b true
   (f false false+f false true)+(f true false+f true true)=
    if a=b then z.run (d+1) A else 0:=by
 obtain ⟨j,⟨p⟩⟩:=z.get59
 obtain ⟨r,m,l⟩:=(rep_std j ℕ).exists_rep d
 obtain ⟨u,V,x⟩:=(rep_std r.stage Letter).exists_rep A
 let q:=(p.pull r).pull u
 have md:=l.reidx u
 have lt:=(plt md q.dep).mp hd
 have h (s t:Bool):=q.mul (q.mul (q.finial md s a false)
   (q.run md (a:=hbit A s t) (Lift.rep_map (fun v=>HX.Dense.bit v s t) x))) (q.finial md t b true)
 have e:=q.add (q.add (h false false) (h false true)) (q.add (h true false) (h true true))
 dsimp only
 split_ifs with E
 · refine (e.eq_iff (q.run (pa md (po _)) x)).mpr ?_
   filter_upwards [lt] with i hi
   letI:=@Fintype.ofFinite _ (q.e i)
   exact (Layout.recovery (q.L i) hi a b (V i)).trans (if_pos E)
 · refine (e.eq_iff q.zr).mpr ?_
   filter_upwards [lt] with i hi
   letI:=@Fintype.ofFinite _ (q.e i)
   exact (Layout.recovery (q.L i) hi a b (V i)).trans (if_neg E)
end Params
end OAI.NumberTheory.RankCircuits.Square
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
variable {j b:Stage} {p:Prop} {G:Type u} {A:G→Type v} {I:Obj.{v}} {e:Prog.Env G}
variable {s:Sample→G} {y: ∀i,A (s i)} {x:I} {f: ∀t,A t}
private abbrev ze:=Prog.empty
private abbrev zu (F:G→Type v) {J:Obj.{v}}:=Prog.push G F J
end
open OAI.NumberTheory.RankCircuits.NSA.Transfer
-- The public declarations are imported from B051.
noncomputable section
namespace OAI.NumberTheory.EllipticRank.FQ
open Gems OAI.NumberTheory.RankCircuits NSA HX Growth
private abbrev gridAt (z:Frame):=Inv.Palette.g (Frame.toPalette z)
namespace Input
variable (z:Input) {a b:z.Reg}
set_option synthInstance.maxSize 2048 in
private theorem oreCarrier67 (a:z.Reg):z.Ore a=
 (Prog.readType _ (fun q=>Gems.Bundle (Inv.Palette.C (Frame.toPalette q.1.2)) q.2) (zu (fun q=>Shape (gridAt q.2)) (zu (fun q=>Frame) ze z.2) a.1))
 :=rfl
set_option synthInstance.maxSize 2048 in
private theorem fineProduct67 {x:z.Ore a} {y:z.Ore b}
  (hx:z.Fine x) (hy:z.Fine y):
  z.G.Mod (show fixed ℝ from z.countOre (z.prodOre x y)):=
 z.fine_prodOre hx hy
example (x:z.Ore a):fixed ℝ:=z.normOre x
example (x:z.Ore a):fixed ℝ:=z.feeOre x
example (x:z.Ore a) (f:z.Map a b):Oracle.Read:=z.feeMap x f
end Input
end OAI.NumberTheory.EllipticRank.FQ
end
end
