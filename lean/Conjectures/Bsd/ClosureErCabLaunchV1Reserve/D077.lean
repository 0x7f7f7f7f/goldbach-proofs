import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D076
section
-- SPDX-License-Identifier:Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.SQ.Setup
open NSA HX Growth Square HX.Obj Square.Aperture Square.Curve
open scoped Square.CastFees HX.Sizes
variable {z:Station}{k:Setup z}
open Prism Eng Filter
variable [Soundness][Tight]
set_option maxHeartbeats 850000 in
theorem Flash.perform {I:Type} [Fintype I]
  {m:Scale}{p:HPrime}{ε ξ η lam:(fixed Real)}
  {Q:Board z (I× Bool)}{y:∀ s,(z.X s).Flag}{L:Q.Flags}
  {X Y:k.space.Flag}
  (a:k.Flash m p ε ξ η Q y L) (center:k.Backdrop m Y y)
  (lit:k.LitFrom m ε lam X Y):
  ∀ᶠ b in Swell,Q.Ideal ε (fun i=>y (Q.s i)) L∧
    Q.Echo k m ε lam b (4*η) X Y (fun i=>y (Q.s i)) L:=by
 obtain ⟨_,_,_,ep,et,em,_,xt,_⟩:=a.photo
 have mh:⊥ < m:=by
  apply lt_of_not_ge
  intro u
  have h:=em.mono u
  rw [Scale.Mod,Scale.v_bot] at h
  apply et
  have d:=Grow.mul h (Grow.refl (g:=2) ε)
  rwa [inv_mul_cancel₀ ep.ne',one_mul] at d
 have hit:∀ᶠ q in Swell,∀ i,
    Illuminated p m (side Q y L (i,true)) (side Q y L (i,false))
      q ε ξ η (ε/q):=eventually_all.mpr fun i=>
  (a.demo i).swell ep et em
 obtain ⟨q,showing,qp,qi,qm⟩:=(hit.and (swell_pos.and (swell_inf.and
  (swell_lt m mh)))).exists
 filter_upwards [swell_pos,swell_inf,swell_tiny (K36.inv qi),swell_tiny et,swell_tiny xt]
  with b bp bi bq be bx
 have slow {x:Hy ℝ} (r:Much b x 1):Much 2 (b*x) 1:=fun h=>r
  (Grow.trans (Grow.weaken h) (by simpa only [one_mul] using Grow.mul (K36.same b) (Grow.refl x)))
 have tiny {x y t:Hy ℝ} (p:0<x) (r:Much 2 t 1) (e:x*t=y):Much 2 y x:=by
  rw [←e]
  intro h
  apply r
  simpa only [inv_mul_cancel₀ p.ne',inv_mul_cancel_left₀ p.ne'] using Grow.mul (Grow.refl x⁻¹) h
 have r:Much b 1 q:=fun h=>bq (by simpa only [one_mul,mul_inv_cancel₀ qp.ne'] using Grow.mul h (Grow.refl q⁻¹))
 have l:Grow q b 1:=(K36.rise bp.le (K36.cap (K36.same b) r qp).le).trans (K36.same q)
 have u:=div_pos ep bp
 have qm':m.Mod q:=B35.down (B35.selfMod _) qp.le (K36.cap (K36.same q) qm (zero_lt_two.trans_le m.two_le)).le
 let f:Scene k:=
  ⟨m,p,ε,ξ,ε/q,q,η,ε/b,a.range,a.photo,⟨div_pos ep qp,
    tiny u (slow bq) (by rw [← mul_assoc,div_mul_cancel₀ _ bp.ne',div_eq_mul_inv]),
    by rw [inv_div,div_eq_mul_inv];exact qm'.mul em⟩,
    ⟨u,tiny ep (K36.inv bi) (div_eq_mul_inv ..).symm,
    tiny u (slow bx) (by rw [← mul_assoc,div_mul_cancel₀ _ bp.ne'])⟩,a.blur,
    ⟨qp,by simpa only [div_mul_cancel₀ _ bp.ne',mul_one] using Grow.mul (Grow.refl (ε/b)) l⟩⟩
 have h:f.Stage Q y L Y:=⟨a,center,showing⟩
 exact ⟨h.ideal,h.echo lit (b:=b) rfl (slow be)⟩
theorem resonance:Resonance where
 echo a center lit:=by
  have hit:=a.perform center lit
  exact ⟨hit.exists.choose_spec.1,hit.mono fun _ i=>i.2⟩
end OAI.NumberTheory.RankCircuits.SQ.Setup
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open EC Crystal.Deck Harp Square
variable {E:Env}{z:Archive}
open NSA.Pin21 hiding ad ask im
open NSA.Pin25
open scoped Classical
set_option maxHeartbeats 525000 in
def thread (c:(fixed Nat)) (y:Strings E):PadLine E:=by
 refine (im (ad (ad (crE E) y) c) _).pick ?_
 rintro ⟨⟨⟨_,u⟩,y⟩,c⟩
 exact Keys.thread u y c
set_option maxHeartbeats 525000 in
theorem mark_pad (c) (y:Strings E):
  mark c y=padWave (thread c y):=by
 exact (ask (ad (ad (crE E) y) c) _).use fun _=>rfl
def ribbon (ρ:Row) (Γ:Gamma E) (c:(fixed Nat)) (y:Strings E):Line E:=
 icomp (thread c y) (padNotes ρ Γ)
theorem Displays.ribbon {ρ:Row}{A:Dial E}{Γ:Gamma E}
  (h:Displays A ρ Γ) (c y):
  play (ribbon ρ Γ c y)=A.mat (mark c y):=by
 rw [mark_pad];exact (h _).symm
variable (a:Duet) (Γ:Gamma E) (c:(fixed Nat)) (y:Strings E) (σ:(field E).Gal)
private theorem duo95:Val crR Duet (fun t=>StdDuet t.2):=(im crR Duet).val
private theorem gam95 (E:Env):Val crR (Gamma E) (fun t=>Dot E→t.2.Cols):=(im crR (Gamma E)).val
private abbrev loom95:=ad (ad (crJ E) a ⟨_,prev duo95⟩) Γ ⟨_,prev (prev (gam95 E))⟩
private abbrev moor95:=ad (ad (loom95 a Γ) y) σ
set_option maxHeartbeats 525000 in
def mooring:HPerm (Actor E):=by
 refine (im (moor95 a Γ y σ) _).pick ?_
 rintro ⟨⟨⟨⟨⟨⟨_,r⟩,u⟩,a⟩,Γ⟩,y⟩,σ⟩
 exact (Loom.reel (u:=u) a Γ).place y σ
set_option maxHeartbeats 525000 in
def dock:ActorMat E:=by
 refine (im (ad (moor95 a Γ y σ) c) _).pick ?_
 rintro ⟨⟨⟨⟨⟨⟨⟨_,r⟩,u⟩,a⟩,Γ⟩,y⟩,σ⟩,c⟩
 letI:=Fintype.ofFinite (r.Actor u)
 exact (Loom.reel (u:=u) a Γ).insertion y c σ
private theorem dock_std {r:Rack}{u:Job E} [Fintype (r.Actor u)]
  (a:StdDuet r) (Γ:Dot E→ r.Cols) (y c σ):
  (Loom.reel (u:=u) a Γ).insertion y c σ=
  Keys.pm _ ((Loom.reel a Γ).place y σ)*
   Rack.play (Keys.thread u y c∘ Loom.readout (a.slot 0) Γ):=by
 rw [Keys.Reel.insertion_eq,Loom.play_horizontal]
set_option maxHeartbeats 525000 in
theorem dock_eq:
  dock a Γ c y σ=
  (field E).pm (mooring a Γ y σ)*play (ribbon (duetRow a 0) Γ c y):=by
 simp only [duetRow,if_true]
 refine (ask (ad (moor95 a Γ y σ) c) _).use ?_
 rintro ⟨⟨⟨⟨⟨⟨⟨_,r⟩,u⟩,a⟩,Γ⟩,y⟩,σ⟩,c⟩
 exact @dock_std _ _ _ (Fintype.ofFinite _) ..
set_option maxHeartbeats 525000 in
def swivel:Tone E:=by
 refine (im (ad (crE E) σ) _).pick ?_
 rintro ⟨⟨_,u⟩,σ⟩
 exact u.strain σ
set_option maxHeartbeats 525000 in
def drift:PadLine E:=by
 refine (im (ad (ad (crE E) y) σ) _).pick ?_
 rintro ⟨⟨⟨_,u⟩,y⟩,σ⟩
 exact fun p=>Keys.threadTone u p (Keys.adjust u y σ⁻¹)
def spoolWord:PadLine E:=
 drift y σ*thread c y
set_option maxHeartbeats 525000 in
private def drum95:HPerm (Actor E):=by
 refine (im (moor95 a Γ y σ) _).pick ?_
 rintro ⟨⟨⟨⟨⟨⟨_,r⟩,u⟩,a⟩,Γ⟩,y⟩,σ⟩
 exact (Loom.reel (u:=u) a Γ).hor (Keys.adjust u y σ⁻¹)
set_option maxHeartbeats 525000 in
private theorem moorEq95:mooring a Γ y σ=spiral a (Crystal.Deck.plain (swivel σ))*drum95 a Γ y σ:=by
 exact (ask (moor95 a Γ y σ) _).use fun _=>rfl
set_option maxHeartbeats 525000 in
private theorem drumEq95:
  (field E).pm (drum95 a Γ y σ)=
   play (icomp (drift y σ) (padNotes (duetRow a 0) Γ)):=by
 simp only [duetRow,if_true]
 refine (ask (moor95 a Γ y σ) _).use ?_
 rintro ⟨⟨⟨⟨⟨⟨_,r⟩,u⟩,a⟩,Γ⟩,y⟩,σ⟩
 letI:=Fintype.ofFinite (r.Actor u)
 exact (Keys.Reel.hor_wave _ _).symm.trans (Loom.play_horizontal ..).symm
set_option maxHeartbeats 525000 in
theorem mooring_split:
  (field E).pm (mooring a Γ y σ)=
   (field E).pm (spiral a (Crystal.Deck.plain (swivel σ)))*
   play (icomp (drift y σ) (padNotes (duetRow a 0) Γ)):=by
 rw [moorEq95,NF.pm_mul,drumEq95]
set_option maxHeartbeats 525000 in
theorem sky_assoc {k:NF}{I:Obj.{0}} [i:HFinite I] (A B C:k.mat I I):
  A*B*C=A*(B*C):=by
 refine (ask ((ask (ad (ad (ad (ad (ad sx k) I) A) B) C) (IsHFinite I)).keep i.out) _).use ?_
 rintro ⟨⟨⟨⟨⟨⟨_,k⟩,I⟩,A⟩,B⟩,C⟩,i⟩
 letI:Finite I:=i
 classical
 letI:=Fintype.ofFinite I
 exact Matrix.mul_assoc A B C
theorem dock_split:
  dock a Γ c y σ=
   (field E).pm (spiral a (Crystal.Deck.plain (swivel σ)))*
   play (icomp (spoolWord c y σ) (padNotes (duetRow a 0) Γ)):=by
 rw [dock_eq,mooring_split,sky_assoc,← play_mul]
 congr 2
 apply arr_ext
 intro x
 rw [icomp_apply,spoolWord,NF.row_mul,NF.row_mul,icomp_apply,ribbon,icomp_apply]
theorem dock_same {a b} (h:duetRow a 0=duetRow b 0):
  dock a Γ c y σ=dock b Γ c y σ:=by
 rw [dock_split,dock_split,h]
 unfold spiral
 rw [spin_plain_eq _ _ _ h]
end OAI.NumberTheory.RankCircuits.Igneous.Freeze
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NSA.Pin21
open NumberField WPrism
section
variable {k₀:StationField} {p:Nat.Primes} {n:ℕ} {b:ℝ}
namespace Atlas
variable (A:Atlas k₀ p n b)
variable {A} {I:Type}
def pointLe (c:A.Chip) (X Y:A.Land I):=X c≤ Y c
variable (c:A.Chip)
lemma inf_apply (X Y:A.Land I):
 landInf X Y c= X c⊓ Y c:=rfl
lemma sup_apply (X Y:A.Land I):
 landSup X Y c= X c⊔ Y c:=rfl
lemma send_apply (r:A.Rod I I) (X):
 Rod.send r X c= (X c).map (show (I→ c.P.F)→ₗ[c.P.T] (I→ c.P.F) from r c):=rfl
lemma pull_apply (r:A.Rod I I) (X):
 Rod.pull r X c= (X c).comap (show (I→ c.P.F)→ₗ[c.P.T] (I→ c.P.F) from r c):=rfl
lemma wind_apply (a:A.Wind):
 a.pen (I:=I) c= (a c:c.P.F)• (LinearMap.id:(I→ c.P.F)→ₗ[c.P.T] (I→ c.P.F)):=rfl
lemma mul_apply (a b:A.Wind):
 Wind.mul a b c= a c* b c:=rfl
lemma inv_apply (a:A.Wind):
 Wind.inv a c= (a c)⁻¹:=rfl
end Atlas
end
namespace Params
variable [PrismAPI] (z:Params) {p:HPrime}
set_option maxHeartbeats 1000000 in
private abbrev cp98 (z:Params) (p:HPrime):=
 extend (extend (extend (extend (extend start z.k constV) p constV) z.n constV) z.bar constV)
  z.maps (a:=fun t=>∀ p:Nat.Primes,Atlas t.1.1.1.2 p t.1.2 t.2)
  ⟨fun g=>NSA.Transfer.Prog.rep_readType _ _ _ _ (NSA.Transfer.Prog.models_push _ _ _ _ _ _ _
    (NSA.Transfer.Prog.models_push _ _ _ _ _ _ _
    (NSA.Transfer.Prog.models_push _ _ _ _ _ _ _ NSA.Transfer.Prog.models_empty g.1.1.1.2) g.1.2) g.2)⟩
private abbrev lp98 (z:Params) (p:HPrime):=extend (cp98 z p) z.L constV
variable {z} {K L M N:z.soil p}
open Transfer Transfer.Prog ShelfModel
section
universe u98 v98
variable {j:Stage} {G:Type u98} {A:G→Type v98} {I:NSA.Obj.{v98}} {e:Prog.Env G}
 {s:Sample→G} {y:∀i,A (s i)} {x:I} {f:∀t,A t}
private abbrev p98:=@models_push j G A I e x s y
private abbrev r98 {h:Prog.Fits G A f e I}:=@rep_read j G A f e I h s
private abbrev t98:=@rep_readType j G A e s
private abbrev w98 {P:G→Prop}:=@tr_readProp j G P e s
end
private abbrev kl98 (K L:z.soil p):=
 extend (extend (lp98 z p) K (a:=fun d=>(d.1.2 d.1.1.1.1.2).Land d.2)
  ⟨fun g=>t98 ((lp98 z p).sound g)⟩) L
  (a:=fun d=>(d.1.1.2 d.1.1.1.1.1.2).Land d.1.2)
  ⟨fun g=>t98 ((lp98 z p).sound g.1)⟩
private abbrev ckl98 (c:z.Cell p) (K L:z.soil p):=
 extend (extend (extend (lp98 z p) c (a:=fun d=>(d.1.2 d.1.1.1.1.2).Chip)
  ⟨fun g=>t98 ((cp98 z p).sound g.1)⟩) K
  (a:=fun d=>(d.1.1.2 d.1.1.1.1.1.2).Land d.1.2) ⟨fun g=>t98 ((lp98 z p).sound g.1)⟩) L
  (a:=fun d=>(d.1.1.1.2 d.1.1.1.1.1.1.2).Land d.1.1.2)
  ⟨fun g=>t98 ((lp98 z p).sound g.1.1)⟩
def pointLe (c:z.Cell p) (K L:z.soil p):=
 pred (ckl98 c K L) (fun q=>Atlas.pointLe q.1.1.2 q.1.2 q.2)
lemma pointwise:K≤ L↔ ∀ c,Params.pointLe c K L:=by
 obtain ⟨j,W,g⟩:=(kl98 K L).ok
 have m:=(lp98 z p).sound g.1.1
 have h:Rep j (z.chip p) _:=t98 ((cp98 z p).sound g.1.1.1)
 have a:Tr j (K≤ L) _:=w98 ((kl98 K L).sound g)
 refine Iff.trans a (tr_all _ _ (fun c=>pointLe c K L)
  (fun i c=>Atlas.pointLe c (W i).1.2 (W i).2) h ?_).symm
 exact fun c r _ x=>w98 (p98 (p98 (p98 (m.reidx r) x) (g.1.2.reidx r)) (g.2.reidx r))
set_option maxHeartbeats 535000 in
lemma point_mem (c:z.Cell p):Params.pointLe c K L↔ ∀ x:z.yarn c,Params.Land.Holds K x→Params.Land.Holds L x:=by
 obtain ⟨j,W,g⟩:=(ckl98 c K L).ok
 have m:=(lp98 z p).sound g.1.1.1
 have b:=g.1.1.2
 have h:Rep j (z.vec c z.L) _:=t98 (p98 (p98 ((cp98 z p).sound g.1.1.1.1) b) g.1.1.1.2)
 have a:Tr j (pointLe c K L) _:=w98 ((ckl98 c K L).sound g)
 refine Iff.trans a (tr_all _ _ (fun x=>Params.Land.Holds K x→Params.Land.Holds L x)
  (fun i x=>Atlas.landHas (W i).1.2 x→Atlas.landHas (W i).2 x) h ?_).symm
 intro k r y w
 have e:=(p98 (I:=z.chip p) (A:=fun d=>(d.1.2 d.1.1.1.1.2).Chip) m b).reidx r
 have A:Tr _ (Params.Land.Holds K k) _:=w98 (p98 (p98 e (g.1.2.reidx r)) w)
 have B:Tr _ (Params.Land.Holds L k) _:=w98 (p98 (p98 e (g.2.reidx r)) w)
 exact tr_arrow _ _ _ _ A B
variable (z)
lemma crates_formula (j:(fixed Nat)):
  (z.crates j:z.soil p)= (Params.Wind.blow (z.ballast j) z.earth)⊔ (Params.Wind.blow (z.stroke 8) z.earth):=by
 obtain ⟨k,W,g⟩:=(extend (lp98 z p) j constV).ok
 have m:=(cp98 z p).sound g.1.1
 have v:=(lp98 z p).sound g.1
 have l:=g.1.2
 have h:Rep k (z.crates (p:=p) (I:=z.L) j) _:=r98 (p98 (p98 m g.2) l)
 have b:Rep k (z.ballast (p:=p) j) _:=r98 (p98 m (Lift.rep_map (fun x:ℕ=>(x:ℤ)) g.2))
 have t:Rep k (z.rhythm (p:=p) 8) _:=r98 (p98 m (rep_std _ (8:ℕ)))
 have a:Rep k (z.stroke (p:=p) 8) _:=r98 (p98 m t)
 have y:Rep k (z.earth (p:=p) (I:=z.L)) _:=r98 v
 have d:Rep k (Params.Wind.blow (z.ballast (p:=p) j) z.earth) _:=
   r98 (p98 (p98 (p98 v l) (r98 (p98 v b))) y)
 have e:Rep k (Params.Wind.blow (z.stroke (p:=p) 8) z.earth) _:=
   r98 (p98 (p98 (p98 v l) (r98 (p98 v a))) y)
 refine (h.eq_iff (r98 (p98 (p98 v d) e))).mpr (Filter.Eventually.of_forall fun i=>?_)
 funext c
 simp only [Atlas.sup_apply,Atlas.send_apply,Atlas.wind_apply,Atlas.earth,Atlas.crates,Atlas.ballast,
    Atlas.gust,lanes_sup,lanes_shift,zpow_natCast]
 rfl
lemma sea_formula:
  (z.sea:z.soil p)=
   (Params.Wind.blow (z.ballast (z.countMaster p)) z.earth)⊔ (Params.Wind.blow (z.stroke 8) z.earth):=by
 rw [← z.crates_master,z.crates_formula]
end Params
end OAI.NumberTheory.RankCircuits.Square
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NSA.Pin21
open NumberField WPrism
section
variable {k₀:StationField} {p:Nat.Primes} {n:ℕ} {b:ℝ}
namespace Atlas
variable (A:Atlas k₀ p n b)
set_option synthInstance.maxSize 2048 in
structure LensMatch (_:Atlas k₀ p n b) (s t:Stamp) (k:ℕ):Prop where
 small:s.b≤ b
 tall:t.b≤ b
 pos:0< k
 pair:t.toBand= s.toBand.scale (rho p k)
namespace LensMatch
variable {A} {s t:Stamp} {k:ℕ} (h:A.LensMatch s t k)
include h
lemma lit (c:A.Chip):c.Lit s↔ c.Lit t:=by
 rw [Chip.Lit,Chip.Lit,h.pair,Mesh.active_scale]
variable {c:A.Chip}
set_option synthInstance.maxSize 2048 in
lemma step (l:c.Lit t):
  (c.room t).j.val= (c.room s).j.val+ k:=by
 apply (Chip.at_slot l h.tall).unique _ (Chip.slim ..)
 rw [h.pair,Mesh.at_scale]
 exact Chip.at_slot ((h.lit _).mpr l) h.small
lemma lt (l:c.Lit t):(c.room s).j< (c.room t).j:=by
 change (c.room s).j.val< (c.room t).j.val
 rw [h.step l]
 have:=h.pos;omega
lemma on (l:c.Lit t):
  (c.room s).j< (c.room t).j∧
  (c.room s).m= s.m n∧ (c.room t).m= t.m n:=
 ⟨h.lt l,Chip.room_on ((h.lit _).mpr l),Chip.room_on l⟩
lemma off (l: ¬ c.Lit t):
  (c.room s).m= 0∧ (c.room t).m= 0:=
 ⟨Chip.room_off ((h.lit _).not.mpr l),Chip.room_off l⟩
end LensMatch
variable {A}
open Chip in
set_option synthInstance.maxSize 2048 in
lemma Chip.same {c:A.Chip} {s w:Stamp} (l:c.Lit s)
  (e:w.toBand= s.toBand):
  (c.room w).j= (c.room s).j∧ (c.room w).m= w.m n:=by
 refine ⟨?_,room_on (by rw [Lit,e];exact l)⟩
 simp [room,index,e]
end Atlas
end
namespace Params
variable [PrismAPI] (z:Params) {p:HPrime}
open ShelfModel Transfer Transfer.Prog
private abbrev lc98 (z:Params) (p:HPrime) (s t:Slot) (k:fixed ℕ):=
 extend (extend (extend (cp98 z p) s constV) t constV) k constV
def LensMatch (s t:Slot) (p:HPrime) (k:(fixed Nat)):=
 pred (lc98 z p s t k) (fun q=>(q.1.1.1.2 q.1.1.1.1.1.1.2).LensMatch q.1.1.2 q.1.2 q.2)
variable {z} {s t:Slot} {k:(fixed Nat)}
set_option synthInstance.maxSize 2048 in
lemma Pairing.fit (h:z.Pairing s t p k):z.LensMatch s t p k:=by
 have r:=K36.cap (K36.same _) z.gaps_slotCap.2.2 (zero_lt_one.trans z.gaps_floorWide.1)
 have u:=K36.cap (K36.same _) z.gaps_floorWide.2.2 z.d.v_pos
 have v:=K36.cap (K36.same _) z.gaps_d.2 z.gaps.2.2.1
 have w:=(r.trans (u.trans v)).le
 have i:=h.low.1.trans w;have j:=h.high.1.trans w
 have l:=h.pos;have a:=h.left;have b:=h.right
 obtain ⟨J,W,g⟩:=(lc98 z p s t k).ok
 have L:Tr J (z.LensMatch s t p k) _:=w98 ((lc98 z p s t k).sound g)
 have d:=g.1.1.1
 have m:=Lift.rep_map Stamp.toBand g.1.1.2
 have n:=Lift.rep_map Stamp.toBand g.1.2
 have c:=Lift.rep_map Band.b m
 have f:=Lift.rep_map Band.b n
 have y:=Lift.rep_map₂ (fun x:ℝ=>fun i:ℕ=>x^i)
   (Lift.rep_map (fun i:ℕ=>(i:ℝ)) (Lift.rep_map (fun q:Nat.Primes=>q.val) d.1.1.1.2)) g.2
 have p₀:=(rep_truth (Lift.rep_map₂ (fun x y:ℝ=>x≤ y) c d.1.2)).mp i
 have p₁:=(rep_truth (Lift.rep_map₂ (fun x y:ℝ=>x≤ y) f d.1.2)).mp j
 have p₂:=(rep_truth (Lift.rep_map₂ (fun x y:ℕ=>x<y) (rep_std J (0:ℕ)) g.2)).mp l
 have p₃:=((Lift.rep_map Band.a n).eq_iff
   (Lift.rep_map₂ (fun x y:ℝ=>x*y) y (Lift.rep_map Band.a m))).mp a
 have p₄:=(f.eq_iff (Lift.rep_map₂ (fun x y:ℝ=>x*y) y c)).mp b
 refine L.mpr ((p₀.and (p₁.and (p₂.and (p₃.and p₄)))).mono fun i e=>?_)
 refine ⟨e.1,e.2.1,e.2.2.1,Band.ext ?_ ?_⟩
 · rw [Band.a_scale _ (rho_pos ..),rho,zpow_natCast]
   exact e.2.2.2.1
 · rw [Band.b_scale _ (rho_pos ..),rho,zpow_natCast]
   exact e.2.2.2.2
set_option synthInstance.maxSize 2048 in
lemma LensMatch.lit (h:z.LensMatch s t p k) (c:z.Cell p):
  c.Lit s↔ c.Lit t:=by
 obtain ⟨J,W,g⟩:=(lc98 z p s t k).ok
 have L:Tr J (z.LensMatch s t p k) _:=w98 ((lc98 z p s t k).sound g)
 have m:=(cp98 z p).sound g.1.1.1
 have a:Rep J (z.chip p) _:=t98 m
 obtain ⟨r,C,y⟩:=a.exists_rep c
 have n:=p98 (I:=z.chip p) (A:=fun d=>(d.2 d.1.1.1.2).Chip) (m.reidx r) y
 have b:Tr _ (c.Lit s) _:=w98 (p98 n (g.1.1.2.reidx r))
 have d:Tr _ (c.Lit t) _:=w98 (p98 n (g.1.2.reidx r))
 have re {q:Sample→ Prop} (v:Filter.Eventually q (NSA.base J)):
    Filter.Eventually (fun i=>q (r i)) (NSA.base r.stage):=
   (Filter.eventually_congr (r.eqv.mono fun _ h=>iff_of_eq (congrArg q h))).mpr v
 exact (tr_iff _ _ _ _ b d).mpr ((re (L.mp h)).mono fun i e=>e.lit (C i))
end Params
end OAI.NumberTheory.RankCircuits.Square
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
namespace Atlas
variable {k:StationField} {p:Nat.Primes} {n:ℕ} {b:ℝ}
private lemma cross98 (A:Atlas k p n b) (I:Type) (j r s:ℕ):
  let E:=A.earth I
  let B:=(A.ballast j).pen.send E
  let R:=(A.gust fun c=>r*c.beat).pen (I:=I)
  landInf (landSup B ((A.gust fun c=>(r+s)*c.beat).pen.send E)) (R.send E)=
   R.send (landSup B ((A.gust fun c=>s*c.beat).pen.send E)):=by
 dsimp only
 funext c
 simp only [inf_apply,sup_apply,send_apply,wind_apply,earth,ballast,gust,lanes_sup,lanes_inf,
   lanes_shift,zpow_natCast,add_mul]
 exact congrArg (lanes _) (c.P.crate_cross j (r*c.beat) (s*c.beat))
end Atlas
namespace Params
variable [PrismAPI] (z:Params) {p:HPrime}
def wall (j r:(fixed Nat)):z.soil p:=
 (Params.Wind.blow (z.ballast j) z.earth)⊔ (Params.Wind.blow (z.stroke r) z.earth)
lemma wall_8 (j):z.wall j 8= z.crates (p:=p) j:=
 (z.crates_formula j).symm
lemma wall_sea:z.wall (p:=p) (z.countMaster p) 8= z.sea:=by
 rw [wall_8,crates_master]
set_option synthInstance.maxSize 2048 in
lemma wall_anti {i j r s} (l:i≤ j) (u:r≤ s):
  z.wall (p:=p) j s≤ z.wall i r:=
 sup_le_sup (z.ballast_anti ((hnatCast_le (α:=ℤ)).mpr l) _) (z.stroke_anti u _)
lemma sea_wall {j r} (l:j≤ z.countMaster p) (u:r≤ 8):
  z.sea≤ z.wall (p:=p) j r:=by
 rw [← z.wall_sea];exact z.wall_anti l u
lemma wall_earth (j r):z.wall (p:=p) j r≤ z.earth:=
 sup_le (z.ballast_le_nat ..) (z.gust_le ..)
open NSA.Pin21 Transfer Transfer.Prog ShelfModel in
set_option maxHeartbeats 610000 in
set_option synthInstance.maxSize 2048 in
lemma wall_cross (j r s):
  z.wall j (r+s)⊓ ((Params.Wind.blow (z.stroke r) z.earth))=
   (Params.Wind.blow (z.stroke r) (z.wall (p:=p) j s)):=by
 obtain ⟨k,W,g⟩:=(extend (extend (extend (lp98 z p) j constV) r constV) s constV).ok
 have m:=(cp98 z p).sound g.1.1.1.1
 have v:=(lp98 z p).sound g.1.1.1
 have l:=g.1.1.1.2
 have y:Rep k (z.earth (p:=p) (I:=z.L)) _:=r98 v
 have b:Rep k (z.ballast (p:=p) j) _:=r98 (p98 m (Lift.rep_map (fun x:ℕ=>(x:ℤ)) g.1.1.2))
 have B:Rep k (Wind.blow (z.ballast (p:=p) j) z.earth) _:=r98 (p98 (p98 (p98 v l) (r98 (p98 v b))) y)
 have d:Rep k (z.rhythm (p:=p) r) _:=r98 (p98 m g.1.2)
 have f:Rep k (z.rhythm (p:=p) s) _:=r98 (p98 m g.2)
 have a:Rep k (z.rhythm (p:=p) (r+s)) _:=r98 (p98 m (Lift.rep_map₂ (fun i j:ℕ=>i+j) g.1.2 g.2))
 have R:Rep k (z.stroke (p:=p) r) _:=r98 (p98 m d)
 have S:Rep k (z.stroke (p:=p) s) _:=r98 (p98 m f)
 have D:Rep k (z.stroke (p:=p) (r+s)) _:=r98 (p98 m a)
 have G:Rep k (Wind.blow (z.stroke (p:=p) r) z.earth) _:=r98 (p98 (p98 (p98 v l) (r98 (p98 v R))) y)
 have U:Rep k (Wind.blow (z.stroke (p:=p) s) z.earth) _:=r98 (p98 (p98 (p98 v l) (r98 (p98 v S))) y)
 have V:Rep k (Wind.blow (z.stroke (p:=p) (r+s)) z.earth) _:=r98 (p98 (p98 (p98 v l) (r98 (p98 v D))) y)
 have H:Rep k (z.wall (p:=p) j s) _:=r98 (p98 (p98 v B) U)
 have J:Rep k (z.wall (p:=p) j (r+s)) _:=r98 (p98 (p98 v B) V)
 have A:Rep k (z.wall j (r+s)⊓ Wind.blow (z.stroke (p:=p) r) z.earth) _:=r98 (p98 (p98 v J) G)
 have F:Rep k (Wind.blow (z.stroke r) (z.wall (p:=p) j s)) _:=r98 (p98 (p98 (p98 v l) (r98 (p98 v R))) H)
 exact (A.eq_iff F).mpr (Filter.Eventually.of_forall
  fun i=>Atlas.cross98 ((W i).1.1.1.1.2 (W i).1.1.1.1.1.1.1.2) (W i).1.1.1.2
   (W i).1.1.2 (W i).1.2 (W i).2)
lemma wall_2 (j):
  z.wall j 8⊔ ((Params.Wind.blow (z.stroke 2) z.earth))= z.wall (p:=p) j 2:=by
 rw [wall,sup_assoc,sup_of_le_right (z.stroke_anti (by norm_num) _)];rfl
set_option synthInstance.maxSize 2048 in
lemma wall_6 (j):
  z.wall j 8⊔ ((Params.Wind.blow (z.stroke 4) (z.wall j 2)))= z.wall (p:=p) j 6:=by
 rw [wall,wall,Wind.sup,← Wind.mul _ (z.stroke 2),← z.stroke_add,
  ← sup_assoc,sup_of_le_left ((z.gust_le ..).trans le_sup_left),
  sup_assoc,sup_of_le_right (z.stroke_anti (by norm_num) _)]
 norm_num;rfl
def raise (K:z.soil p):z.soil p:=z.sea⊔ ((Params.Wind.blow (z.stroke 2) K))
lemma raise_mono:Monotone (z.raise (p:=p)):=
 fun _ _ l=> sup_le_sup le_rfl ((z.stroke 2).mono l)
lemma raise_earth:z.raise (p:=p) z.earth= z.wall (z.countMaster p) 2:=by
 rw [raise,← z.wall_sea,z.wall_2]
set_option synthInstance.maxSize 2048 in
lemma cross_6 {j} (l:j≤ z.countMaster p):
  z.wall j 6⊓ z.raise z.earth= z.raise (p:=p) (z.wall j 4):=by
 rw [raise,inf_comm,sup_inf_assoc_of_le _ (z.sea_wall l (by norm_num)),inf_comm,
  show (6:(fixed Nat))= 2+4 by norm_num,z.wall_cross]
 rfl
end Params
end OAI.NumberTheory.RankCircuits.Square
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NSA.Pin21
open NumberField WPrism
open Flow HX DeskTheory
section
variable {k₀:StationField} {p:Nat.Primes} {n:ℕ} {b:ℝ}
namespace Atlas
variable (A:Atlas k₀ p n b)
def jib (q:Nat.Primes) (e:ℤ):A.Wind:=fun c=> c.P.mast q e
variable {I:Type} [Fintype I]
def nib (M:Matrix I I k₀.K):A.Rod I I:=
 fun c=> penNib (c.P.float M)
lemma nib_le (M:Matrix I I k₀.K) (h:Integral M) (c:A.Chip) (X:c.P.Lattice):
  lanes I X≤ (lanes I X).comap (show (I→ c.P.F)→ₗ[c.P.T] (I→ c.P.F) from A.nib M c):=by
 refine (penNib_le ..).mpr (fun i j=> ?_)
 change (WPrism.scale (c.P.κ (M i j)) X)≤ X
 have v: ∃ x:𝓞 k₀.K,(x:k₀.K)= M i j:=⟨⟨_,h i j⟩,rfl⟩
 obtain ⟨x,e⟩:=v;rw [← e,c.P.κ_of];exact scale_ι _ _
end Atlas
end
namespace Params
open NSA.Pin21
variable [PrismAPI] (z:Params) {p:HPrime}
open Transfer Transfer.Prog ShelfModel
private abbrev cj98 (p q:HPrime) (e:fixed ℤ):=extend (extend (cp98 z p) q constV) e constV
def jib (q:HPrime) (e:fixed ℤ):z.Wind p:=
 (Image.mk (C:=z.cj98 p q e) (I:=z.winds p) (fun t=>(t.1.1.2 t.1.1.1.1.1.2).Wind)
  ⟨fun g=>t98 ((cp98 z p).sound g.1.1)⟩).pick (fun t=>(t.1.1.2 t.1.1.1.1.1.2).jib t.1.2 t.2)
private abbrev cm98 (p:HPrime) (M:z.mat):=extend (lp98 z p) M
 (a:=fun e=>Matrix e.2 e.2 e.1.1.1.1.1.2.K) ⟨fun g=>NF.rep_mat g.1.1.1.1.1.2 g.2 g.2⟩
private abbrev nc98 (p:HPrime) (M:z.mat):=
 hold (z.cm98 p M) z.finite.out (q:=fun t=>Finite t.1.2) ⟨fun g=>rep_finite g.1.2⟩
def nib (M:z.mat):z.Pen p:=
 (Image.mk (C:=z.nc98 p M) (I:=z.rods p z.L z.L)
  (fun e=>let t:=e.val.1;(t.1.2 t.1.1.1.1.2).Rod t.2 t.2)
  ⟨fun g=>t98 (p98 ((lp98 z p).sound g.1) g.1.2)⟩).pick
  (fun e=>let t:=e.val.1;letI:=e.property;letI:=Fintype.ofFinite t.2;(t.1.2 t.1.1.1.1.2).nib e.val.2)
lemma jib_add (q e f):z.jib (p:=p) q (e+f)=z.jib q e*z.jib q f:=by
 obtain ⟨j,W,g⟩:=(extend (z.cj98 p q e) f constV).ok
 have m:=(cp98 z p).sound g.1.1.1
 have u:=p98 (I:=fixed Nat.Primes) (A:=fun _=>Nat.Primes) m g.1.1.2
 have x:Rep j (z.jib (p:=p) q e) _:=r98 (p98 u g.1.2)
 have y:Rep j (z.jib (p:=p) q f) _:=r98 (p98 u g.2)
 have a:Rep j (z.jib (p:=p) q (e+f)) _:=r98 (p98 u (Lift.rep_map₂ (fun i j:ℤ=>i+j) g.1.2 g.2))
 have zf:Rep j (z.jib (p:=p) q e*z.jib q f) _:=r98 (p98 (p98 m x) y)
 refine (a.eq_iff zf).mpr (Filter.Eventually.of_forall fun i=>?_ )
 funext;exact mast_add ..
lemma jib_p (e):z.jib (p:=p) p e=z.ballast e:=by
 obtain ⟨j,W,g⟩:=(z.cj98 p p e).ok
 have a:Rep j (z.jib (p:=p) p e) _:=r98 ((z.cj98 p p e).sound g)
 have u:=(g.1.2.eq_iff g.1.1.1.1.1.2).mp rfl
 have zb:Rep j (z.ballast (p:=p) e) _:=r98 (p98 ((cp98 z p).sound g.1.1) g.2)
 refine (a.eq_iff zb).mpr (u.mono fun i h=>?_)
 change (((W i).1.1.2 (W i).1.1.1.1.1.2).jib (W i).1.2 (W i).2)=_
 rw [h]
 funext;exact mast_p ..
lemma jib_zero (q):z.jib (p:=p) q 0= 1:=by
 apply mul_right_cancel (b:=z.jib q 0)
 rw [← jib_add,one_mul,add_zero]
lemma jib_neg (q e):z.jib (p:=p) q (-e)= (z.jib q e)⁻¹:=
 eq_inv_of_mul_eq_one_left (by rw [← jib_add,neg_add_cancel,jib_zero])
open Classical
set_option maxHeartbeats 2400000 in
private lemma all98 (M N:z.mat) (q:HPrime) (e:fixed ℤ):
 z.nib (p:=p) 1=1∧ z.nib (p:=p) (M*N)=z.nib M*z.nib N∧
 z.nib (p:=p) (z.powMat q e)=(z.jib q e).pen∧
 (z.OK M→(z.nib (p:=p) M).Sends z.earth z.earth∧ (z.nib (p:=p) M).Sends z.sea z.sea):=by
 obtain ⟨j,W,g⟩:=(extend (extend (z.cm98 p M) q constV) e constV).ok
 obtain ⟨r,Y,h⟩:=(NF.rep_mat g.1.1.1.1.1.1.1.1.2 g.1.1.1.2 g.1.1.1.2).exists_rep N
 obtain ⟨t,_,f⟩:=reindex_of_eventually ((rep_finite (g.1.1.1.2.reidx r)).mp z.finite.out)
 let R i:=(W (r (t i))).1.1.1
 have u:=g.1.1.1
 have b:=(((cp98 z p).sound u.1).reidx r).reidx t
 have m:=(((lp98 z p).sound u).reidx r).reidx t
 have d:=(u.1.1.1.1.1.2.reidx r).reidx t
 have l:=(u.2.reidx r).reidx t
 have x:=(g.1.1.2.reidx r).reidx t
 have y:=h.reidx t
 have Q:=(g.1.2.reidx r).reidx t
 have E:=(g.2.reidx r).reidx t
 have n {A:z.mat} {X:∀i,Matrix (R i).2 (R i).2 (R i).1.1.1.1.1.2.K} (a:Rep t.stage A X):
    Rep t.stage (z.nib (p:=p) A) (fun i=>letI:=f i;letI:=Fintype.ofFinite (R i).2;
      ((R i).1.2 (R i).1.1.1.1.2).nib (X i)):=
   r98 (models_assumeProof
    ((e:(Σ _:(Σ t:(Σ _:(Σ _:(Σ _:(Σ _:Unit,StationField),Nat.Primes),ℕ),ℝ),
     ∀ p:Nat.Primes,Atlas t.1.1.1.2 p t.1.2 t.2),Type))×Matrix e.2 e.2 e.1.1.1.1.1.2.K)
    (fun v=>Finite v.1.2) _ (z.cm98 p A).e z.finite.out (fun i=>⟨R i,X i⟩) f (p98 m a))
 have o:=NF.rep_matrixOne d l
 have w:Rep _ (z.k.primePow q e) _:=r98 (p98 (p98 (p98 models_empty d) Q) E)
 have a:=n x
 have v:=n y
 have j:Rep _ (z.jib (p:=p) q e) _:=r98 (p98 (p98 b Q) E)
 have O:Rep _ (1:z.Pen p) _:=r98 m
 have H:Rep _ (z.nib (p:=p) M*z.nib N) _:=r98 (p98 (p98 (p98 (p98 m l) l) a) v)
 have J:Rep _ (z.jib (p:=p) q e).pen _:=r98 (p98 m j)
 refine ⟨((n o).eq_iff O).mpr ?_,((n (NF.rep_mmul d l l l x y z.finite.out f)).eq_iff H).mpr ?_,
   ((n (NF.rep_matrixSMul d l l w o)).eq_iff J).mpr ?_,fun h=>?_⟩
 · refine Filter.Eventually.of_forall fun i=>?_
   letI:=f i;letI:=Fintype.ofFinite (R i).2
   funext;rw [Atlas.nib,float_one,penNib_one];rfl
 · refine Filter.Eventually.of_forall fun i=>?_
   letI:=f i;letI:=Fintype.ofFinite (R i).2
   funext;rw [Atlas.nib,float_mul,penNib_mul];rfl
 · refine Filter.Eventually.of_forall fun i=>?_
   letI:=f i;letI:=Fintype.ofFinite (R i).2
   funext;rw [Atlas.nib,float_pow,penNib_smul,penNib_one];rfl
 have k:=(NF.rep_OK d l l x).mp h
 have i:Rep _ (z.earth (p:=p) (I:=z.L)) _:=r98 m
 have y:Rep _ (z.sea (p:=p) (I:=z.L)) _:=r98 m
 have U:Rep _ ((z.nib (p:=p) M).pull z.earth) _:=r98 (p98 (p98 (p98 m l) a) i)
 have V:Rep _ ((z.nib (p:=p) M).pull z.sea) _:=r98 (p98 (p98 (p98 m l) a) y)
 rw [← Rod.pull_iff,← Rod.pull_iff]
 constructor
 · refine (w98 (p98 (p98 m i) U)).mpr ?_
   refine k.mono fun i u c=>?_
   letI:=f i;letI:=Fintype.ofFinite (R i).2
   exact ((R i).1.2 (R i).1.1.1.1.2).nib_le _ u c _
 refine (w98 (p98 (p98 m y) V)).mpr ?_
 refine k.mono fun i u c=>?_
 letI:=f i;letI:=Fintype.ofFinite (R i).2
 exact ((R i).1.2 (R i).1.1.1.1.2).nib_le _ u c _
lemma nib_one:z.nib (p:=p) 1=1:=(z.all98 1 1 p 0).1
lemma nib_mul (M N):z.nib (p:=p) (M*N)=z.nib M*z.nib N:=(z.all98 M N p 0).2.1
lemma nib_pow (q e):z.nib (p:=p) (z.powMat q e)=(z.jib q e).pen:=(z.all98 1 1 q e).2.2.1
lemma nib_p (e):z.nib (p:=p) (z.powMat p e)=(z.ballast e).pen:=by rw [nib_pow,jib_p]
variable {M:z.mat}
lemma nib_earth (h:z.OK M):(z.nib (p:=p) M).Sends z.earth z.earth:=
 ((z.all98 M 1 p 0).2.2.2 h).1
lemma nib_sea (h:z.OK M):(z.nib (p:=p) M).Sends z.sea z.sea:=
 ((z.all98 M 1 p 0).2.2.2 h).2
end Params
end OAI.NumberTheory.RankCircuits.Square
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
namespace Params
variable (z:Params) {p:HPrime} {x y:(fixed Real)} {j k:(fixed Nat)}
structure Digits (p) (j:(fixed Nat)) (x):Prop where
 hp:z.Has p
 strip:z.Strip x
 approx:(AlmostEq z.G.v (z.fare p j) x)
lemma step_digits (hp:z.Has p) (hx:z.Strip x):z.Digits p (z.step p x) x:=
 ⟨hp,hx,z.step_approx hp hx.1⟩
set_option synthInstance.maxSize 2048 in
lemma fare_nat_le:z.fare p j≤ z.fare p k↔ j≤ k:=by
 rw [z.fare_mono,hnatCast_le]
private lemma log98 (z:Params) (p:HPrime):z.G.Mod p.log⁻¹:=by
 refine Grow.trans (Grow.of_abs_le ?_) (B35.twoMod z.G)
 rw [abs_of_pos (inv_pos.mpr p.log_pos),abs_of_pos zero_lt_two,inv_le_comm₀ p.log_pos zero_lt_two]
 simpa only [one_div] using p.log_bounds.1
variable {z}
namespace Digits
variable (h:z.Digits p j x)
include h
set_option synthInstance.maxSize 2048 in
lemma bound:j≤ z.countMaster p:=by
 rw [← z.fare_nat_le (p:=p)]
 apply le_trans _ (z.fare_step ..).1
 have a:=Much.abs_lt h.approx
 rw [abs_one] at a
 have b:=K36.cap (Grow.weaken B35.twice) z.gaps.2.1 z.gaps.2.2.1
 change z.fare p j≤ z.bar^2
 nlinarith only [h.strip.2,b,(le_abs_self _).trans a.le]
set_option synthInstance.maxSize 2048 in
lemma runs:(AlmostEq z.G.v (z.runs j) (x/ p.log)):=by
 have a:z.runs j=z.fare p j/ p.log:=by
  unfold Params.runs Params.fare
  rw [hintCast_hnatCast,div_right_comm _ _ p.log,mul_div_cancel_right₀ _ p.log_pos.ne']
 rw [a,div_eq_mul_inv,div_eq_mul_inv]
 exact h.approx.mul_right (log98 z p)
set_option synthInstance.maxSize 2048 in
lemma min (hy:z.Digits p k y) (l:(AlmostLE z.G.v x y)):
   z.Digits p (min j k) x:=by
 rcases le_total j k with a|a
 · rwa [min_eq_left a]
 rw [min_eq_right a]
 refine ⟨h.hp,h.strip,?_⟩
 have:=(z.fare_nat_le (p:=p)).mpr a
 exact AlmostLE.antisymm ((AlmostLE.of_le this).trans h.approx.le) (l.trans hy.approx.symm.le)
set_option synthInstance.maxSize 2048 in
lemma max (hy:z.Digits p k y) (l:(AlmostLE z.G.v y x)):
   z.Digits p (max j k) x:=by
 rcases le_total k j with a|a
 · rwa [max_eq_left a]
 rw [max_eq_right a]
 refine ⟨h.hp,h.strip,?_⟩
 have:=(z.fare_nat_le (p:=p)).mpr a
 exact AlmostLE.antisymm (hy.approx.le.trans l) (h.approx.symm.le.trans (AlmostLE.of_le this))
end Digits
variable [PrismAPI] (z)
open Pin21 Transfer Transfer.Prog ShelfModel Filter
private abbrev ck98 {z:Params} (X Y:z.soil p) (c:z.Cell p):=
 extend (kl98 X Y) c (a:=fun t=>(t.1.1.1.2 t.1.1.1.1.1.1.2).Chip)
  ⟨fun g=>t98 ((cp98 z p).sound g.1.1.1)⟩
private def val98 {z:Params} (X Y:z.soil p) (c:z.Cell p):fixed ℝ:=
 (Image.mk (C:=ck98 X Y c) (I:=fixed ℝ) (fun _=>ℝ) constV).pick
 (fun q=>Atlas.len q.1.1.2 q.1.2 q.2)
private lemma measure98 {k:StationField} {q:Nat.Primes} {n:ℕ} {b:ℝ}
 (A:Atlas k q n b) (I:Type) [Finite I] [Nonempty I] (j r:ℕ) (c:A.Chip):
 let E:=A.earth I
 let B:=(A.ballast j).pen.send E
 let R:=(A.gust fun d=>r*d.beat).pen (I:=I)
 Atlas.len (Atlas.landSup B (R.send E)) E c/c.cell.b/
  ((Module.finrank ℚ k.K:ℝ)*(Nat.card I:ℝ)*n*n)=
  ((j:ℝ)/n)*(((↑(r*c.beat):ℝ)*c.P.μ/c.cell.b)/n):=by
 dsimp only
 rw [Atlas.len]
 simp only [Atlas.sup_apply,Atlas.send_apply,Atlas.wind_apply,Atlas.earth,Atlas.ballast,
  Atlas.gust,lanes_sup,lanes_shift,zpow_natCast,c.P.len_lanes]
 rw [← crate,c.P.length_crate]
 have hd:(Module.finrank ℚ k.K:ℝ)≠0:=by exact_mod_cast Module.finrank_pos.ne'
 have hI:(Nat.card I:ℝ)≠0:=by exact_mod_cast (Nat.card_pos (α:=I)).ne'
 field_simp
set_option maxHeartbeats 1050000 in
set_option synthInstance.maxSize 2048 in
lemma wall_density (j r) (c:z.Cell p):
  z.density (z.wall j r) z.earth c= z.runs j* c.height (z.rhythm r c):=by
 obtain ⟨k,W,g⟩:=(extend (extend (lp98 z p) j constV) r constV).ok
 have t:=g.1.1.1
 have m:=(cp98 z p).sound t
 have v:=(lp98 z p).sound g.1.1
 have l:=g.1.1.2
 have y:Rep k (z.earth (p:=p) (I:=z.L)) _:=r98 v
 have b:Rep k (z.ballast (p:=p) j) _:=r98 (p98 m (Lift.rep_map (fun x:ℕ=>(x:ℤ)) g.1.2))
 have B:Rep k (Wind.blow (z.ballast (p:=p) j) z.earth) _:=r98 (p98 (p98 (p98 v l) (r98 (p98 v b))) y)
 have d:Rep k (z.rhythm (p:=p) r) _:=r98 (p98 m g.2)
 have R:Rep k (z.stroke (p:=p) r) _:=r98 (p98 m d)
 have G:Rep k (Wind.blow (z.stroke (p:=p) r) z.earth) _:=r98 (p98 (p98 (p98 v l) (r98 (p98 v R))) y)
 have H:Rep k (z.wall (p:=p) j r) _:=r98 (p98 (p98 v B) G)
 have n:=phnat (α:=ℝ) t.1.1.2
 have dg:=Lift.rep_map (fun a:StationField=>(Module.finrank ℚ a.K:ℝ)) t.1.1.1.1.2
 have a:=pm (pm (pm dg (phnat (α:=ℝ) (rep_hcard l))) n) n
 have u:=pd (phnat (α:=ℝ) g.1.2) n
 have h:Rep k (z.chip p) _:=t98 m
 obtain ⟨s,C,e⟩:=h.exists_rep c
 obtain ⟨w,X,o⟩:=(l.reidx s).exists_rep (Classical.ofNonempty:z.L)
 have f:Rep s.stage c.freq _:=r98 (p98 (m.reidx s) e)
 have i:Rep s.stage c.tick _:=r98 (p98 (m.reidx s) e)
 have E:Rep s.stage (val98 (z.wall j r) z.earth c) _:=r98 (p98 ((p98 (p98 v H) y).reidx s) e)
 have T:=phnat (α:=ℝ) (rep_ieval (h.reidx s) (rep_std _ ℕ) (d.reidx s) e)
 have D:=pd (pd E f) (a.reidx s)
 have Y:=pm (u.reidx s) (pd (pd (pm T i) f) (n.reidx s))
 apply ((D.reidx w).eq_iff (Y.reidx w)).mpr
 filter_upwards [(rep_finite ((l.reidx s).reidx w)).mp z.finite.out] with i fin
 letI:Nonempty (W (s (w i))).1.1.2:=⟨X i⟩
 exact measure98 _ _ _ _ (C (w i))
set_option synthInstance.maxSize 2048 in
lemma wall_vol (h:z.Digits p j x):
  (AlmostEq z.G.v (z.vol (z.wall (p:=p) j 8) z.earth) ((2*z.bar)* x)):=by
 rw [show (2*z.bar)* x= p.log* (x/ p.log* (2*z.bar)) by
  have:=p.log_pos.ne';field_simp]
 have b:z.G.Mod z.bar:=z.on_r.2.mono z.rG.le
 have m:z.G.Mod (x/p.log):=by
  rw [div_eq_mul_inv]
  exact (B35.down b h.strip.1 h.strip.2).mul (log98 z p)
 have n:=(B35.twoMod z.G).mul b
 refine z.vol_constant h.hp (m.mul n) (fun c=>?_)
 rw [wall_density]
 exact h.runs.mul (z.beats_full p c) (AlmostEq.bounded h.runs m) (AlmostEq.bounded (z.beats_full p c) n)
end Params
end OAI.NumberTheory.RankCircuits.Square
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NSA.Pin21
open NumberField WPrism
section
variable {k₀:StationField} {p:Nat.Primes} {n:ℕ} {b:ℝ}
namespace Atlas
variable (A:Atlas k₀ p n b)
def ghost {I:Type} (s:Stamp):A.Land I:=
 fun c=> lanes I (c.room s).ghost
def berth {I:Type} (s:Stamp) (a:Gauge):A.Land I:=
 fun c=> lanes I ((c.room s).berth a)
variable {A} {I:Type} {s t:Stamp}
private lemma blew98 (A:Atlas k₀ p n b) (I:Type) (s:Stamp) (u:A.Wind):
 u.pen.send (A.ghost (I:=I) s)=A.ghost s:=by
 funext c
 simp only [send_apply,wind_apply,ghost,lanes_shift,Cabin.ghost_shift]
private lemma blank98 {c:A.Chip} (x:I→ c.P.F) (h:¬c.Lit s):landHas (A.ghost s) x:=by
 change x∈lanes I (c.room s).ghost
 rw [(c.room s).ghost_off (Chip.room_off h)]
 exact mem_lanes.mpr fun _=>trivial
private lemma hold98 (A:Atlas k₀ p n b) (I:Type) (s:Stamp) (r:A.Rod I I):
 landLe (A.ghost s) (r.pull (A.ghost s)):=by
 intro c x hx
 change r c x∈lanes I (c.room s).ghost
 let a:=(c.room s).code
 have b:∃ y,x=a• y:=by
  have d (j):c.P.ι a∣ x j:=Ideal.mem_span_singleton.mp (mem_lanes.mp hx j)
  choose y e using d
  exact ⟨y,funext fun j=>(e j).trans (Algebra.smul_def a _).symm⟩
 obtain ⟨y,rfl⟩:=b
 erw [map_smul (show (I→ c.P.F)→ₗ[c.P.T] (I→ c.P.F) from r c) a y]
 exact mem_lanes.mpr fun k=>Ideal.mem_span_singleton.mpr ⟨(r c y) k,Algebra.smul_def a _⟩
private lemma base98 (A:Atlas k₀ p n b) (I:Type) (s:Stamp):
 A.berth s ⟨0,0⟩=landSup (A.earth I) (A.ghost s):=by
 funext c
 simp only [sup_apply,earth,ghost,berth,Cabin.berth_zero,lanes_sup]
 rfl
private lemma pad98 (A:Atlas k₀ p n b) (I:Type) (a:Gauge) (h:t≤ s):
 landSup (A.berth (I:=I) s a) (A.ghost t)=A.berth t a:=by
 funext c
 simp only [sup_apply,ghost,berth,lanes_sup,(c.room_part h).berth]
private lemma twist98 (A:Atlas k₀ p n b) (I:Type) (s:Stamp) (a:Gauge) (e:ℤ):
 A.berth (I:=I) s (Mode.shiftGauge a e)=(A.ballast e).pen.send (A.berth s a):=by
 funext c
 simp only [send_apply,wind_apply,ballast,lanes_shift,berth,Mode.shiftGauge,Cabin.berth_twist]
private lemma jib98 (A:Atlas k₀ p n b) (I:Type) (s:Stamp) (a:Gauge) (e:ℤ) {q} (h:q≠p):
 (A.jib q e).pen.send (A.berth (I:=I) s a)=A.berth s a:=by
 funext c
 simp only [send_apply,wind_apply,jib,lanes_shift,berth,mast_off _ h]
private lemma rack98 (A:Atlas k₀ p n b) (I:Type) (s:Stamp) {a d:Fin 3} (h:a≤d):
 landLe (A.berth (I:=I) s ⟨a,0⟩) (A.berth s ⟨d,0⟩):=by
 intro c
 simp only [berth,Cabin.berth_zero]
 exact lanes_mono _ ((c.room s).rack_mono h)
end Atlas
end
def Mode.tare (a:Mode):Mode:=Lift.map (fun a:Gauge=> (⟨a.shape,0⟩:Gauge)) a
namespace Params
variable [PrismAPI] (z:Params) {p:HPrime}
open Transfer Transfer.Prog ShelfModel Filter
private abbrev gs98 (z:Params) (p:HPrime) (s:Slot):=extend (lp98 z p) s constV
def ghost (s:Slot):z.soil p:=
 (Image.mk (C:=gs98 z p s) (I:=z.parcel p z.L) (fun t=>(t.1.1.2 t.1.1.1.1.1.2).Land t.1.2)
  ⟨fun g=>t98 ((lp98 z p).sound g.1)⟩).pick (fun t=>(t.1.1.2 t.1.1.1.1.1.2).ghost t.2)
def berth (s:Slot) (a:Mode):z.soil p:=
 (Image.mk (C:=extend (gs98 z p s) a constV) (I:=z.parcel p z.L)
  (fun t=>(t.1.1.1.2 t.1.1.1.1.1.1.2).Land t.1.1.2)
  ⟨fun g=>t98 ((lp98 z p).sound g.1.1)⟩).pick (fun t=>(t.1.1.1.2 t.1.1.1.1.1.1.2).berth t.1.2 t.2)
abbrev plain (s:Slot):z.soil p:=z.berth s .canon
lemma ghost_wind (s) (u:z.Wind p):Wind.blow u (z.ghost s)=z.ghost s:=by
 obtain ⟨j,W,g⟩:=(gs98 z p s).ok
 have m:=(lp98 z p).sound g.1
 have G:Rep j (z.ghost (p:=p) s) _:=r98 (p98 m g.2)
 have V:Rep j (z.winds p) _:=t98 ((cp98 z p).sound g.1.1)
 obtain ⟨r,Y,y⟩:=V.exists_rep u
 have v:=m.reidx r
 have a:=G.reidx r
 have b:Rep _ (Wind.blow u (z.ghost s)) _:=r98 (p98 (p98 (p98 v (g.1.2.reidx r)) (r98 (p98 v y))) a)
 exact (b.eq_iff a).mpr (Eventually.of_forall fun i=>Atlas.blew98 _ _ _ _)
lemma ghost_all {s} {c:z.Cell p} (h:¬c.Lit s) (x:z.yarn c):Land.Holds (z.ghost s) x:=by
 obtain ⟨j,W,g⟩:=(gs98 z p s).ok
 have m:=(lp98 z p).sound g.1
 have v:=(cp98 z p).sound g.1.1
 have T:Rep j (z.chip p) _:=t98 v
 obtain ⟨r,C,a⟩:=T.exists_rep c
 have Y:Rep r.stage (z.vec c z.L) _:=t98 (p98 (p98 (v.reidx r) a) (g.1.2.reidx r))
 obtain ⟨u,X,b⟩:=Y.exists_rep x
 have L:Tr u.stage (c.Lit s) _:=w98 (p98 (p98 ((v.reidx r).reidx u) (a.reidx u)) ((g.2.reidx r).reidx u))
 have G:Rep j (z.ghost (p:=p) s) _:=r98 (p98 m g.2)
 have e:=(p98 (I:=z.chip p) (A:=fun d=>(d.1.2 d.1.1.1.1.2).Chip) (m.reidx r) a).reidx u
 have B:Tr _ (Land.Holds (z.ghost s) x) _:=w98 (p98 (p98 e ((G.reidx r).reidx u)) b)
 exact B.mpr (((tr_not _ _ L).mp h).mono fun i t=>Atlas.blank98 (X i) t)
lemma ghost_off {s} {c:z.Cell p} (h:¬c.Lit s) (K):pointLe c K (z.ghost s):=
 (point_mem c).mpr fun x _=>z.ghost_all h x
lemma ghost_sends (r:z.Pen p) (s):r.Sends (z.ghost s) (z.ghost s):=by
 rw [←Rod.pull_iff]
 obtain ⟨j,W,g⟩:=(gs98 z p s).ok
 have m:=(lp98 z p).sound g.1
 have G:Rep j (z.ghost (p:=p) s) _:=r98 (p98 m g.2)
 have U:Rep j (z.rods p z.L z.L) _:=t98 (p98 m g.1.2)
 obtain ⟨u,R,d⟩:=U.exists_rep r
 have v:=m.reidx u
 have a:=G.reidx u
 have H:Rep _ (r.pull (z.ghost s)) _:=r98 (p98 (p98 (p98 v (g.1.2.reidx u)) d) a)
 have k:Tr _ (z.ghost s≤ r.pull (z.ghost s)) _:=w98 (p98 (p98 v a) H)
 exact k.mpr (Eventually.of_forall fun i=>Atlas.hold98 _ _ _ _)
set_option maxHeartbeats 980000 in
private lemma bp98 (s t:Slot) (a:Mode):
 z.ghost (p:=p) s≤ z.berth s a∧ z.plain (p:=p) s=z.earth⊔ z.ghost s∧
 (t≤ s→ z.ghost (p:=p) s≤ z.ghost t∧ z.berth (p:=p) s a⊔ z.ghost t=z.berth t a):=by
 obtain ⟨j,W,g⟩:=(extend (extend (gs98 z p s) t constV) a constV).ok
 have m:=(lp98 z p).sound g.1.1.1
 have x:=g.1.1.2
 have y:=g.1.2
 have G:Rep j (z.ghost (p:=p) s) _:=r98 (p98 m x)
 have H:Rep j (z.ghost (p:=p) t) _:=r98 (p98 m y)
 have A:Rep j (z.berth (p:=p) s a) _:=r98 (p98 (p98 m x) g.2)
 have B:Rep j (z.berth (p:=p) t a) _:=r98 (p98 (p98 m y) g.2)
 have C:Rep j (z.plain (p:=p) s) _:=r98 (p98 (p98 m x) (rep_std j (⟨0,0⟩:Gauge)))
 have E:Rep j (z.earth (p:=p) (I:=z.L)) _:=r98 m
 have F:Rep j (z.earth⊔ z.ghost (p:=p) s) _:=r98 (p98 (p98 m E) G)
 have P:Rep j (z.berth (p:=p) s a⊔ z.ghost t) _:=r98 (p98 (p98 m A) H)
 have k:Tr j (z.ghost (p:=p) s≤ z.berth s a) _:=w98 (p98 (p98 m G) A)
 have h:Tr j (z.ghost (p:=p) s≤ z.ghost t) _:=w98 (p98 (p98 m G) H)
 refine ⟨k.mpr (Eventually.of_forall fun i c=>lanes_mono _ ((c.room _).on_berth _)),
    (C.eq_iff F).mpr (Eventually.of_forall fun i=>?_),fun l=>?_⟩
 · exact Atlas.base98 _ _ _
 have v:=(rep_truth (Lift.rep_map₂ (fun a b:Stamp=>a≤ b) y x)).mp l
 refine ⟨h.mpr (v.mono fun i d c=>lanes_mono _ (c.room_part d).ghost),(P.eq_iff B).mpr (v.mono fun i d=>?_)⟩
 exact Atlas.pad98 _ _ _ d
lemma ghost_mono {s t} (l:t≤ s):z.ghost (p:=p) s≤ z.ghost t:=((z.bp98 s t .canon).2.2 l).1
lemma ghost_le (s a):z.ghost (p:=p) s≤ z.berth s a:=(z.bp98 s s a).1
lemma berth_pad {s t} (l:t≤ s) (a):z.berth s a⊔ z.ghost t=z.berth (p:=p) t a:=((z.bp98 s t a).2.2 l).2
lemma berth_mono {s t} (l:t≤ s) (a):z.berth (p:=p) s a≤ z.berth t a:=le_sup_left.trans_eq (z.berth_pad l a)
lemma plain_eq (s):z.plain (p:=p) s=z.earth⊔ z.ghost s:=(z.bp98 s s .canon).2.1
set_option maxHeartbeats 1050000 in
private lemma tw98 (s:Slot) (a:Mode) (e:fixed ℤ) (q:HPrime):
 z.berth s (a.twist e)=Wind.blow (z.ballast e) (z.berth (p:=p) s a)∧
 (q≠p→ Wind.blow (z.jib q e) (z.berth s a)=z.berth (p:=p) s a):=by
 obtain ⟨j,W,g⟩:=(extend (extend (extend (gs98 z p s) a constV) e constV) q constV).ok
 have h:=g.1.1
 have v:=h.1.1
 have m:=(lp98 z p).sound v
 have u:=(cp98 z p).sound v.1
 have b:Rep j (z.berth (p:=p) s a) _:=r98 (p98 (p98 m h.1.2) h.2)
 have t:Rep j (z.berth (p:=p) s (a.twist e)) _:=r98 (p98 (p98 m h.1.2) (Lift.rep_map₂ Mode.shiftGauge h.2 g.1.2))
 have x:Rep j (z.ballast (p:=p) e) _:=r98 (p98 u g.1.2)
 have y:Rep j (z.jib (p:=p) q e) _:=r98 (p98 (p98 u g.2) g.1.2)
 have B:Rep j (Wind.blow (z.ballast e) (z.berth (p:=p) s a)) _:=r98 (p98 (p98 (p98 m v.2) (r98 (p98 m x))) b)
 have J:Rep j (Wind.blow (z.jib q e) (z.berth (p:=p) s a)) _:=r98 (p98 (p98 (p98 m v.2) (r98 (p98 m y))) b)
 refine ⟨(t.eq_iff B).mpr (Eventually.of_forall fun i=>Atlas.twist98 _ _ _ _ _),fun l=>?_⟩
 exact (J.eq_iff b).mpr (((tr_not _ _ (g.2.eq_iff v.1.1.1.1.2)).mp l).mono fun i d=>Atlas.jib98 _ _ _ _ _ d)
lemma berth_twist (s a e):
 z.berth s (a.twist e)=Wind.blow (z.ballast e) (z.berth (p:=p) s a):=(z.tw98 s a e p).1
lemma jib_off_berth {q} (h:q≠p) (s a e):
 Wind.blow (z.jib q e) (z.berth s a)=z.berth (p:=p) s a:=(z.tw98 s a e q).2 h
lemma berth_tare (s a):
 z.berth (p:=p) s a=Wind.blow (z.ballast a.shift) (z.berth s a.tare):=by
 rw [←berth_twist]
 suffices a.tare.twist a.shift=a by rw [this]
 obtain ⟨j,A,h⟩:=GermKit.g_surj _ (germEquiv _ a)
 have m:Rep j a A:=rep_hy.mpr h.symm
 exact ((Lift.rep_map₂ Mode.shiftGauge (Lift.rep_map (fun a:Gauge=>⟨a.shape,0⟩) m)
  (Lift.rep_map Gauge.shift m)).eq_iff m).mpr (Eventually.of_forall fun i=>by simp [Mode.shiftGauge])
lemma berth_shape {a b:Mode} (h:a.shape≤ b.shape) (l:b.shift≤ a.shift) (s):
 z.berth (p:=p) s a≤ z.berth s b:=by
 rw [z.berth_tare s a,z.berth_tare s b]
 refine (z.ballast_anti l _).trans ((z.ballast b.shift).mono ?_)
 obtain ⟨j,W,g⟩:=(extend (extend (gs98 z p s) a constV) b constV).ok
 have m:=(gs98 z p s).sound g.1.1
 have A:Rep j (z.berth (p:=p) s a.tare) _:=r98 (p98 m (Lift.rep_map (fun a:Gauge=>(⟨a.shape,0⟩:Gauge)) g.1.2))
 have B:Rep j (z.berth (p:=p) s b.tare) _:=r98 (p98 m (Lift.rep_map (fun a:Gauge=>(⟨a.shape,0⟩:Gauge)) g.2))
 have t:Tr j (z.berth (p:=p) s a.tare≤ z.berth s b.tare) _:=w98 (p98 (p98 ((lp98 z p).sound g.1.1.1) A) B)
 have u:=rep_truth (Lift.rep_map₂ (fun x y:Fin 3=>x≤ y) (Lift.rep_map Gauge.shape g.1.2) (Lift.rep_map Gauge.shape g.2))
 exact t.mpr ((u.mp h).mono fun i d=>Atlas.rack98 _ _ _ d)
end Params
end OAI.NumberTheory.RankCircuits.Square
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
namespace Params
variable [PrismAPI] (z:Params) {p:HPrime}
def bow (a b:(fixed Real)):z.Pen p:=z.prune (z.fog a b)
lemma bow_sends (a b) (K:z.soil p):(z.bow a b).Sends K K:=z.prune_sends _ _
lemma prune_comm (f:z.Flag p) (r:z.Pen p):
   z.prune f* r= r* z.prune f:=by
 apply Rod.ext;intro c x
 by_cases h:c∈ f
 · simp [z.prune_on h]
 · simp [z.prune_off h]
lemma bow_comm (a b) (r:z.Pen p):z.bow a b* r= r* z.bow a b:=z.prune_comm _ _
lemma bow_zero (a):z.bow (p:=p) a a= 0:=by
 apply Rod.ext;intro c x
 rw [bow,z.prune_off (fun h=> lt_irrefl _ (z.fog_lt h)),Rod.zero_hit]
set_option synthInstance.maxSize 2048 in
lemma bow_mono {a b c d} (l:a≤ c) (u:d≤ b):
   z.bow a b* z.bow c d= z.bow (p:=p) c d:=by
 apply Rod.ext;intro i x
 by_cases h:i∈ z.fog c d
 · rw [Rod.mul_hit,bow,z.prune_on (z.fog_mono l u h)]
 · simp [bow,z.prune_off h]
set_option synthInstance.maxSize 2048 in
lemma bow_min (a b c):
   z.bow a b* z.bow a c= z.bow (p:=p) a (min b c):=by
 rcases le_total b c with h|h
 · rw [min_eq_left h,bow_comm,z.bow_mono le_rfl h]
 · rw [min_eq_right h,z.bow_mono le_rfl h]
set_option synthInstance.maxSize 2048 in
lemma bow_sep {a b c} (ha:0< a) (l:a≤ b) (u:c≤ a*p.num):
   z.bow (p:=p) a b* z.bow b c= 0:=by
 apply Rod.ext;intro i x
 by_cases h:i∈ z.fog b c
 · rw [Rod.mul_hit,bow,z.prune_off (z.fog_sep ha l u h),Rod.zero_hit]
 · simp [bow,z.prune_off h]
lemma bow_shift (a b) (k:(fixed Int)):
  z.bow (a* p.num^ k) (b* p.num^ k)= z.bow (p:=p) a b:=by
 unfold bow;rw [fog_shift]
variable {K L:z.soil p} {c:z.Cell p} {f:z.Flag p}
open NSA.Pin21 NSA.Transfer NSA.Transfer.Prog NSA.ShelfModel Filter
set_option maxHeartbeats 600000 in
lemma density_sup (K L:z.soil p) (c):
  z.density K (K⊔ L) c= z.density K L c:=by
 obtain ⟨j,W,g⟩:=(ckl98 c K L).ok
 have m:=(lp98 z p).sound g.1.1.1
 have x:=g.1.2
 have y:=g.2
 have u:Rep j (K⊔ L) _:=r98 (p98 (p98 m x) y)
 have a:Rep j (val98 K (K⊔ L) c) _:=r98 (p98 (p98 (p98 m x) u) g.1.1.2)
 have b:Rep j (val98 K L c) _:=r98 (p98 (p98 (p98 m x) y) g.1.1.2)
 apply congrArg (fun t:fixed ℝ=>t/c.freq/z.area)
 apply (a.eq_iff b).mpr
 exact Eventually.of_forall fun i=>congrArg (fun t:ℕ=>Real.log t*(W i).1.1.2.P.factor)
  (rix_sup ((W i).1.2 (W i).1.1.2) ((W i).2 (W i).1.1.2))
set_option maxHeartbeats 900000 in
private lemma prune98 (K L:z.soil p) (c:z.Cell p) (f:z.Flag p):
 (c∈f→ val98 K ((z.prune f).send L) c=val98 K L c)∧
 (c∉f→ val98 K ((z.prune f).send L) c=0):=by
 obtain ⟨j,W,g⟩:=(ckl98 c K L).ok
 have m:=(lp98 z p).sound g.1.1.1
 have h:Rep j (z.chip p) _:=t98 ((cp98 z p).sound g.1.1.1.1)
 obtain ⟨r,F,b⟩:=(rep_arr h (rep_std _ Prop)).exists_rep f
 have d:=g.1.1.2.reidx r
 have v:=m.reidx r
 have x:=g.1.2.reidx r
 have y:=g.2.reidx r
 have T:Tr r.stage (c∈f) _:=rep_truth (rep_ieval (h.reidx r) (rep_std _ Prop) b d)
 have A:Rep r.stage (z.prune f) _:=r98 (p98 v b)
 have U:Rep r.stage ((z.prune f).send L) _:=r98 (p98 (p98 (p98 v (g.1.1.1.2.reidx r)) A) y)
 have Z:Rep r.stage (val98 K ((z.prune f).send L) c) _:=r98 (p98 (p98 (p98 v x) U) d)
 have Y:Rep r.stage (val98 K L c) _:=r98 (p98 (p98 (p98 v x) y) d)
 constructor
 · intro a
   apply (Z.eq_iff Y).mpr
   filter_upwards [T.mp a] with i e
   simp [Atlas.len,Atlas.send_apply,Atlas.prune,e]
 intro a
 apply (Z.eq_iff (pz _)).mpr
 filter_upwards [(tr_not _ _ T).mp a] with i e
 rw [Atlas.len]
 apply WPrism.len_zero
 simp [Atlas.send_apply,Atlas.prune,e]
lemma density_prune_on (K L) (h:c∈ f):
  z.density K ((z.prune f).send L) c= z.density K L c:=
 congrArg (fun t:fixed ℝ=>t/c.freq/z.area) ((z.prune98 K L c f).1 h)
lemma density_prune_off (K L) (h:c∉ f):z.density K ((z.prune f).send L) c= 0:=by
 change val98 K ((z.prune f).send L) c/c.freq/z.area=0
 rw [(z.prune98 K L c f).2 h,zero_div,zero_div]
abbrev stock:z.soil p:=z.raise z.earth
abbrev tailstock:z.soil p:=z.raise ((Params.Wind.blow (z.stroke 4) z.earth))
abbrev rim (j:(fixed Nat)):z.soil p:=z.raise (z.wall j 4)
set_option synthInstance.maxSize 2048 in
lemma raise_send {r:z.Pen p} {K L}
  (h:r.Sends z.sea z.sea) (k:r.Sends K L):r.Sends (z.raise K) (z.raise L):=
 (h.to le_sup_left).sup (((z.stroke 2).sends _ _ _ |>.mpr k).to le_sup_right)
end Params
end OAI.NumberTheory.RankCircuits.Square
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
namespace Atlas
variable {k:StationField} {p:Nat.Primes} {n:ℕ} {b:ℝ}
private lemma fee98 (A:Atlas k p n b) (I:Type) (s:Stamp):
 landLe (A.berth (I:=I) s (Mode.shiftGauge ⟨1,0⟩ (2*s.m n*clearance k.K p:ℕ))) (A.berth s ⟨0,0⟩)∧
 landLe (A.berth (I:=I) s (Mode.shiftGauge ⟨2,0⟩ (s.m n))) (A.berth s ⟨1,0⟩):=by
 constructor<;> intro c<;> apply lanes_mono
 · unfold Mode.shiftGauge
   rw [Cabin.berth_twist _ ⟨1,0⟩,Cabin.berth_zero,Cabin.berth_zero,zpow_natCast]
   by_cases h:c.Lit s
   · rw [←Chip.room_on h]
     exact c.P.conduct ..
   · rw [(c.room s).top_off (Chip.room_off h) ((c.room s).on 0)]
     exact le_top
 · unfold Mode.shiftGauge
   rw [Cabin.berth_twist _ ⟨2,0⟩,Cabin.berth_zero,Cabin.berth_zero,zpow_natCast]
   by_cases h:c.Lit s
   · rw [←Chip.room_on h]
     exact c.P.ratio_clear ..
   · rw [(c.room s).top_off (Chip.room_off h) ((c.room s).on 1)]
     exact le_top
end Atlas
namespace Params
open NSA.Pin21
variable [PrismAPI] (z:Params) {p:HPrime}
open Transfer Transfer.Prog ShelfModel
private lemma bill98 {j:Stage} {K:Sample→StationField} {P:Sample→Nat.Primes}
 {N:Sample→ℕ} {S:Sample→Stamp} {s:Slot} (u:Rep j z.k K) (v:Rep j p P)
 (w:Rep j z.n N) (x:Rep j s S):
 Rep j (z.sepBill s p) (fun i=>2*(S i).m (N i)*clearance (K i).K (P i)):=by
 have d:Rep j (z.k.diff p) _:=r98 (p98 (p98 models_empty u) v)
 have l:=Lift.rep_map Real.log (phnat (α:=ℝ) (Lift.rep_map (fun p:Nat.Primes=>p.val) v))
 have a:Rep j (hnceil (z.k.diff p/p.log)) _:=r98 (p98 models_empty (pd d l))
 exact pm (pm (rep_std j (2:ℕ)) (Lift.rep_map₂ Stamp.m x w)) a
set_option maxHeartbeats 1200000 in
private lemma clear98 (s:Slot):
 z.berth (p:=p) s (Mode.sep.twist (z.sepBill s p))≤z.berth s .canon∧
 z.berth (p:=p) s (Mode.ratio.twist (z.ratioBill s))≤z.berth s .sep:=by
 obtain ⟨j,W,g⟩:=(gs98 z p s).ok
 have m:=(lp98 z p).sound g.1
 have b:=(gs98 z p s).sound g
 have t:=g.1.1
 have n:=t.1.1.2
 have a:=z.bill98 t.1.1.1.1.2 t.1.1.1.2 n g.2
 have e:=Lift.rep_map₂ Stamp.m g.2 n
 have A:Rep j (z.berth (p:=p) s .canon) _:=r98 (p98 b (rep_std j (⟨0,0⟩:Gauge)))
 have y:=rep_std j (⟨1,0⟩:Gauge)
 have B:Rep j (z.berth (p:=p) s .sep) _:=r98 (p98 b y)
 have X:Rep j (z.berth (p:=p) s (Mode.sep.twist (z.sepBill s p))) _:=
  r98 (p98 b (Lift.rep_map₂ Mode.shiftGauge y (phnat (α:=ℤ) a)))
 have Y:Rep j (z.berth (p:=p) s (Mode.ratio.twist (z.ratioBill s))) _:=
  r98 (p98 b (Lift.rep_map₂ Mode.shiftGauge (rep_std j (⟨2,0⟩:Gauge)) (phnat (α:=ℤ) e)))
 have t₁:Tr j (z.berth (p:=p) s (Mode.sep.twist (z.sepBill s p))≤z.berth s .canon) _:=w98 (p98 (p98 m X) A)
 have t₂:Tr j (z.berth (p:=p) s (Mode.ratio.twist (z.ratioBill s))≤z.berth s .sep) _:=w98 (p98 (p98 m Y) B)
 exact (tr_and _ _ _ _ t₁ t₂).mpr (Filter.Eventually.of_forall fun i=>Atlas.fee98 _ _ _)
lemma berth_sep (s):
 z.berth (p:=p) s (Mode.sep.twist (z.sepBill s p))≤z.berth s .canon:=(z.clear98 s).1
lemma berth_ratio (s):
 z.berth (p:=p) s (Mode.ratio.twist (z.ratioBill s))≤z.berth s .sep:=(z.clear98 s).2
def fullBill (s:Slot) (p:HPrime):(fixed Int):=
 (z.sepBill s p:(fixed Int))+ z.ratioBill s
lemma fullBill_ratio (s):
  (Params.Wind.blow (z.ballast (z.fullBill s p)) (z.berth (p:=p) s .ratio))≤ z.plain s:=by
 rw [fullBill,ballast_add,Wind.mul,← berth_twist]
 refine ((z.ballast _).mono (z.berth_ratio s)).trans ?_
 rw [← berth_twist];exact z.berth_sep s
lemma berth_low (s) (a:Mode):
  (Params.Wind.blow (z.ballast a.shift) (z.plain s))≤ z.berth (p:=p) s a:=by
 rw [plain,← berth_twist]
 exact z.berth_shape (by simpa using a.shape_min) (by simp) s
lemma berth_high (s) (a:Mode):
  z.berth (p:=p) s a≤ (Params.Wind.blow (z.ballast (a.shift- z.fullBill s p)) (z.plain s)):=by
 refine le_trans (z.berth_shape (b:=Mode.ratio.twist a.shift) (by simpa using a.shape_max)
  (by simp) s) ?_
 rw [berth_twist,Wind.le_right,←Wind.mul,←ballast_neg,←ballast_add,
  neg_sub,sub_add_cancel]
 exact z.fullBill_ratio s
end Params
end OAI.NumberTheory.RankCircuits.Square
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
def SplitJoint (s t:Stamp):= ∀ c:A.Chip,(c.room s).SplitJoint (c.room t)
def joint {I:Type} (s t:Stamp):A.Land I:=
 fun c=> lanes I ((c.room s).lock (c.room t))
def slit {I:Type} (s t:Stamp):A.Land I:=
 fun c=> lanes I ((c.room s).slit (c.room t))
set_option synthInstance.maxSize 2048 in
lemma LensMatch.split {s t k} (h:A.LensMatch s t k):A.SplitJoint s t:=by
 intro c
 by_cases l:c.Lit t
 · exact Cabin.split_of (h.lt l)
 · exact Cabin.split_off (h.off l).1 (h.off l).2
private lemma knot98 (I:Type) (s t:Stamp):
 A.joint (I:=I) s t=A.joint t s∧
 landLe (A.joint (I:=I) s t) (landSup (A.earth I) (A.ghost s))∧
 landLe (A.earth I) (A.joint s t)∧
 landLe (A.slit (I:=I) s t) (landSup (A.earth I) (A.ghost s))∧
 landLe (A.ghost (I:=I) s) (A.slit s t)∧
 (A.SplitJoint s t→ A.joint s t=landSup (A.earth I) (landInf (A.ghost s) (A.ghost t))):=by
 refine ⟨?_,?_,?_,?_,?_,fun u=>?_⟩
 · funext c
   unfold joint
   rw [Cabin.lock_swap]
 · intro c
   rw [sup_apply,earth,ghost,lanes_sup]
   exact lanes_mono I (c.P.lat_mono (dvd_mul_right ..))
 · exact fun c=>lanes_mono I (c.P.O_lat _)
 · intro c
   rw [sup_apply,earth,ghost,lanes_sup]
   exact lanes_mono I (c.P.cut_lat ..)
 · exact fun c=>lanes_mono I (c.P.on_cut ..)
 · funext c
   rw [sup_apply,inf_apply,earth,ghost,ghost,lanes_inf,lanes_sup]
   have e:c.P.I ((c.room s).code*(c.room t).code)=(c.room s).ghost⊓ (c.room t).ghost:=
    le_antisymm (le_inf (c.P.I_mono (dvd_mul_right ..)) (c.P.I_mono (dvd_mul_left ..)))
     (fun _ x=>c.P.mem_I.mpr (Fork.combine_zero (u c) (c.P.mem_I.mp x.1) (c.P.mem_I.mp x.2)))
   exact congrArg (lanes I) (congrArg (c.P.O⊔ ·) e)
end Atlas
end
namespace Params
open NSA.Pin21
variable [PrismAPI] (z:Params) {p:HPrime}
set_option synthInstance.maxSize 2048 in
def SplitJoint (s t:Slot) (p:HPrime):=
 pred (extend (extend (cp98 z p) s constV) t constV) (fun q=>(q.1.1.2 q.1.1.1.1.1.2).SplitJoint q.1.2 q.2)
open Transfer Transfer.Prog ShelfModel
private abbrev jt98 (p:HPrime) (s t:Slot):=extend (extend (lp98 z p) s constV) t constV
private abbrev land98 (p:HPrime) (s t:Slot):Image (z.jt98 p s t) (z.parcel p z.L):=
 ⟨fun e=>(e.1.1.1.2 e.1.1.1.1.1.1.2).Land e.1.1.2,⟨fun g=>t98 ((lp98 z p).sound g.1.1)⟩⟩
def joint (s t:Slot):z.soil p:=(z.land98 p s t).pick (fun e=>(e.1.1.1.2 e.1.1.1.1.1.1.2).joint e.1.2 e.2)
def slit (s t:Slot):z.soil p:=(z.land98 p s t).pick (fun e=>(e.1.1.1.2 e.1.1.1.1.1.1.2).slit e.1.2 e.2)
abbrev freejoint (s t:Slot):z.soil p:=z.plain s⊓ z.plain t
set_option maxHeartbeats 1950000 in
private lemma joints98 (s t:Slot):
 z.joint (p:=p) s t=z.joint t s∧ z.joint (p:=p) s t≤ z.plain s∧
 z.earth (p:=p)≤ z.joint s t∧ z.slit (p:=p) s t≤ z.plain s∧ z.ghost (p:=p) s≤ z.slit s t∧
 (z.SplitJoint s t p→ z.SplitJoint t s p∧ z.joint (p:=p) s t=z.earth⊔ (z.ghost s⊓ z.ghost t)):=by
 rw [plain_eq]
 obtain ⟨j,W,g⟩:=(z.jt98 p s t).ok
 have m:=(lp98 z p).sound g.1.1
 have v:=(cp98 z p).sound g.1.1.1
 have a:=g.1.2
 have b:=g.2
 have J:Rep j (z.joint (p:=p) s t) _:=r98 ((z.jt98 p s t).sound g)
 have R:Rep j (z.joint (p:=p) t s) _:=r98 (p98 (p98 m b) a)
 have S:Rep j (z.slit (p:=p) s t) _:=r98 ((z.jt98 p s t).sound g)
 have G:Rep j (z.ghost (p:=p) s) _:=r98 (p98 m a)
 have H:Rep j (z.ghost (p:=p) t) _:=r98 (p98 m b)
 have E:Rep j (z.earth (p:=p) (I:=z.L)) _:=r98 m
 have P:Rep j (z.earth⊔ z.ghost (p:=p) s) _:=r98 (p98 (p98 m E) G)
 have i:Tr j (z.joint s t≤ z.earth⊔ z.ghost (p:=p) s) _:=w98 (p98 (p98 m J) P)
 have k:Tr j (z.earth (p:=p)≤ z.joint s t) _:=w98 (p98 (p98 m E) J)
 have d:Tr j (z.slit s t≤ z.earth⊔ z.ghost (p:=p) s) _:=w98 (p98 (p98 m S) P)
 have e:Tr j (z.ghost (p:=p) s≤ z.slit s t) _:=w98 (p98 (p98 m G) S)
 have X:Tr j (z.SplitJoint s t p) _:=w98 (p98 (p98 v a) b)
 have Y:Tr j (z.SplitJoint t s p) _:=w98 (p98 (p98 v b) a)
 have I:Rep j (z.ghost (p:=p) s⊓ z.ghost t) _:=r98 (p98 (p98 m G) H)
 have F:Rep j (z.earth⊔ (z.ghost (p:=p) s⊓ z.ghost t)) _:=r98 (p98 (p98 m E) I)
 have r i:=Atlas.knot98 ((W i).1.1.1.2 (W i).1.1.1.1.1.1.2) (W i).1.1.2 (W i).1.2 (W i).2
 exact ⟨(J.eq_iff R).mpr (Filter.Eventually.of_forall fun i=>(r i).1),
  i.mpr (Filter.Eventually.of_forall fun i=>(r i).2.1),
  k.mpr (Filter.Eventually.of_forall fun i=>(r i).2.2.1),
  d.mpr (Filter.Eventually.of_forall fun i=>(r i).2.2.2.1),
  e.mpr (Filter.Eventually.of_forall fun i=>(r i).2.2.2.2.1),fun h=>
  ⟨Y.mpr ((X.mp h).mono fun _ u c=>Fork.symm (u c)),
   (J.eq_iff F).mpr ((X.mp h).mono fun n u=>(r n).2.2.2.2.2 u)⟩⟩
lemma joint_swap (s t):z.joint (p:=p) s t=z.joint t s:=(z.joints98 (p:=p) s t).1
lemma freejoint_swap (s t):z.freejoint (p:=p) s t=z.freejoint t s:=inf_comm _ _
lemma joint_le (s t):z.joint (p:=p) s t≤ z.freejoint s t:=
 le_inf (z.joints98 s t).2.1 ((z.joint_swap s t).le.trans (z.joints98 t s).2.1)
lemma joint_plain (s t):z.joint (p:=p) s t≤ z.plain s:=(z.joints98 s t).2.1
lemma earth_joint (s t):z.earth (p:=p)≤ z.joint s t:=(z.joints98 s t).2.2.1
lemma slit_le (s t):z.slit (p:=p) s t≤ z.plain s:=(z.joints98 s t).2.2.2.1
lemma ghost_slit (s t):z.ghost (p:=p) s≤ z.slit s t:=(z.joints98 s t).2.2.2.2.1
variable {z} {s t:Slot}
lemma Pairing.split {k} (h:z.Pairing s t p k):z.SplitJoint s t p:=by
 obtain ⟨j,W,g⟩:=(lc98 z p s t k).ok
 have e:Tr j (z.LensMatch s t p k) _:=w98 ((lc98 z p s t k).sound g)
 have d:Tr j (z.SplitJoint s t p) _:=w98 (p98 (p98 ((cp98 z p).sound g.1.1.1) g.1.1.2) g.1.2)
 exact d.mpr ((e.mp h.fit).mono fun _ k=>Atlas.LensMatch.split _ k)
namespace SplitJoint
variable (h:z.SplitJoint s t p)
include h
lemma swap:z.SplitJoint t s p:=((z.joints98 s t).2.2.2.2.2 h).1
lemma joint_eq:z.joint (p:=p) s t=z.earth⊔ (z.ghost s⊓ z.ghost t):=((z.joints98 s t).2.2.2.2.2 h).2
lemma ghost_joint (u:z.Wind p):
  z.ghost s⊓ z.ghost t≤ (Params.Wind.blow u (z.joint s t)):=by
 rw [h.joint_eq,Wind.sup,Wind.inf,z.ghost_wind,z.ghost_wind]
 exact le_sup_right
lemma joint_roof (u:z.Wind p):
  z.joint s t≤ (Params.Wind.blow u (z.joint s t))⊔ z.earth:=
 le_trans (le_of_eq h.joint_eq)
  (sup_le le_sup_right ((h.ghost_joint u).trans le_sup_left))
set_option synthInstance.maxSize 2048 in
lemma sends_joint {r:z.Pen p} (m:r.Sends z.earth z.earth):
  r.Sends (z.joint s t) (z.joint s t):=by
 rw [h.joint_eq]
 exact (m.to le_sup_left).sup ((((z.ghost_sends r s).on inf_le_left).inf
  ((z.ghost_sends r t).on inf_le_right)).to le_sup_right)
set_option synthInstance.maxSize 2048 in
lemma joint_mono {a b} (l:a≤ s) (m:b≤ t) (g:z.SplitJoint a b p):
  z.joint (p:=p) s t≤ z.joint a b:=by
 rw [h.joint_eq,g.joint_eq]
 exact sup_le_sup le_rfl (inf_le_inf (z.ghost_mono l) (z.ghost_mono m))
end SplitJoint
end Params
end OAI.NumberTheory.RankCircuits.Square
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
open NumberField
variable {K:Type} [Field K] [NumberField K] {p:Nat.Primes}
 {v:FinEmb K p} {J:ℤ} (P:WPrism v J)
set_option synthInstance.maxSize 2048 in
lemma gap_lanes (I:Type) [Finite I] (X Y:P.Lattice):
  P.gap (lanes I X) (lanes I Y)= Nat.card I* P.gap X Y:=by
 rw [gap,gap,P.len_lanes,P.len_lanes,mul_sub]
namespace Atlas
variable {fld:StationField} {q:Nat.Primes} {n:ℕ} {b:ℝ} (A:Atlas fld q n b)
 (I:Type) [Finite I] [Nonempty I] (s:Stamp) (a:Gauge)
private lemma linkroom98:
 Link (A.berth (I:=I) s ⟨0,0⟩) (A.berth s a):=by
 intro c
 simp only [berth,Cabin.berth_zero]
 exact ((c.room s).link a).lanes _
private lemma linkgust98 (d:A.Chip→ℕ):
 Link ((A.gust d).pen.send (A.berth (I:=I) s a)) (A.berth s a):=by
 intro c
 simp only [send_apply,wind_apply,gust,berth,lanes_shift]
 exact (((c.room s).fee_U.of_link ((c.room s).link a)).pow _).1.lanes _
set_option maxHeartbeats 420000 in
private lemma costgust98 (d:A.Chip→ℕ) (c:A.Chip):
 let X:=(A.gust d).pen.send (A.berth (I:=I) s a)
 let Y:=A.berth s a (I:=I)
 let B:=(Module.finrank ℚ fld.K:ℝ)*(Nat.card I:ℝ)*n*n
 len X Y c/c.cell.b/B- len Y X c/c.cell.b/B= (↑(d c)*c.P.μ/c.cell.b/n)*(↑(c.room s).m/n):=by
 dsimp only
 letI:=Fintype.ofFinite I
 rw [←sub_div,←sub_div,Atlas.len,Atlas.len,←gap]
 simp only [Atlas.send_apply,Atlas.pull_apply,Atlas.wind_apply,Atlas.mul_apply,Atlas.gust,lanes_le,lanes_inj,lanes_shift,lanes_unshift,len_lanes,Atlas.ghost,Atlas.berth,Cabin.berth_zero,gap_lanes]
 rw [(((c.room s).fee_U.of_link ((c.room s).link a)).pow _).2]
 have hd:(Module.finrank ℚ fld.K:ℝ)≠ 0:=by exact_mod_cast Module.finrank_pos.ne'
 have hI:(Nat.card I:ℝ)≠0:=by exact_mod_cast (Nat.card_pos (α:=I)).ne'
 field_simp
set_option maxHeartbeats 420000 in
private lemma costballast98 (e:ℤ) (c:A.Chip):
 let X:=(A.ballast e).pen.send (A.berth (I:=I) s a)
 let Y:=A.berth s a (I:=I)
 let B:=(Module.finrank ℚ fld.K:ℝ)*(Nat.card I:ℝ)*n*n
 len X Y c/c.cell.b/B- len Y X c/c.cell.b/B= (↑e*Real.log q.val/n)*(↑(c.room s).m/n)/c.freq s:=by
 dsimp only
 letI:=Fintype.ofFinite I
 rw [←sub_div,←sub_div,Atlas.len,Atlas.len,←gap]
 simp only [Atlas.send_apply,Atlas.pull_apply,Atlas.wind_apply,Atlas.mul_apply,Atlas.ballast,lanes_le,lanes_inj,lanes_shift,lanes_unshift,len_lanes,Atlas.ghost,Atlas.berth,Cabin.berth_zero,gap_lanes]
 rw [(((c.room s).fee_P.of_link ((c.room s).link a)).zpow _).2,zpow_neg,
  Atlas.Chip.freq,rho]
 have hd:(Module.finrank ℚ fld.K:ℝ)≠ 0:=by exact_mod_cast Module.finrank_pos.ne'
 have hI:(Nat.card I:ℝ)≠0:=by exact_mod_cast (Nat.card_pos (α:=I)).ne'
 field_simp
set_option maxHeartbeats 420000 in
private lemma costsep98  (c:A.Chip):
 let X:=A.berth (I:=I) s ⟨0,0⟩
 let Y:=A.berth s ⟨1,0⟩ (I:=I)
 let B:=(Module.finrank ℚ fld.K:ℝ)*(Nat.card I:ℝ)*n*n
 len X Y c/c.cell.b/B- len Y X c/c.cell.b/B= diffLog fld.K q/ 2* (↑(c.room s).m/n)^2/ c.freq s:=by
 dsimp only
 letI:=Fintype.ofFinite I
 rw [←sub_div,←sub_div,Atlas.len,Atlas.len,←gap]
 simp only [Atlas.send_apply,Atlas.pull_apply,Atlas.wind_apply,Atlas.mul_apply,lanes_le,lanes_inj,lanes_shift,lanes_unshift,len_lanes,Atlas.ghost,Atlas.berth,Cabin.berth_zero,gap_lanes]
 have h:c.P.gap ((c.room s).rack 0) ((c.room s).rack 1)= _:=c.P.gap_sep _ _
 rw [h,zpow_neg,Atlas.Chip.freq,rho]
 have hd:(Module.finrank ℚ fld.K:ℝ)≠ 0:=by exact_mod_cast Module.finrank_pos.ne'
 have hI:(Nat.card I:ℝ)≠0:=by exact_mod_cast (Nat.card_pos (α:=I)).ne'
 field_simp
end Atlas
namespace Params
open NSA.Pin21 NSA.Transfer NSA.Transfer.Prog NSA.ShelfModel Filter
variable [PrismAPI] (z:Params) {p:HPrime}
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1300000 in
lemma link_room (s a):z.Link (z.plain (p:=p) s) (z.berth s a):=by
 obtain ⟨j,W,g⟩:=(extend (gs98 z p s) a constV).ok
 have v:=g.1.1
 have t:=v.1
 have l:=v.2
 have m:=(lp98 z p).sound v
 have u:=(cp98 z p).sound t
 have S:=g.1.2
 have X:Rep j (z.plain (p:=p) s) _:=r98 (p98 (p98 m S) (rep_std j (⟨0,0⟩:Gauge)))
 have Y:Rep j (z.berth (p:=p) s a) _:=r98 (p98 (p98 m S) g.2)
 obtain ⟨w,U,hU⟩:=l.exists_rep (Classical.ofNonempty:z.L)
 have a₁:Tr w.stage (z.Link (z.plain (p:=p) s) (z.berth (p:=p) s a)) _:=w98 ((p98 (p98 m X) Y).reidx w)
 apply a₁.mpr
 filter_upwards [(rep_finite (l.reidx w)).mp z.finite.out] with i fin
 letI:Nonempty (W (w i)).1.1.2:=⟨U i⟩
 exact Atlas.linkroom98 _ _ _ _
lemma link_berth (s a b):z.Link (z.berth (p:=p) s a) (z.berth s b):=
 (z.link_room s a).symm.trans (z.link_room s b)
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1300000 in
lemma link_gust (s a) (d:z.Pulse p):
  z.Link ((Params.Wind.blow (z.gust d) (z.berth s a))) (z.berth s a):=by
 obtain ⟨j,W,g⟩:=(extend (extend (gs98 z p s) a constV) d
  (a:=fun t=>(t.1.1.1.2 t.1.1.1.1.1.1.2).Chip→ℕ)
  ⟨fun g=>rep_arr (t98 ((cp98 z p).sound g.1.1.1)) (rep_std _ ℕ)⟩).ok
 have v:=g.1.1.1
 have t:=v.1
 have l:=v.2
 have m:=(lp98 z p).sound v
 have u:=(cp98 z p).sound t
 have S:=g.1.1.2
 have Y:Rep j (z.berth (p:=p) s a) _:=r98 (p98 (p98 m S) g.1.2)
 have h:Rep j (z.gust (p:=p) d) _:=r98 (p98 u g.2)
 have X:Rep j (Wind.blow (z.gust (p:=p) d) (z.berth (p:=p) s a)) _:=r98 (p98 (p98 (p98 m l) (r98 (p98 m h))) Y)
 obtain ⟨w,U,hU⟩:=l.exists_rep (Classical.ofNonempty:z.L)
 have a₁:Tr w.stage (z.Link (Wind.blow (z.gust (p:=p) d) (z.berth (p:=p) s a)) (z.berth (p:=p) s a)) _:=w98 ((p98 (p98 m X) Y).reidx w)
 apply a₁.mpr
 filter_upwards [(rep_finite (l.reidx w)).mp z.finite.out] with i fin
 letI:Nonempty (W (w i)).1.1.1.2:=⟨U i⟩
 exact Atlas.linkgust98 _ _ _ _ _
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1300000 in
lemma delta_gust (s a) (d:z.Pulse p) (c):
  z.delta ((Params.Wind.blow (z.gust d) (z.berth s a))) (z.berth s a) c=
    c.height (d c)* z.runs (c.panes s):=by
 obtain ⟨j,W,g⟩:=(extend (extend (gs98 z p s) a constV) d
  (a:=fun t=>(t.1.1.1.2 t.1.1.1.1.1.1.2).Chip→ℕ)
  ⟨fun g=>rep_arr (t98 ((cp98 z p).sound g.1.1.1)) (rep_std _ ℕ)⟩).ok
 have v:=g.1.1.1
 have t:=v.1
 have l:=v.2
 have m:=(lp98 z p).sound v
 have u:=(cp98 z p).sound t
 have S:=g.1.1.2
 have Y:Rep j (z.berth (p:=p) s a) _:=r98 (p98 (p98 m S) g.1.2)
 have h:Rep j (z.gust (p:=p) d) _:=r98 (p98 u g.2)
 have X:Rep j (Wind.blow (z.gust (p:=p) d) (z.berth (p:=p) s a)) _:=r98 (p98 (p98 (p98 m l) (r98 (p98 m h))) Y)
 have N:=phnat (α:=ℝ) t.1.1.2
 have dg:=Lift.rep_map (fun a:StationField=>(Module.finrank ℚ a.K:ℝ)) t.1.1.1.1.2
 have A:=pm (pm (pm dg (phnat (α:=ℝ) (rep_hcard l))) N) N
 have H:Rep j (z.chip p) _:=t98 u
 obtain ⟨r,C,o⟩:=H.exists_rep c
 obtain ⟨w,U,hU⟩:=(l.reidx r).exists_rep (Classical.ofNonempty:z.L)
 have f:Rep r.stage c.freq _:=r98 (p98 (u.reidx r) o)
 have p₁:Rep r.stage (c.panes s) _:=r98 (p98 (p98 (u.reidx r) o) (S.reidx r))
 have R:=pd (phnat (α:=ℝ) p₁) (N.reidx r)
 have E:Rep r.stage (val98 (Wind.blow (z.gust (p:=p) d) (z.berth (p:=p) s a)) (z.berth (p:=p) s a) c) _:=r98 (p98 ((p98 (p98 m X) Y).reidx r) o)
 have F:Rep r.stage (val98 (z.berth (p:=p) s a) (Wind.blow (z.gust (p:=p) d) (z.berth (p:=p) s a)) c) _:=r98 (p98 ((p98 (p98 m Y) X).reidx r) o)
 have D:=ps (pd (pd E f) (A.reidx r)) (pd (pd F f) (A.reidx r))
 have i:Rep r.stage c.tick _:=r98 (p98 (u.reidx r) o)
 have T:=phnat (α:=ℝ) (rep_ieval (H.reidx r) (rep_std _ ℕ) (g.2.reidx r) o)
 have Z:=pm (pd (pd (pm T i) f) (N.reidx r)) R
 apply ((D.reidx w).eq_iff (Z.reidx w)).mpr
 filter_upwards [(rep_finite ((l.reidx r).reidx w)).mp z.finite.out] with i fin
 letI:Nonempty (W (r (w i))).1.1.1.2:=⟨U i⟩
 exact Atlas.costgust98 _ _ _ _ _ (C (w i))
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1300000 in
lemma delta_ballast (s a e) (c:z.Cell p):
  z.delta ((Params.Wind.blow (z.ballast e) (z.berth s a))) (z.berth s a) c=
   z.fare p e* z.runs (c.panes s)/ c.pitch s:=by
 obtain ⟨j,W,g⟩:=(extend (extend (gs98 z p s) a constV) e constV).ok
 have v:=g.1.1.1
 have t:=v.1
 have l:=v.2
 have m:=(lp98 z p).sound v
 have u:=(cp98 z p).sound t
 have S:=g.1.1.2
 have Y:Rep j (z.berth (p:=p) s a) _:=r98 (p98 (p98 m S) g.1.2)
 have h:Rep j (z.ballast (p:=p) e) _:=r98 (p98 u g.2)
 have X:Rep j (Wind.blow (z.ballast (p:=p) e) (z.berth (p:=p) s a)) _:=r98 (p98 (p98 (p98 m l) (r98 (p98 m h))) Y)
 have N:=phnat (α:=ℝ) t.1.1.2
 have dg:=Lift.rep_map (fun a:StationField=>(Module.finrank ℚ a.K:ℝ)) t.1.1.1.1.2
 have A:=pm (pm (pm dg (phnat (α:=ℝ) (rep_hcard l))) N) N
 have H:Rep j (z.chip p) _:=t98 u
 obtain ⟨r,C,o⟩:=H.exists_rep c
 obtain ⟨w,U,hU⟩:=(l.reidx r).exists_rep (Classical.ofNonempty:z.L)
 have f:Rep r.stage c.freq _:=r98 (p98 (u.reidx r) o)
 have p₁:Rep r.stage (c.panes s) _:=r98 (p98 (p98 (u.reidx r) o) (S.reidx r))
 have R:=pd (phnat (α:=ℝ) p₁) (N.reidx r)
 have E:Rep r.stage (val98 (Wind.blow (z.ballast (p:=p) e) (z.berth (p:=p) s a)) (z.berth (p:=p) s a) c) _:=r98 (p98 ((p98 (p98 m X) Y).reidx r) o)
 have F:Rep r.stage (val98 (z.berth (p:=p) s a) (Wind.blow (z.ballast (p:=p) e) (z.berth (p:=p) s a)) c) _:=r98 (p98 ((p98 (p98 m Y) X).reidx r) o)
 have D:=ps (pd (pd E f) (A.reidx r)) (pd (pd F f) (A.reidx r))
 have q:Rep r.stage (c.pitch s) _:=r98 (p98 (p98 (u.reidx r) o) (S.reidx r))
 have L:=Lift.rep_map Real.log (phnat (α:=ℝ) (Lift.rep_map (fun p:Nat.Primes=>p.val) t.1.1.1.2))
 have T:=pd (pm (phint (α:=ℝ) g.2) L) N
 have Z:=pd (pm (T.reidx r) R) q
 apply ((D.reidx w).eq_iff (Z.reidx w)).mpr
 filter_upwards [(rep_finite ((l.reidx r).reidx w)).mp z.finite.out] with i fin
 letI:Nonempty (W (r (w i))).1.1.1.2:=⟨U i⟩
 exact Atlas.costballast98 _ _ _ _ _ (C (w i))
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1300000 in
lemma delta_sep (s) (c:z.Cell p):
  z.delta (z.plain s) (z.berth s .sep) c=
   z.k.diff p/ 2* z.runs (c.panes s)^ 2/ c.pitch s:=by
 obtain ⟨j,W,g⟩:=(gs98 z p s).ok
 have v:=g.1
 have t:=v.1
 have l:=v.2
 have m:=(lp98 z p).sound v
 have u:=(cp98 z p).sound t
 have S:=g.2
 have X:Rep j (z.plain (p:=p) s) _:=r98 (p98 (p98 m S) (rep_std j (⟨0,0⟩:Gauge)))
 have Y:Rep j (z.berth (p:=p) s .sep) _:=r98 (p98 (p98 m S) (rep_std j (⟨1,0⟩:Gauge)))
 have N:=phnat (α:=ℝ) t.1.1.2
 have dg:=Lift.rep_map (fun a:StationField=>(Module.finrank ℚ a.K:ℝ)) t.1.1.1.1.2
 have A:=pm (pm (pm dg (phnat (α:=ℝ) (rep_hcard l))) N) N
 have H:Rep j (z.chip p) _:=t98 u
 obtain ⟨r,C,o⟩:=H.exists_rep c
 obtain ⟨w,U,hU⟩:=(l.reidx r).exists_rep (Classical.ofNonempty:z.L)
 have f:Rep r.stage c.freq _:=r98 (p98 (u.reidx r) o)
 have p₁:Rep r.stage (c.panes s) _:=r98 (p98 (p98 (u.reidx r) o) (S.reidx r))
 have R:=pd (phnat (α:=ℝ) p₁) (N.reidx r)
 have E:Rep r.stage (val98 (z.plain (p:=p) s) (z.berth (p:=p) s .sep) c) _:=r98 (p98 ((p98 (p98 m X) Y).reidx r) o)
 have F:Rep r.stage (val98 (z.berth (p:=p) s .sep) (z.plain (p:=p) s) c) _:=r98 (p98 ((p98 (p98 m Y) X).reidx r) o)
 have D:=ps (pd (pd E f) (A.reidx r)) (pd (pd F f) (A.reidx r))
 have q:Rep r.stage (c.pitch s) _:=r98 (p98 (p98 (u.reidx r) o) (S.reidx r))
 have d:Rep j (z.k.diff p) _:=r98 (p98 (p98 models_empty t.1.1.1.1.2) t.1.1.1.2)
 have Z:=pd (pm (pd (d.reidx r) (rep_std _ (2:ℝ))) (pnp 2 R)) q
 apply ((D.reidx w).eq_iff (Z.reidx w)).mpr
 filter_upwards [(rep_finite ((l.reidx r).reidx w)).mp z.finite.out] with i fin
 letI:Nonempty (W (r (w i))).1.2:=⟨U i⟩
 exact Atlas.costsep98 _ _ _ (C (w i))
end Params
end OAI.NumberTheory.RankCircuits.Square
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- Transfer terms adapted from Yao Xu, cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA ScaleSeq Growth Square HX HX.Obj Igneous Freeze Assembly Pas VF Prism
open Matrix NSA.Transfer NSA.Transfer.Prog in
set_option maxHeartbeats 1350000 in
private lemma one81 {S:NSA.Obj.{0}} [qi1:HIdx S]:
  zMask (iconst S (std true))= (1:zMat S):=by
 obtain ⟨u,X,hX⟩:=(rep_std .first Type).exists_rep S
 obtain ⟨v,F,hF⟩:=(rep_FintObj hX).exists_rep (@idxFin S qi1)
 obtain ⟨w,D,hD⟩:=(rep_DecEqObj (hX.reidx v)).exists_rep (@idxDec S qi1)
 have hx:=(hX.reidx v).reidx w
 have hf:=hF.reidx w
 have hc:=rep_iconst hx (rep_std w.stage Bool) (rep_std w.stage true)
 let A:=fun i=> X (v (w i))
 let B:=fun i=> letI:DecidableEq (A i):=D i; (1:Matrix (A i) (A i) ℤ)
 have hl:Rep w.stage (zMask (iconst S (std true)))
   (fun i=> letI:DecidableEq (A i):=D i
     diagonal fun _:A i=> if true= true then (1:ℤ) else 0):=by
  unfold zMask
  exact rep_read _ _ _ _ _ _ _
   (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
    (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty hx) hc) hf) hD)
 have hr:Rep w.stage (1:zMat S) B:=
  rep_read _ _ _ _ _ _ _
   (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
    (models_push _ _ _ _ _ _ _ models_empty hx) hf) hD)
 exact (hl.eq_iff hr).mpr (Filter.Eventually.of_forall fun _=> by rfl)
open NSA.Pin21 in
set_option maxHeartbeats 950000 in
private lemma neg81 {S:NSA.Obj.{0}} (c:Swatch S) (i:S)
  (h:toggle c i= std true): ¬c i= std true:=by
 revert h
 refine (ask (ad (ad (ad start S) c) i) _).use ?_
 rintro ⟨⟨⟨_,S⟩,c⟩,i⟩
 change (!(c i))= true→ ¬ c i= true
 cases c i<;> simp
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1200000 in
lemma HX.Obj.Flag.Via.tiny_nd {G:Scale} {κC:HX.Sig G} {C:HX G κC} {V:C.Obj} {X:V.Flag}
  (u:V.Aut) {e:(NSA.fixed ℝ)} {me:G.Mod e} (tiny:OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (e) (1)) (box:X.box 2)
  (h:X.Via u.hom (X.shift e me)):OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) ((u• X).nd X) (1):=by
 rw [Flag.smul_eq]
 have nn:0≤ (u.move X).over X:=over_nonneg ..
 have nd:OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) ((u.move X).nd₁ X) (1):=by
  have eq:X.over (u.move X)= (u.move X).over X:=by
   rw [over_eq,over_eq,sup_comm,u.tr_move]
  rw [nd₁_eq,d₁,eq]
  have le:u.move X≤ X.shift e me:=by
   intro t; rw [Iso.cut_move]; exact h t
  have d:G.Tiny (e- (G.res e).val):=Scale.res_approx me
  have t:Much 2 (G.res e).val 1:=by
   have j:Much 2 (-(e- (G.res e).val)) 1:=fun q=> d.neg q.weaken
   have y:=tiny.add j
   rw [show e+ -(e- (G.res e).val)= (G.res e).val by ring] at y
   exact y
  have r:Much 2 |G.res e| 1:=by
   rintro ⟨n,i⟩
   rw [abs_abs] at i
   have y:=Scale.R.val_le.mpr i
   simp only [Scale.R.val_mul,Scale.R.val_pow,Scale.R.val_abs,Scale.R.val_one,
    Scale.R.val_ofNat] at y
   exact t ⟨n,y⟩
  have b:=(over_le_of_le_shift le).trans (mul_le_mul (max_le (le_abs_self _) (abs_nonneg _))
   V.dim_le_volumeUnit V.dim_nonneg (abs_nonneg _))
  apply Grow.trans_much _ (r.add r)
  apply Grow.of_abs_le
  rw [abs_of_nonneg (div_nonneg (add_nonneg nn nn) V.volumeUnit_pos.le),
   abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)),div_le_iff₀ V.volumeUnit_pos,add_mul]
  exact add_le_add b b
 have md:G.Mod 2:=by simpa only [one_add_one_eq_two] using G.mod_one.add G.mod_one
 have j:=Flag.box.nd_sq (box.move u) box md md
 rw [Scale.res_ofNat] at j
 intro a
 have m:=a.pow 2
 rw [one_pow] at m
 apply nd
 apply Grow.trans m
 have b:=Grow.add (g:=(2:G.R)) (Grow.refl ((u.move X).nd₁ X)) (Grow.refl _)
 refine Grow.trans (Grow.of_abs_le ?_) (b.add b)
 rw [abs_of_nonneg (sq_nonneg _)]
 exact j.trans ((le_of_eq (by ring)).trans (le_abs_self _))
variable {z:Archive} {s:Slot} {p:HPrime} {m:(NSA.fixed ℕ)} {D:Rotor z.Spect m} {t:(NSA.fixed ℝ)}
namespace Ink.Shot
variable (h:Shot z s p)
include h
variable (v:D.Valid t) (w:D.Sized)
include v w
set_option synthInstance.maxSize 2048 in
def decoder:((Film z s p)).Aut:=
 ⟨_,(h.seated (v.decode_encode w)).1⟩
set_option synthInstance.maxSize 2048 in
lemma decoded:
  h.decoder v w• (lens z s p) (D.plain z s)= (lens z s p) (D.sorted z s (natural _)):=by
 rw [h.plain v w, ← mul_smul]
 apply Flag.Via.fixed
 rw [Iso.hom_mul,h.sorted v]
 change Flag.Via _ (h.deck.helm.seat D.decode* h.deck.helm.seat D.encode) _
 rw [← h.deck.covers.mul trivial trivial,v.decode_encode w]
 apply Flag.Via.plus ((h.ramp (z.hitch_ok _ _)).resize _ _)
 apply h.deck.covers.stripe_order (v.ink _) (v.ink _)
 intro i j ne
 rw [HMatrix.smul_apply,← one81] at ne
 have t:=fits_mask (c:=iconst z.Spect (std true)) (f:=iid z.Spect) (g:=iid z.Spect) (fun _ _=> rfl)
 have e:=t i j (right_ne_zero_of_mul ne)
 simp only [iid_apply] at e
 rw [e]
variable (T:Torch z) {r:Shift z.Spect}
variable (per:D.Periodic p r)
include per
set_option synthInstance.maxSize 2048 in
lemma curtain {e:(NSA.fixed ℝ)} (he: ∀ i j,
  hval (D.index i)≤ hval (D.index j)+ p.nat* depth z s p→
  D.paint (natural _) j- D.paint (natural _) i≤ e)
  (me:z.main.G.Mod e):
  ((lens z s p) (D.sorted z s (natural _))).Via
   (h.decoder v w* h.deck.gun T r* h.code v w).hom
   (((lens z s p) (D.sorted z s (natural _))).shift e me):=by
 have gun:=((T.rock_cooled h.deck.test r).unitLocal T h.deck.test).1
 have lx:=(z.hitch_ok p D.decode).mul gun
 have en:=z.hitch_ok p D.encode
 have ok:=lx.mul en
 rw [h.sorted v,Flag.plus_comm,← Flag.shift_add,Iso.hom_mul,Iso.hom_mul,h.deck.gun_hom]
 change Flag.Via _ ((h.deck.spin _* h.deck.spin _)* h.deck.spin _) _
 rw [← h.deck.spin_mul (z.hitch_ok _ _) gun, ← h.deck.spin_mul lx en]
 refine Flag.Via.plus ?_ ((h.ramp ok).resize _ _)
 intro x
 rw [Flag.cut_shift]
 apply h.deck.covers.curtain (v.ink _) (v.ink _)
 unfold Board.mask
 rw [h.deck.seat_eq,h.deck.seat_eq,← h.deck.spin_mul ok (z.hitch_ok _ _)]
 rw [← h.deck.spin_mul (z.hitch_ok _ _) (ok.mul (z.hitch_ok _ _)), ← h.deck.spin_zero]
 apply Deck.spin_clip h.kill
  ((z.hitch_ok _ _).mul (ok.mul (z.hitch_ok _ _))) .zero
 refine Rotor.blackout_local v w per T gun _ ?_
 intro i j a b
 have u:=lt_of_not_ge (fun r=> neg81 _ _ a ((patch_eq _ _ _).mpr r))
 have l:=(patch_eq _ _ _).mp b
 by_contra! hh
 linarith [he i j hh.le]
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1200000 in
lemma blackout (large:OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (p.num* depth z s p) (m* D.θ)):
   OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) ((h.deck.gun T r• (lens z s p) (D.plain z s)).nd ((lens z s p) (D.plain z s))) (1):=by
 let e:(NSA.fixed ℝ):=(((p.nat* depth z s p:(NSA.fixed ℕ)):(NSA.fixed ℝ))/ m+ 1/ comb)/ D.θ
 have tiny:OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (e) (1):=by
   unfold e
   rw [hnatCast_mul]
   unfold HPrime.num at large
   have cm:(comb:(NSA.fixed ℝ))= Q 400000:=rfl
   have mp:(0:(NSA.fixed ℝ))< m:=lt_of_lt_of_le (by rw [cm]; exact Q_pos _) v.comb_le
   have t:Much 2 (((p.nat:NSA.fixed ℝ)* (depth z s p:(NSA.fixed ℝ)))/ m/ D.θ) 1:=by
    rintro ⟨n,hg⟩
    rw [show ∀ a b c:NSA.fixed ℝ,a/b/c=a/(b*c) from fun _ _ _=> by simp only [div_eq_mul_inv,mul_inv_rev]; ac_rfl] at hg
    apply large
    refine ⟨n,?_⟩
    rw [abs_one,abs_div,← mul_div_assoc,le_div_iff₀ (abs_pos.mpr (mul_pos mp v.pos).ne'),one_mul] at hg
    exact hg
   rw [add_div]
   apply t.add
   rw [cm,one_div,div_eq_mul_inv,mul_comm,← div_eq_mul_inv]
   rintro ⟨n,hy⟩
   apply Q_gap (by decide:100000< 400000)
   rw [abs_one,abs_div,← mul_div_assoc,le_div_iff₀ (abs_pos.mpr (Q_pos _).ne'),one_mul] at hy
   refine Grow.trans (Grow.weaken (show Grow 2 (Q 400000) D.θ⁻¹ from ⟨n,hy⟩)) ?_
   apply Grow.trans _ (Grow.scale_self _)
   apply Grow.of_abs_le
   rw [abs_of_pos (inv_pos.mpr v.pos),abs_of_pos (scale_pos _)]
   exact v.θ_inv.trans ((le_abs_self _).trans (le_max_right ..))
 rw [← (h.decoder v w).nd_move, ← Flag.smul_eq, ← Flag.smul_eq,h.decoded v w,
   h.plain v w, ← mul_smul, ← mul_smul]
 apply Flag.Via.tiny_nd _ (me:=(Much.grow tiny).weaken) tiny
 · rw [h.lens_eq]
   exact ((v.sorted_box h.live _).mono (by linarith [v.a])).map _
 · refine h.curtain v w T per (fun i j l=> ?_) _
   exact v.paint_budget _ j i (by rwa [D.pos_natural])
end Ink.Shot
end OAI.NumberTheory.RankCircuits
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA ScaleSeq Growth Square HX HX.Obj Igneous Freeze Assembly Pas VF Prism
namespace Ink
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {V:C.Obj} (u:V.Aut)
set_option synthInstance.maxSize 2048 in
lemma nd_act (X Y:V.Flag):(u• X).nd (u• Y)= X.nd Y:=u.nd_move ..
set_option synthInstance.maxSize 2048 in
lemma act_add (X Y:V.Flag):u• (X+ Y)= u• X+ u• Y:=u.move_add ..
set_option synthInstance.maxSize 2048 in
lemma act_scale (X:V.Flag) (a m):
 u• X.scale a m= (u• X).scale a m:=u.move_scale ..
end Ink
variable {z:Archive} {s:Slot} {p:HPrime} {m:(NSA.fixed ℕ)} {D:Rotor z.Spect m} {t:(NSA.fixed ℝ)}
namespace Ink.Shot
variable (h:Shot z s p)
include h
variable (T:Torch z)
set_option synthInstance.maxSize 2048 in
def grip (k r:Shift z.Spect):((Film z s p)).Aut:=
 (h.deck.yaw T k)⁻¹* h.deck.gun T r
set_option synthInstance.maxSize 2048 in
lemma grip_ramp (k r):h.grip T k r• (lens z s p (z.main.rampX s))= (lens z s p (z.main.rampX s)):=by
 have wind {u} (hu:Cooled p u):h.deck.wind T u• (lens z s p (z.main.rampX s))= (lens z s p (z.main.rampX s)):=by
  apply Flag.Via.fixed
  rw [h.deck.wind_hom T hu]
  exact h.ramp (hu.unitLocal T h.deck.test).1
 rw [grip,mul_smul,h.deck.gun_eq,h.deck.yaw_eq,
  wind (T.rock_cooled h.deck.test _),inv_smul_eq_iff,
  wind ((T.pivot_safe _).cooled h.deck.test)]
set_option synthInstance.maxSize 2048 in
lemma grip_stripe (k r) {f:Paint z.Spect} (pf:Printable z.main.G f):
  h.grip T k r• h.deck.helm.stripe f= h.deck.helm.stripe f:=by
 have wind {u} (hu:Cooled p u):
   h.deck.wind T u• h.deck.helm.stripe f= h.deck.helm.stripe f:=by
  apply h.deck.covers.stripe_fixed pf
  intro c
  refine h.deck.wind_harmonic T hu hu ?_
  intro i j ne σ
  have t:=fits_mask (c:=c) (f:=iid z.Spect) (g:=iid z.Spect) (fun _ _=> rfl)
  have e:=t i j ne
  simp only [iid_apply] at e
  rw [e]
 rw [grip,mul_smul,h.deck.gun_eq,h.deck.yaw_eq,
  wind (T.rock_cooled h.deck.test _),inv_smul_eq_iff,
  wind ((T.pivot_safe _).cooled h.deck.test)]
variable [PlaceAPI]
set_option synthInstance.maxSize 2048 in
structure Key (D:Rotor z.Spect m) (o:Orders z.Spect) (r:Shift z.Spect)
  (u:((Film z s p)).Aut):Prop where
 bump:OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) ((u• (lens z s p) (D.sorted z s o)).nd ((lens z s p) (D.gate T s))) (1)
 ramp:u• (lens z s p (z.main.rampX s))= (lens z s p (z.main.rampX s))
 stripe (f):Printable z.main.G f→ D.ordered o f→
  u• (lens z s p) ((z.helm s).stripe f)= (lens z s p) ((z.helm s).stripe f)
 lamp (F:Cab z) {q:HParam}:NS q→
  let X:=h.grip T D.k r• (lens z s p) (F.lamp s q)
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) ((u• X).nd X) (1)
end Ink.Shot
end OAI.NumberTheory.RankCircuits
end
end
end
section
-- SPDX-License-Identifier:Apache-2.0
-- openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
noncomputable section
namespace OAI.NumberTheory
namespace RankCircuits.Aero
open Transcendence.Tensor ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical
open Filter Topology Config NumberField
variable {S:Scene} {K L α β:Type} [Field K] [Field L]
open WireGeometry
lemma mix_dist {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {t:ℝ}
  (ht:t∈ Set.Icc 0 1) (x y:E):
  Between dist x y ((1-t)• x+ t• y) t:=by
 simp only [Between,dist_eq_norm,
  show x- ((1-t)• x+ t• y)=t• (x-y) by module,
  show (1-t)• x+ t• y- y=(1-t)• (x-y) by module,
  norm_smul,Real.norm_of_nonneg ht.1,Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
 exact ⟨trivial,trivial⟩
namespace Inner
local instance cabLaunchInst1263x1:(fun {t:Sort _} (_:t)=>t) (@Geo.geometry):= @Geo.geometry
abbrev Tower (S:Scene):=S.Site⊕ (S.Site× S.Site)
variable (d:Inner K L) {t:ℝ} (ht:t∈ Set.Icc 0 1)
include ht in
lemma exists_w (i:d.State S):
  ∃ w:Window (d.price i) t (Tower S), ∀ l r,
   Between w.q.d (w.inc l) (w.inc r) (.inr (l,r)) t:=by
 obtain ⟨U,q,h,b⟩:=Price.Geometry.insert_many (d.price i) Prod.fst Prod.snd _ (fun _=>ht)
 exact ⟨⟨U,q,Sum.inl,h,ht⟩,fun l r=>b (l,r)⟩
def window (i:d.State S):=(d.exists_w ht i).choose
def lane (i:d.State S) (l r:S.Site):Lane (d.window ht i):=
 ⟨l,r,.inr (l,r),(d.exists_w ht i).choose_spec l r⟩
lemma window_dist (i:d.State S) (x y:S.Site):
  (d.window ht i).q.d ((d.window ht i).inc x) ((d.window ht i).inc y)=i.price.dist x y:=
 Price.Extends.d (d.window ht i).extends_price x y
lemma core_path (p:d.Rep S) (x y:ℝ):
  ∀ᶠ i in p.f,(d.window ht i).Paths (S.core x) (S.core y) (S.core ((1-t)*x+t*y)):=by
 filter_upwards [exact_core p x y,exact_core p x ((1-t)*x+t*y),
  exact_core p ((1-t)*x+t*y) y] with i e a b
 rw [Window.Paths,Between,window_dist,window_dist,window_dist,e,a,b]
 exact mix_dist ht x y
def gap (l r m:S.Site) (i:d.State S):=
 (d.window ht i).q.d (.inr (l,r)) ((d.window ht i).inc m)
lemma gap_sq (l r m:S.Site) (i:d.State S):
  d.gap ht l r m i^ 2≤
   (1-t)*i.price.dist l m^ 2+ t*i.price.dist m r^ 2-
    t*(1-t)*i.price.dist l r^ 2:=by
 rw [← d.window_dist ht i,← d.window_dist ht i,← d.window_dist ht i]
 rw [(d.window ht i).q.d_comm _ ((d.window ht i).inc r)]
 exact Price.Geometry.cat _ ht (d.lane ht i l r).fits _
lemma gap_tendsto (p:d.Rep S) {l r m:S.Site} (h:Scene.Mix t l r m):
  Tendsto (d.gap ht l r m) p.f (𝓝 0):=by
 cases h
 rename_i a l r
 let x:=(1-t)• l+ t• r
 have e:(1-t)*dist l x^2+ t*dist x r^2- t*(1-t)*dist l r^2=0:=by
  rw [(mix_dist ht l r).1,(mix_dist ht l r).2]
  ring
 have h:=((((p.good.step (.apt a l x)).pow 2).const_mul (1-t)).add
  (((p.good.step (.apt a x r)).pow 2).const_mul t)).sub
  (((p.good.step (.apt a l r)).pow 2).const_mul (t*(1-t)))
 rw [e] at h
 have g:=h.sqrt
 rw [Real.sqrt_zero] at g
 exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds g
  (fun i=>(d.window ht i).q.d_nonneg ..)
  (fun i=>Real.le_sqrt_of_sq_le (d.gap_sq ht _ _ _ i))
end Inner
end Aero
end RankCircuits
namespace RankCircuits.Aero
open Transcendence.Tensor ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical
open Filter Topology Config NumberField
variable {S:Scene} {K L α β:Type} [Field K] [Field L]
def burden (b:Band) (M r s:ℝ):=
 s* (M* b.a+ b.b)+ r
def loss (b:Band) (M r s:ℝ):=
 2*s* Real.log (burden b M r s/ (s* (b.a+b.b)))
variable {M r s:ℝ} (b:Band)
lemma burden_pos (h:0≤ M) (hr:0≤ r) (hs:0< s):
  0< burden b M r s:=
 (add_pos_of_pos_of_nonneg) (mul_pos hs
  (add_pos_of_nonneg_of_pos (mul_nonneg h b.pos.le) b.pos')) hr
@[simp] lemma loss_zero:loss b M r 0=0:=by simp [loss]
lemma loss_unit:loss b M 0 s=
   2*s* Real.log ((M*b.a+b.b)/(b.a+b.b)):=by
 by_cases hs:s=0
 · simp [hs]
 rw [loss,burden,add_zero,mul_div_mul_left _ _ hs]
lemma loss_contact:
   Tendsto (loss b M r) (𝓝 0) (𝓝 0):=by
 by_cases hr:r=0
 · simp only [hr,show loss b M 0=_ from funext (fun _=>loss_unit b)]
   simpa using (continuous_id'.tendsto (0:ℝ) |>.const_mul 2).mul_const
    (Real.log ((M*b.a+b.b)/(b.a+b.b)))
 let c:=b.a+b.b
 have hc:c≠ 0:=(add_pos b.pos b.pos').ne'
 have f:Tendsto (burden b M r) (𝓝 0) (𝓝 r):=by
   simpa [burden] using (show Continuous (burden b M r) by unfold burden; fun_prop).tendsto 0
 have h:=(((continuous_id'.tendsto (0:ℝ)).mul ((f.log hr).sub_const (Real.log c))).sub
   (Real.continuous_mul_log.tendsto 0)).const_mul 2
 rw [zero_mul,zero_mul,sub_self,mul_zero] at h
 refine h.congr' ?_
 filter_upwards [f.eventually_ne hr] with x hx
 by_cases he:x=0
 · simp [he]
 rw [loss,Real.log_div hx (mul_ne_zero he hc),Real.log_mul he hc]
 unfold c; ring
lemma loss_id (h:0≤ M) (hr:0≤ r) (hs:0≤ s):
   2*s* Real.log (reach b)- 2*s* Real.log (2*s/ burden b M r s)
    = loss b M r s:=by
 rcases hs.eq_or_lt with e|e
 · simp [← e]
 rw [← mul_sub,← Real.log_div (reach_pos b).ne' (div_pos (mul_pos zero_lt_two e)
    (burden_pos b h hr e)).ne',reach,loss]
 congr 2
 field_simp
end Aero
end RankCircuits
namespace RankCircuits.Bose
open Chip ExtendedRiemannHypothesis
open scoped Classical RealInnerProductSpace
variable {E:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
def linear (p:Pair E) (k:E) (a:ℝ):= ⟪p.site,k⟫ + p.score*a
def excess (r:Pair E) (F:Finset (Pair E)) (k:E) (a:ℝ):=
 (insert r F).sup' (by simp) fun p=>linear p k a- linear r k a
def gain (r:Pair E) (F:Finset (Pair E)) (k:E):=excess r F k 1
lemma gain_eq (r:Pair E) (F:Finset (Pair E)) (k:E):
  gain r F k=((insert r F).sup' (by simp) fun p=>p.profile k)- r.profile k:=by
 rw [Finset.apply_sup'_eq_sup'_comp _ (· - r.profile k)
  (fun x y=>(show Monotone (· - r.profile k) from fun _ _ h=>sub_le_sub h le_rfl).map_sup x y)]
 simp [gain,excess,linear,Pair.profile,add_comm]
variable {r p:Pair E} {F:Finset (Pair E)}
lemma le_excess (hp:p∈ insert r F) (k:E) (a:ℝ):
  linear p k a- linear r k a≤ excess r F k a:=
 Finset.le_sup' (fun q=>linear q k a- linear r k a) hp
lemma excess_nonneg (r:Pair E) (F:Finset (Pair E)) (k:E) (a:ℝ):
  0≤ excess r F k a:=by
 simpa using le_excess (Finset.mem_insert_self r F) k a
lemma excess_attain (r:Pair E) (F:Finset (Pair E)) (k:E) (a:ℝ):
  ∃ p∈ insert r F,excess r F k a=linear p k a- linear r k a:=
 Finset.exists_mem_eq_sup' _ _
@[simp] lemma excess_insert (r:Pair E) (F:Finset (Pair E)) (k:E) (a:ℝ):
 excess r (insert r F) k a=excess r F k a:=by simp [excess]
lemma excess_smul (r:Pair E) (F:Finset (Pair E)) (k:E) (a:ℝ)
  {t:ℝ} (ht:0≤ t):
  excess r F (t• k) (t*a)=t* excess r F k a:=by
 unfold excess
 rw [Finset.apply_sup'_eq_sup'_comp _ (t* ·)
  ((show Monotone (t* ·) from fun _ _ h=>mul_le_mul_of_nonneg_left h ht).map_sup)]
 refine Finset.sup'_congr _ rfl (fun p _=> ?_)
 simp only [Function.comp_apply,linear,real_inner_smul_right]
 ring
lemma excess_continuous {α:Type} [TopologicalSpace α] {k:α→ E} {a:α→ℝ}
  (hk:Continuous k) (ha:Continuous a):
  Continuous fun x=>excess r F (k x) (a x):=
 Continuous.finset_sup'_apply (f:=fun p x=>linear p (k x) (a x)- linear r (k x) (a x))
  _ (fun _ _=>by unfold linear; fun_prop)
lemma gain_continuous (r:Pair E) (F:Finset (Pair E)):Continuous (gain r F):=
 excess_continuous continuous_id continuous_const
lemma Good.cone (hf:Good r F): ∃ C:ℝ,0< C∧
   ∀ k a,C* ‖k‖ ≤ a→ excess r F k a=0:=by
 let ratio (p:Pair E):= ‖p.site- r.site‖ / (r.score- p.score)
 obtain ⟨C,h0,h⟩: ∃ C,0< C∧(Insert.insert r F).sup' (by simp) ratio< C:=
   (exists_gt (max (0:ℝ) _)).imp fun _=>max_lt_iff.mp
 refine ⟨C,h0,fun k a ha=>le_antisymm ?_ (excess_nonneg ..)⟩
 obtain ⟨p,hp,e⟩:=excess_attain r F k a
 rw [e]
 rcases hf.insert p hp with hp' | rfl
 · have hv:=mul_le_mul_of_nonneg_right
    ((div_le_iff₀ (sub_pos.mpr hp')).mp ((Finset.le_sup' ratio hp).trans h.le))
    (norm_nonneg k)
   have hi:=real_inner_le_norm (p.site-r.site) k
   rw [inner_sub_left] at hi
   unfold linear
   linarith [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hp'.le)]
 · simp
lemma Good.gain_zero (hf:Good r F): ∃ ε:ℝ,0< ε∧
   ∀ k, ‖k‖ ≤ ε→ gain r F k=0:=
 let ⟨C,hC,h⟩:=hf.cone
 ⟨1/C,by positivity,fun k hk=>h _ _ (by rw [mul_comm]; exact (le_div_iff₀ hC).mp hk)⟩
namespace Heat
variable {ι:Type*} {K S:Type} [Field K] (L:Heat ι E K S) [Price.Geometry]
private def free (r:Pair E) (F:Finset (Pair E)) (p:Pair E):Prop:=
 (p.score< r.score∨ p=r)∧
 ∀ G,Good r G→ F⊆ G→ L.U r (insert p G)≤ L.U r G
omit [InnerProductSpace ℝ E] [Price.Geometry] in
private lemma free_mem (hf:Good r F) (hp:p∈ insert r F):L.free r F p:=by
 refine ⟨hf.insert _ hp,fun G _ h=> ?_⟩
 rcases Finset.mem_insert.mp hp with rfl | h'
 · rw [L.U_insert]
 · rw [Finset.insert_eq_of_mem (h h')]
private lemma free_mix {q z:Pair E}
   (hp:L.free r F p) (hq:L.free r F q)
   {t:ℝ} (ht:t∈ Set.Ioo 0 1)
   (hs:z.site=(1-t)• p.site+ t• q.site)
   (he:z.score≤(1-t)*p.score+ t*q.score):
   L.free r F z:=by
 have hz:z.score< r.score∨ z=r:=by
   obtain ⟨a,b⟩:=ht
   rcases hp.1 with hl|ep<;> rcases hq.1 with hl'|eq
   · left; nlinarith
   · rw [eq] at he; left; nlinarith
   · rw [ep] at he; left; nlinarith
   · rw [ep,eq] at he hs
     rw [← add_smul,sub_add_cancel,one_smul] at hs
     exact (show z.score≤ r.score by linarith).lt_or_eq.imp_right (fun heq=>by
      cases z; cases r; congr 1<;> assumption)
 refine ⟨hz,fun G hg h=> ?_⟩
 have good x (hx:x.score< r.score∨ x=r):Good r (insert x G):=by
   simpa [Good,hx] using hg
 refine (L.U_mix _ _ _ (good p hp.1) (good q hq.1) (good z hz) ⟨ht.1.le,ht.2.le⟩ ?_).trans ?_
 · intro w hw
   rcases Finset.mem_insert.mp hw with rfl | hm
   · exact ⟨p,by simp,q,by simp,hs,he⟩
   · exact ⟨w,by simp [hm],w,by simp [hm],by module,by linarith⟩
 · nlinarith [hp.2 G hg h,hq.2 G hg h,ht.1,ht.2]
variable [FiniteDimensional ℝ E]
private lemma free_of_le (hf:Good r F)
  (hle: ∀ k a,0≤ a→ linear p k a- linear r k a≤ excess r F k a):
  L.free r F p:=by
 let J:Set (E× ℝ):=(fun q=>(q.site,q.score)) '' (↑(insert r F):Set (Pair E))
 let R:=({p.site}:Set E)×ˢ Set.Ici p.score
 suffices h: ¬ Disjoint (convexHull ℝ J) R by
  obtain ⟨⟨x,b⟩,hx,hx',hb⟩:=Set.not_disjoint_iff.mp h
  have e:p.site=x:=(Set.mem_singleton_iff.mp hx').symm
  have hc:convexHull ℝ J⊆ {z | L.free r F ⟨z.1,z.2⟩}:=by
   apply convexHull_min
   · rintro _ ⟨q,hq,rfl⟩
     exact L.free_mem hf hq
   · rw [convex_iff_pairwise_pos]
     intro x hx y hy _ s t hs ht hst
     obtain rfl:s=1-t:=by linarith
     exact L.free_mix hx hy ⟨ht,by linarith⟩ rfl le_rfl
  have hq:=hc hx
  exact L.free_mix hq hq (t:=1/2) ⟨by norm_num,by norm_num⟩
   (by simpa [← add_smul]) (by simpa [← add_mul] using hb)
 intro hd
 have hJ:J.Finite:=(Finset.finite_toSet _).image _
 obtain ⟨f,u,v,hf1,hu,hf2⟩:=geometric_hahn_banach_compact_closed
  (convex_convexHull ..) (hJ.isCompact_convexHull ℝ)
  ((convex_singleton _).prod (convex_Ici _))
  (isClosed_singleton.prod isClosed_Ici) hd
 have hp:=hf2 (p.site,p.score) ⟨rfl,Set.self_mem_Ici⟩
 let a:=f (0,1)
 have ha:0≤ a:=by
  by_contra! hn
  let b:=(v- f (p.site,p.score))/ a
  have hb:0≤ b:=div_nonneg_of_nonpos (sub_nonpos.mpr hp.le) hn.le
  have h:=hf2 ((p.site,p.score)+ b• ((0,1):E× ℝ)) (by simp [hb])
  rw [map_add,map_smul,smul_eq_mul,show b* _=_ from div_mul_cancel₀ _ hn.ne] at h
  linarith
 let k:=(InnerProductSpace.toDual ℝ E).symm (f.comp (ContinuousLinearMap.inl ℝ E ℝ))
 have e (q):linear q k a=f (q.site,q.score):=by
  rw [linear,real_inner_comm,InnerProductSpace.toDual_symm_apply]
  change f (q.site,0)+ q.score• f (0,1)=_
  rw [← map_smul, ← map_add]; simp
 obtain ⟨q,hq,eq⟩:=excess_attain r F k a
 have h:=hle k a ha
 rw [eq,e p,e q] at h
 linarith [hf1 (q.site,q.score) (subset_convexHull ℝ J ⟨q,hq,rfl⟩)]
lemma U_excess_mono {G:Finset (Pair E)} (hf:Good r F) (hg:Good r G)
  (hle: ∀ k a,0≤ a→ excess r G k a≤ excess r F k a):
  L.U r G≤ L.U r F:=by
 have h (p) (hp:p∈ G):L.free r F p:=
  L.free_of_le hf (fun k a ha=>(le_excess (Finset.mem_insert_of_mem hp) ..).trans (hle k a ha))
 refine (L.U_mono (hg.union hf) Finset.subset_union_left).trans ?_
 clear hle
 induction G using Finset.induction with
 | empty=>exact (by simp)
 | insert p H _ ih=>
  have hh:=hg.subset (Finset.subset_insert p H)
  rw [Finset.insert_union]
  exact ((h p (by simp)).2 _ (hh.union hf) Finset.subset_union_right).trans
   (ih hh fun q hq=>h q (Finset.mem_insert_of_mem hq))
end Heat
lemma excess_sweep (hr:r∈ F) (u:Pair E) (k:E) (a:ℝ):
   excess r (F∪ F.image (sweep u 1)) k a=
     excess r F k a+ max (linear u k a) 0:=by
 let G:=F∪ F.image (sweep u 1)
 have e p:linear (sweep u 1 p) k a=linear p k a+ linear u k a:=by
   simp [linear,sweep,inner_add_left]; ring
 apply le_antisymm
 · obtain ⟨p,hp,ep⟩:=excess_attain r G k a
   rw [Finset.insert_eq_of_mem (Finset.mem_union_left _ hr)] at hp
   rw [ep]
   rcases Finset.mem_union.mp hp with h | h
   · exact (le_excess (Finset.mem_insert_of_mem h) ..).trans
      (le_add_of_nonneg_right (le_max_right ..))
   · obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp h
     rw [e]
     have hx:=le_excess (r:=r) (Finset.mem_insert_of_mem hq) k a
     linarith [le_max_left (linear u k a) 0]
 · obtain ⟨q,hq,eq⟩:=excess_attain r F k a
   rw [Finset.insert_eq_of_mem hr] at hq
   have h1:q∈ G:=Finset.mem_union_left _ hq
   have h2:sweep u 1 q∈ G:=Finset.mem_union_right _ (Finset.mem_image_of_mem _ hq)
   rw [eq,add_max,add_zero]
   refine max_le ?_ (le_excess (Finset.mem_insert_of_mem h1) ..)
   rw [sub_add_eq_add_sub, ← e]
   exact le_excess (Finset.mem_insert_of_mem h2) ..
end Bose
end RankCircuits
namespace RankCircuits.Aero
open Transcendence.Tensor ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical
open Filter Topology Config NumberField
variable {S:Scene} {K L α β:Type} [Field K] [Field L]
def count {B:Type} (f:α→ B):ℝ:=Nat.card (Set.range f)
lemma count_nn {B:Type} (f:α→ B):0≤ count f:=Nat.cast_nonneg _
namespace Inner
variable (d:Inner K L) (i:d.State S) {M r:ℝ}
def soft (z:Sensor K α) (M r:ℝ):=
 (M* z.size* z.band.a+ r)/ i.t
def weak (z:Sensor K α) (M r:ℝ):=
 pulse (d.price i) (soften (front S i.t z) (d.soft i z M r)) (rear S i.t z)
def leakage (z:Sensor K α) (M r:ℝ):=
 d.trim i z- d.weak i z M r+ d.soft i z M r
variable {z:Sensor K α}
lemma leakage_tendsto (hz:0≤ z.size) (hm:0≤ M) (hr:0≤ r) (p:d.Rep S):
  Tendsto (fun i=>d.leakage i z M r) p.f (𝓝 (loss z.band M r z.size)):=by
 have hw:=(d.trim_limit p hz).sub
  (d.hinge_sensor p hz (fun h=>burden_pos z.band hm hr h))
 have hc:Tendsto (fun i=>d.soft i z M r) p.f (𝓝 0):=
  tendsto_const_nhds.div_atTop (high p)
 have h:=hw.add hc
 rw [add_zero,loss_id z.band hm hr hz] at h
 apply h.congr
 intro i
 rw [leakage,weak,sub_sub_sub_cancel_right,pulse]
 congr 3
 simp [rear,soften,soft,burden]; ring
private lemma low_soft (hz:0≤ z.size) (hm:0≤ M) (hr:0≤ r):
   Low (soften (front S i.t z) (d.soft i z M r)) (rear S i.t z):=by
 rcases hz.eq_or_lt with e|e
 · rcases hr.eq_or_lt with g|g
   · right; simp [soften,soft,front,rear,Sensor.plus,Sensor.minus,← e,← g]
   · left; simpa [soften,soft,rear,← e] using div_pos g (d.tpos i)
 left
 exact lt_of_le_of_lt (neg_nonpos.mpr
   (div_nonneg (add_nonneg (mul_nonneg (mul_nonneg hm hz) z.band.pos.le) hr) (d.tpos i).le))
   (div_pos (mul_pos e z.band.pos') (d.tpos i))
variable [Finite α] [Nonempty α]
lemma decode (hz:0≤ z.size) [Fintype β] [Nonempty β]
  (f:α→β) (g:β→𝓞 K) (hg:Function.Injective g) (he:z.read=g∘ f)
  (hr:0≤ r)
  (hb: ∀ a,d.k* Real.log (d.v (delta (fun b=>d.σ (g b)) a))≤ r):
  stamp (d.market i) (S.core z.plus) f≤
   d.lens i z+ coin (d.leakage i z (Nat.card β) r):=by
 let x:=fun b=>d.σ (g b)
 have hx:Function.Injective x:=fun _ _ h=>hg (Subtype.ext (d.σ.injective h))
 have h:=recover (d.price i) hx (fun _=>d.integral i _) (d.low_front i hz)
  (fun a=>by
   rw [d.log_w,front,soft]
   simp only [mul_neg,sub_neg_eq_add,mul_div_assoc',← add_div]
   exact div_le_div_of_nonneg_right
    ((add_le_add (hb a) le_rfl).trans (by rw [←mul_assoc,add_comm])) (d.tpos i).le)
  (d.low_soft i hz (Nat.cast_nonneg (Nat.card β)) hr) f
 rw [show x∘ f=d.signal z by funext; simp [x,signal,he]] at h
 rw [coin_move,add_assoc,← map_add] at h
 rw [lens,add_assoc,← map_add,leakage,weak,
  show ∀ a b c:ℝ, -a+ (a-b+c)=c+ -b by intros; ring]
 exact h
omit [Nonempty α] in
def dust (f:α→𝓞 K):ℝ:=
 letI:=Fintype.ofFinite (Set.range f)
 ∑ a:Set.range f,
  |d.k* Real.log (d.v (delta (fun b:Set.range f=>d.σ b.val) a))|
omit [Nonempty α] in
lemma dust_nn (f:α→𝓞 K):0≤ d.dust f:=
 Finset.sum_nonneg (fun _ _=>abs_nonneg _)
omit [Nonempty α] in
@[simp] lemma dust_zero (h:d.k=0) (f:α→𝓞 K):d.dust f=0:=by simp [dust,h]
def spill (z:Sensor K α):=
 d.leakage i z (count z.read) (d.dust z.read)
def tollLoss (z:Sensor K α):=
 loss z.band (count z.read) (d.dust z.read) z.size
omit [Nonempty α] in
lemma spill_tendsto (hz:0≤ z.size) (p:d.Rep S):
  Tendsto (fun i=>d.spill i z) p.f (𝓝 (d.tollLoss z)):=
 d.leakage_tendsto hz (count_nn _) (d.dust_nn _) p
lemma decode_lens (hz:0≤ z.size):
  stamp (d.market i) (S.core z.plus) z.read≤ d.lens i z+ coin (d.spill i z):=by
 let:=Fintype.ofFinite (Set.range z.read)
 refine (stamp_mono _ (fun a b=>congrArg Subtype.val)).trans
  (d.decode i hz (Set.rangeFactorization _) _ Subtype.val_injective rfl (d.dust_nn _) ?_)
 intro a
 refine (le_abs_self _).trans ?_
 dsimp [dust]
 exact Finset.single_le_sum (f:=fun a=> |d.k* Real.log (d.v (delta (fun b:Set.range z.read=>d.σ b.val) a))|)
  (fun _ _=>abs_nonneg _) (Finset.mem_univ a)
variable (m:Mean (d.Rep S)) {x:Config S K α}
lemma toll_decode (hx:x.Valid) (hz:0≤ z.size):
  d.toll m (x+ record (S.core z.plus) z.read)≤ d.toll m (x+ sensor z)+ d.tollLoss z:=
 d.toll_le_pay m hx.record (hx.add (good_sensor.mpr hz))
  (quote m (d.spill_tendsto hz)) (fun i=>by
   rw [map_add,map_add,raw_record,raw_sensor,add_assoc]
   exact add_le_add le_rfl (d.decode_lens i hz))
lemma toll_encode (hx:x.Valid) (hz:0≤ z.size):
  d.toll m (x+ sensor z)≤ d.toll m (x+ record (S.core z.plus) z.read):=by
 rw [← d.toll_held m hz holds_record.add_left,add_right_comm]
 exact d.toll_mono m (hx.add (good_sensor.mpr hz)) good_record
lemma toll_mask_zero (hx:x.Valid) (b f c):
  d.toll m (x+ Config.mask b f c 0)=d.toll m (x+ record (S.core c) f):=by
 let z:Sensor K α:=⟨b,f,c,0⟩
 have h:0≤ z.size:=le_rfl
 have:=d.toll_decode m hx h
 rw [show d.tollLoss z=0 from loss_zero _,add_zero] at this
 simpa [z,Sensor.plus] using le_antisymm (d.toll_encode m hx h) this
lemma decode_bit (hz:0≤ z.size) (f:α→ Bool)
   (he:z.read=fun i=>if f i then 1 else 0):
   stamp (d.market i) (S.core z.plus) f≤ d.lens i z+ coin (d.leakage i z 2 0):=by
 let g (b:Bool):𝓞 K:=if b then 1 else 0
 rw [show (2:ℝ)=Nat.card Bool by simp]
 refine d.decode i hz f g ?_ he le_rfl ?_
 · rintro (_|_) (_|_)<;> simp [g]
 have h:UnitCode d.v (fun b=>d.σ (g b)):=
   ⟨fun _=>d.small _,by rintro (_|_) (_|_); all_goals simp [g]⟩
 intro a
 rw [h.delta,Real.log_one,mul_zero]
end Inner
end Aero
end RankCircuits
namespace RankCircuits.Aero
open Transcendence.Tensor ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical
open Filter Topology Config NumberField
variable {S:Scene} {K L α β:Type} [Field K] [Field L]
namespace Inner
variable (d:Inner K L) {t:ℝ} (ht:t∈ Set.Icc 0 1)
def tween (x y:Sensor K α) (t:ℝ):Sensor K α:=
 ⟨x.band,x.read,(1-t)*x.center+t*y.center,(1-t)*x.size+t*y.size⟩
private lemma lens_couple {x y:Sensor K α} (hb:x.band=y.band)
   (h:x.read=y.read) (hx:0≤ x.size) (hy:0≤ y.size):
   ∃ fee, ∀ p:d.Rep S,
     Tendsto fee p.f (𝓝 0)∧ ∀ᶠ i in p.f,
      Convoy (d.window ht i) (d.lens i x) (d.lens i y) (d.lens i (tween x y t)) (fee i):=by
 let z:=tween x y t
 have hz:0≤ z.size:=
   (add_nonneg) (mul_nonneg (sub_nonneg.mpr ht.2) hx) (mul_nonneg ht.1 hy)
 refine ⟨fun i=> -d.trim i z- ((1-t)*(-d.trim i x)+t*(-d.trim i y)),fun p=> ⟨?_,?_⟩⟩
 · have hh:=((d.trim_ideal p hz).neg.sub (((d.trim_ideal p hx).neg.const_mul (1-t)).add
     ((d.trim_ideal p hy).neg.const_mul t)))
   simp only [neg_zero,mul_zero,add_zero,sub_zero] at hh
   apply hh.congr
   intro
   simp only [ideal,z,tween,hb]
   ring
 filter_upwards [d.core_path ht p x.plus y.plus,d.core_path ht p x.minus y.minus] with i a b
 have g:Convoy (d.window ht i) (d.openSensor i x) (d.openSensor i y) (d.openSensor i z) 0:=by
   unfold openSensor
   rw [show d.signal y=d.signal x by funext; simp [signal,h]]
   apply convoy_scope
   · simp only [front,(show z.plus=(1-t)*x.plus+t*y.plus by simp [z,tween,Sensor.plus]; ring)]
     exact a
   · simp only [rear,show z.minus=(1-t)*x.minus+t*y.minus by simp [z,tween,Sensor.minus]; ring]
     exact b
   · simp [front,z,tween,hb]; ring
   · simp [rear,z,tween,hb]; ring
 simpa only [zero_add] using! g.add (convoy_coin (-d.trim i x) (-d.trim i y) (-d.trim i z))
variable [Finite α] [Nonempty α]
lemma stasis (i:d.State S) (x:Config S K α):
  Convoy (d.window ht i) (d.raw i x) (d.raw i x) (d.raw i x) 0:=by
 induction x using Config.induction_on with
 | zero=>rw [map_zero]; exact convoy_zero
 | add _ _ a b=>rw [map_add]; exact a.plus b
 | record=>rw [raw_record]; exact convoy_stamp_refl ..
 | mask=>
  rw [raw_sensor,lens]
  exact (convoy_scope_refl ..).plus (convoy_coin_refl _)
variable {x y z:Config S K α}
lemma couple (hx:x.Good) (hy:y.Good) (h:Mix t x y z):
  ∃ fee, ∀ p:d.Rep S,
   Tendsto fee p.f (𝓝 0)∧ ∀ᶠ i in p.f,
     Convoy (d.window ht i) (d.raw i x) (d.raw i y) (d.raw i z) (fee i):=by
 induction h with
 | refl x=>
  exact ⟨_,fun _=> ⟨tendsto_const_nhds,.of_forall fun i=>d.stasis ht i x⟩⟩
 | add _ _ a b=>
  rw [good_add] at hx hy
  obtain ⟨f,hf⟩:=a hx.1 hy.1
  obtain ⟨g,hg⟩:=b hx.2 hy.2
  refine ⟨fun i=>f i+ g i,fun p=> ⟨by simpa using (hf p).1.add (hg p).1,?_⟩⟩
  filter_upwards [(hf p).2,(hg p).2] with i u v
  simpa only [map_add] using u.add v
 | @mask b f c s c' s'=>
  simp only [raw_sensor,Config.mask]
  exact d.lens_couple ht rfl rfl (good_mask.mp hx) (good_mask.mp hy)
 | @record l r m _ f h=>
  refine ⟨fun i=>d.gap ht l r m i* rangeLog f,fun p=>
   ⟨by simpa using (d.gap_tendsto ht p h).mul_const (rangeLog f), .of_forall fun i=> ?_⟩⟩
  rw [raw_record,raw_record,raw_record]
  exact convoy_stamp (d.lane ht i l r) f m
include ht in
lemma toll_convex (m:Mean (d.Rep S)) (hx:x.Valid) (hy:y.Valid) (h:Mix t x y z):
  d.toll m z≤(1-t)*d.toll m x+ t*d.toll m y:=by
 obtain ⟨fee,hf⟩:=d.couple ht hx.good hy.good h
 have hz:=h.valid ht hx hy
 refine ((d.quote_spot m hz).le' ((((d.quote_spot m hx).const_mul _).add
  ((d.quote_spot m hy).const_mul _)).add (quote m fun p=>(hf p).1)) ?_).trans_eq (add_zero _)
 intro p
 filter_upwards [(hf p).2] with i g
 rw [← EReal.coe_le_coe_iff,d.spot_coe hz]
 exact g.le _ (d.spot_coe hx i).ge (d.spot_coe hy i).ge
end Inner
end Aero
end RankCircuits
namespace RankCircuits.Bose.Heat
open Chip ExtendedRiemannHypothesis Filter Topology MeasureTheory
open scoped Classical RealInnerProductSpace NNReal CompactlySupported
private abbrev Zone (E:Type) [NormedAddCommGroup E]:=
 Metric.sphere (0:E) 1× ℝ≥0
variable {E:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] {r:Pair E} {F:Finset (Pair E)}
private def cap (hf:Good r F):Zone E→C_c ℝ where
 toFun z:=excess r F z.1 z.2
 continuous_toFun:=excess_continuous (by fun_prop) (by fun_prop)
 hasCompactSupport' :=by
  obtain ⟨C,hC,h⟩:=hf.cone
  refine HasCompactSupport.of_support_subset_isCompact
   (isCompact_univ.prod (isCompact_Icc (a:=(0:ℝ≥0)) (b:=(⟨C,hC.le⟩:ℝ≥0)))) ?_
  intro z hz
  refine ⟨trivial,bot_le, ?_⟩
  by_contra! hn
  exact hz (h _ _ (by simpa using show C≤(z.2:ℝ) from (lt_of_not_ge hn).le))
private theorem cap_mono {G} {hf:Good r F} {hg:Good r G} (h:cap hf≤ cap hg)
   (k:E) (a:ℝ) (ha:0≤ a):
   excess r F k a≤ excess r G k a:=by
 by_cases hk:k=0
 · obtain ⟨C,-,hv⟩:=hf.cone
   rw [hk,hv 0 _ (by simpa)]
   exact excess_nonneg ..
 have ht:0< ‖k‖⁻¹:=by positivity
 have hu: ‖k‖⁻¹• k∈ Metric.sphere (0:E) 1:=by
   rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_of_nonneg ht.le,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hk)]
 apply le_of_mul_le_mul_left _ ht
 rw [← excess_smul _ _ _ _ ht.le, ← excess_smul _ _ _ _ ht.le]
 exact h (⟨_,hu⟩,⟨_,mul_nonneg ht.le ha⟩)
variable {ι:Type*} {K S:Type} [Field K] (L:Heat ι E K S)
private def graph (r:Pair E):Set ((Zone E→C_c ℝ)× ℝ):=
 {y | ∃ (F:Finset (Pair E)),r∈ F∧ ∃ h:Good r F,y=(cap h,L.U r F)}
variable [Price.Geometry]
omit [Price.Geometry] in
private theorem graph_zero (r:Pair E):0∈ L.graph r:=by
 refine ⟨insert r ∅,Finset.mem_insert_self ..,by simp [Good],Prod.ext ?_ ?_⟩
 · ext; change 0=excess _ _ _ _
   simp [excess]
 · exact (L.U_insert _ _ |>.trans (L.U_empty _)).symm
private theorem add_hinge {y} (hy:y∈ L.graph r) (u:Pair E) (hu:u.score< 0):
  ∃ x∈ L.graph r,(∀ z,x.1 z=y.1 z+ max 0 (linear u z.1 z.2))∧
   x.2=y.2+ L.rate u:=by
 obtain ⟨F,hr,h,rfl⟩:=hy
 have hg:=h.union (by simpa using h.sweep hu zero_le_one:
  Good r (F.image (sweep u 1)))
 refine ⟨_,⟨_,Finset.mem_union_left _ hr,hg,rfl⟩,fun z=> ?_,L.extrusion hr h hu⟩
 rw [max_comm]
 exact excess_sweep hr u ..
private theorem hinge (r:Pair E) (u:Pair E) (hu:u.score< 0):
   ∃ x,Extends (L.graph r) x∧(∀ z,x.1 z=max 0 (linear u z.1 z.2))∧
    x.2=L.rate u:=by
 obtain ⟨x,-,hx,hx'⟩:=L.add_hinge (L.graph_zero r) u hu
 simp only [Prod.fst_zero,Prod.snd_zero,CompactlySupportedContinuousMap.zero_apply,zero_add] at hx hx'
 refine ⟨x,?_,hx,hx'⟩
 intro y hy t ht
 obtain ⟨w,hw,e,e'⟩:=L.add_hinge hy ⟨t• u.site,t*u.score⟩ (mul_neg_of_pos_of_neg ht hu)
 suffices eq:y+ t• x=w by rw [eq]; exact hw
 apply Prod.ext
 · ext z
   change y.1 z+ t* x.1 z=w.1 z
   rw [hx,e,mul_max_of_nonneg _ _ ht.le,mul_zero]
   simp [linear,real_inner_smul_left,mul_add,mul_assoc]
 · change y.2+ t*x.2=_
   rw [hx',e']
   simp only [rate,hingeCost,norm_smul,Real.norm_of_nonneg ht.le,
    ← mul_neg,mul_div_assoc]
   rw [← mul_assoc, ← mul_div_assoc t,mul_div_mul_left _ _ ht.ne']
variable [MeasurableSpace E] [BorelSpace E]
private theorem polar (hf:Good r F):
   ∃ μ:Measure (Zone E),IsLocallyFiniteMeasure μ∧
    (∫ z,cap hf z ∂μ)=L.U r F∧
    ∀ u:Pair E,u.score< 0→ ∃ f:Zone E→C_c ℝ,
     (∀ z,f z=max 0 (linear u z.1 z.2))∧(∫ z,f z ∂μ)=L.rate u:=by
 have h:(cap hf,L.U r F)∈ L.graph r:=by
   refine ⟨_,Finset.mem_insert_self ..,hf.insert,Prod.ext ?_ (L.U_insert ..).symm⟩
   ext; exact (excess_insert ..).symm
 refine (representing (L.graph_zero r) h ?_ ?_).imp ?_
 · rintro _ ⟨G,-,hg,rfl⟩ _ ⟨H,-,hh,rfl⟩ hle
   exact L.U_excess_mono hh hg (cap_mono (hf:=hg) (hg:=hh) hle)
 · intro z
   obtain ⟨x,hx,e,-⟩:=L.hinge r ⟨((z.2:ℝ)+1)• (z.1:E),-1⟩ (by norm_num)
   refine ⟨_,hx,fun w=>(e w).symm ▸ (le_max_left _ _),?_⟩
   rw [e]
   simp [linear,real_inner_smul_left]
 · rintro μ ⟨hm,hg,he⟩
   refine ⟨hm,hg,fun u hu=> ?_⟩
   obtain ⟨x,hx,e,e'⟩:=L.hinge r u hu
   exact ⟨_,e,(he x hx).trans e'⟩
omit [Price.Geometry] [InnerProductSpace ℝ E] [BorelSpace E] [MeasurableSpace E] [FiniteDimensional ℝ E] in
private theorem rate_tendsto (x:E):
   Tendsto (fun a=>L.rate ⟨x,a⟩) atBot (𝓝 0):=by
 by_cases hx:x=0
 · simp [rate,hingeCost,hx]
 simp only [rate,hingeCost,neg_div,neg_neg]
 have ht:=Real.tendsto_exp_atBot.comp
   ((tendsto_id.atBot_div_const L.pos).atBot_div_const (norm_pos_iff.mpr hx))
 simpa using (((ht.const_sub 1).log (by norm_num)).neg.const_mul ‖x‖)
open TopologicalSpace
omit [Price.Geometry] in
private theorem boundary {μ:Measure (Zone E)} [IsLocallyFiniteMeasure μ]
  (h: ∀ u:Pair E,u.score< 0→ ∃ f:Zone E→C_c ℝ,
    (∀ z,f z=max 0 (linear u z.1 z.2))∧(∫ z,f z ∂μ)=L.rate u):
  ∀ᵐ z ∂μ,z.2≠ 0:=by
 have each (x:E): ∀ᵐ z ∂μ,z.2=0→ ⟪x,(z.1:E)⟫ ≤ 0:=by
  obtain ⟨f,hf,-⟩:=h ⟨x,-1⟩ (by norm_num)
  have hm:MeasurableSet {z:Zone E | z.2=0}:=measurableSet_eq_fun measurable_snd measurable_const
  let g:={z:Zone E | z.2=0}.indicator (⇑f)
  have hg:0≤ g:=Set.indicator_nonneg fun z _=>(hf z).symm ▸ le_max_left ..
  have hi:Integrable g μ:=f.integrable.indicator hm
  have hz:(∫ z,g z ∂μ)=0:=by
   refine le_antisymm (ge_of_tendsto (L.rate_tendsto x) ?_) (integral_nonneg hg)
   filter_upwards [eventually_lt_atBot 0] with a ha
   obtain ⟨w,hw,e⟩:=h ⟨x,a⟩ ha
   rw [← e]
   apply integral_mono hi w.integrable
   intro z
   by_cases ez:z.2=0<;> simp [g,ez,hf,hw,linear]
  filter_upwards [(integral_eq_zero_iff_of_nonneg hg hi).mp hz] with z ez h0
  simpa [g,h0,hf,linear] using ez.le
 filter_upwards [ae_all_iff.mpr fun n=>each (denseSeq E n)] with z hz h0
 have h1: ∀ x:E, ⟪x,(z.1:E)⟫ ≤ 0:=
  fun x=>(denseRange_denseSeq E).induction_on x
   (isClosed_le (by fun_prop) continuous_const) (fun n=>hz n h0)
 exact (not_le.mpr zero_lt_one) (show (1:ℝ)≤0 by simpa using h1 z.1)
lemma represent (hf:Good r F):
  ∃ ν:Measure E,SFinite ν∧(∀ᵐ k ∂ν,k≠ 0)∧Integrable (gain r F) ν∧
   (∫ k,gain r F k ∂ν)=L.U r F∧ ∀ x a,0< a→
    Integrable (fun k=>max 0 (⟪x,k⟫ - a)) ν∧
    (∫ k,max 0 (⟪x,k⟫ - a) ∂ν)=L.rate ⟨x, -a⟩:=by
 obtain ⟨μ,H,hf',hh⟩:=L.polar hf
 have hb:=L.boundary hh
 let coord (z:Zone E):=(z.2:ℝ)⁻¹• (z.1:E)
 have hm:Measurable coord:=by unfold coord; fun_prop
 let ν:=(μ.withDensity fun z=>(z.2:ENNReal)).map coord
 have hz: ∀ᵐ k ∂ν,k≠ 0:=by
  unfold ν
  rw [ae_map_iff (p:=fun k=>k≠ 0) hm.aemeasurable (measurableSet_singleton _).compl,
   ae_withDensity_iff (by fun_prop)]
  filter_upwards [hb] with z hz _
  unfold coord
  refine smul_ne_zero (by simpa) ?_
  rw [← norm_ne_zero_iff]
  simp
 have transfer g (hg:Continuous g) (f:Zone E→C_c ℝ) b
   (hf:(∫ z,f z ∂μ)=b)
   (he: ∀ z,z.2≠ 0→(z.2:ℝ)* g (coord z)=f z):
   Integrable g ν∧(∫ k,g k ∂ν)=b:=by
  have hae:(fun z=>z.2• g (coord z))=ᵐ[μ] ⇑f:=hb.mono he
  unfold ν
  rw [integrable_map_measure hg.aestronglyMeasurable hm.aemeasurable,
   integrable_withDensity_iff_integrable_smul measurable_snd,
   integral_map hm.aemeasurable hg.aestronglyMeasurable,
   integral_withDensity_eq_integral_smul measurable_snd]
  exact ⟨f.integrable.congr hae.symm,(integral_congr_ae hae).trans hf⟩
 have hv:=transfer _ (gain_continuous r F) _ _ hf' (fun z h=>by
  rw [gain,← excess_smul _ _ _ _ (NNReal.coe_nonneg z.2)]
  unfold coord
  rw [smul_smul,mul_inv_cancel₀ (by simpa),one_smul,mul_one]
  rfl)
 refine ⟨ν,inferInstance,hz,hv.1,hv.2,fun x a ha=> ?_⟩
 obtain ⟨f,hf,hf'⟩:=hh ⟨x,-a⟩ (neg_neg_of_pos ha)
 refine transfer _ (by fun_prop) _ _ hf' (fun z h=> ?_)
 rw [hf,mul_max_of_nonneg _ _ (NNReal.coe_nonneg z.2),mul_zero,mul_sub]
 unfold coord
 rw [real_inner_smul_right,← mul_assoc,mul_inv_cancel₀ (by simpa),one_mul]
 simp [linear,mul_comm,sub_eq_add_neg]
end Heat
end Bose
end RankCircuits
namespace RankCircuits.Aero
open Transcendence.Tensor ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical
open Filter Topology Config NumberField
variable {S:Scene} {K L α β:Type} [Field K] [Field L]
lemma swell_limit {f:Config S K α→ℝ}
  (hc: ∀ ⦃x y z⦄,Interior x→ Interior y→ ∀ ⦃t⦄,t∈ Set.Icc 0 1→
    Mix t x y z→ f z≤(1-t)*f x+ t*f y)
  {x} (hx:Interior x):
  Tendsto (fun r=>f (swell r x)) (𝓝[>] 0) (𝓝 (f x)):=by
 obtain ⟨a,b,h0,hs⟩:=mem_nhds_iff_exists_Ioo_subset.mp hx.nhds
 have hv:ConvexOn ℝ (Set.Ioo a b) (fun r=>f (swell r x)):=by
  refine ⟨convex_Ioo .., ?_⟩
  intro r hr s hs' u t hu ht e
  obtain rfl:u=1-t:=eq_sub_of_add_eq e
  exact hc (hs hr) (hs hs') ⟨ht,sub_nonneg.mp hu⟩ (swell_mix (.refl _) r s)
 simpa using ((hv.continuousOn isOpen_Ioo).continuousAt (Ioo_mem_nhds h0.1 h0.2)).tendsto.mono_left
  (nhdsWithin_le_nhds (s:=Set.Ioi _))
lemma shift_mix (x:Config S K α) (t r s):
  Mix t (shift r x) (shift s x) (shift ((1-t)*r+t*s) x):=by
 induction x using Config.induction_on with
 | zero=>simp; exact .refl _
 | add _ _ a b=>simpa using a.add b
 | record p f=>
  simp only [shift_record]
  exact Mix.record _ (by
   unfold Scene.shift
   convert Scene.Mix.horiz p.2 t (p.1+r) (p.1+s) using 2
   ring)
 | mask=>
  simp only [shift_mask]
  convert Mix.mask using 2<;> ring
lemma shift_constant {f:Config S K α→ℝ} {x:Config S K α}
  (hc: ∀ ⦃x y z⦄,x.Valid→ y.Valid→ ∀ ⦃t⦄,t∈ Set.Icc 0 1→
   Mix t x y z→ f z≤(1-t)*f x+ t*f y)
  (hx:x.Valid) (hb: ∃ C, ∀ r,f (shift r x)≤ C) (c:ℝ):
  f (shift c x)=f x:=by
 let g r:=f (shift r x)
 have h:BddAbove (Set.range g):=hb.imp fun _ h=>by rintro _ ⟨r,rfl⟩; exact h r
 have eq (r):g r= ⨆ s,g s:=by
  apply le_antisymm (le_ciSup h _)
  suffices ⨆ s,g s≤(g r+ (⨆ s,g s))/ 2 by linarith
  apply ciSup_le
  intro s
  have m:=shift_mix x (1/2) r (2*s-r)
  rw [show _*r+ _=s by ring] at m
  have he:g s≤(1-1/2)*g r+ 1/2*g (2*s-r):=
   hc ((valid_shift _).mpr hx) ((valid_shift _).mpr hx) (by constructor<;> norm_num) m
  linarith [le_ciSup h (2*s-r)]
 simpa [g] using (eq c).trans (eq 0).symm
namespace Inner
variable [Finite α] [Nonempty α]
 (d:Inner K L) (m:Mean (d.Rep S)) {x:Config S K α}
lemma toll_shift (hx:x.Valid) (c):d.toll m (shift c x)=d.toll m x:=
 shift_constant (fun _ _ _ hx hy _ ht=>d.toll_convex ht m hx hy)
  hx (d.toll_shift_le m hx) c
omit [Finite α] [Nonempty α] in
private lemma pop (hx:x.Valid) (h: ¬Interior x):
   ∃ y b f c,y.Valid∧x=y+ Config.mask b f c 0:=by
 have bad: ¬Strict x:=fun hs=>h ⟨hx.sep,hs⟩
 simp only [Strict,not_forall,not_lt] at bad
 obtain ⟨z,hz,hn⟩:=bad
 have e:=le_antisymm hn (hx.good _ hz)
 obtain ⟨t,ht⟩:=Multiset.exists_cons_of_mem hz
 refine ⟨⟨x.records,t⟩,z.band,z.read,z.center,⟨hx.sep,?_⟩,?_⟩
 · intro w hw
   exact hx.good _ (ht.symm ▸ Multiset.mem_cons_of_mem hw)
 · rw [←e]
   have extCfg {u v:Config S K α} (a:u.records=v.records) (b:u.sensors=v.sensors):
    u=v:=by cases u; cases v; simp_all
   apply extCfg<;> simp [Config.mask,ht,add_comm t]
lemma toll_swell (hx:x.Valid):
  Tendsto (fun r=>d.toll m (swell r x)) (𝓝[>] 0) (𝓝 (d.toll m x)):=by
 induction e:Multiset.card x.sensors using Nat.strong_induction_on generalizing x with
 | _ n ih=>
  by_cases h:Interior x
  · exact swell_limit (fun _ _ _ h g _ ht=>d.toll_convex ht m h.valid g.valid) h
  obtain ⟨y,b,f,c,hy,rfl⟩:=pop hx h
  subst n
  rw [d.toll_mask_zero m hy]
  have up:=ih _ (by simp [Config.mask]) (hy.record (p:=S.core c) (f:=f)) rfl
  simp only [map_add,swell_record] at up
  have lo:=up.sub ((loss_contact (M:=count f) (r:=d.dust f) b).mono_left nhdsWithin_le_nhds)
  rw [sub_zero] at lo
  simp only [map_add,swell_mask,zero_add]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo up
  · filter_upwards [self_mem_nhdsWithin] with r hr
    apply sub_le_iff_le_add.mpr
    have hd:=d.toll_decode m (swell_interior hy hr).valid (z:=⟨b,f,c-r,r⟩)
     (le_of_lt (Set.mem_Ioi.mp hr))
    simpa [Sensor.plus] using! hd
  · filter_upwards [self_mem_nhdsWithin] with r hr
    simpa [Sensor.plus] using d.toll_encode m (swell_interior hy hr).valid (z:=⟨b,f,c-r,r⟩)
     (le_of_lt (Set.mem_Ioi.mp hr))
private lemma raw_zero_scale (x:Config S K α) (i:d.State S):
  d.raw i (scale 0 x)≤ stamp _ (0:S.Site) id:=by
 induction x using Config.induction_on with
 | zero=>rw [map_zero,map_zero]; exact (stock_stamp ..).pos
 | add _ _ a b=>rw [map_add,map_add]; exact (stock_stamp ..).combine a b
 | record=>
  rw [scale_record,Scene.zero_smul_site,raw_record]
  exact stamp_mono _ (fun _ _=>congrArg _)
 | mask=>
  rw [scale_mask,zero_mul,zero_mul,raw_sensor]
  exact (d.lens_le i le_rfl).trans (by
   simp [Sensor.plus]
   exact stamp_mono _ (fun _ _=>congrArg _))
lemma toll_zero_scale (hx:x.Valid):d.toll m (scale 0 x)=0:=by
 have g:=hx.scale (d:=0) le_rfl
 apply le_antisymm _ (d.toll_nonneg m g)
 refine (d.quote_spot m g).le (quote_const m _) (fun i=> ?_)
 rw [← EReal.coe_le_coe_iff,d.spot_coe g]
 exact (cost_mono (d.raw_zero_scale x i)).trans (by
  rw [cost_stamp,d.width i (by simp),i.price.width_singleton_na,zero_mul])
lemma toll_scale_extend {a:ℝ} (ha:0< a)
  (h: ∀ y:Config S K α,Interior y→ d.toll m (scale a y)=a*d.toll m y)
  (hx:x.Valid):d.toll m (scale a x)=a*d.toll m x:=by
 have ht:Tendsto (a* ·) (𝓝[>] 0) (𝓝[>] 0):=by
  rw [tendsto_nhdsWithin_iff]
  exact ⟨tendsto_nhdsWithin_of_tendsto_nhds (by simpa using (continuous_id'.tendsto 0).const_mul a),
   eventually_mem_nhdsWithin.mono (fun _ hr=>mul_pos ha hr)⟩
 apply tendsto_nhds_unique ((d.toll_swell m (hx.scale ha.le)).comp ht)
 refine ((d.toll_swell m hx).const_mul a).congr' ?_
 filter_upwards [self_mem_nhdsWithin] with r hr
 rw [Function.comp_apply,← scale_swell,h _ (swell_interior hx hr)]
end Inner
end Aero
end RankCircuits
namespace RankCircuits.Bose
open Chip ExtendedRiemannHypothesis Momentum MeasureTheory Filter Topology
open scoped Classical RealInnerProductSpace
section Real
open Set Real
private lemma kernel_integrable:
   IntegrableOn (fun x=> -log (1- exp (-x))) (Ioi 0):=by
 have pos {x:ℝ} (hx:0< x):0< 1- exp (-x):=by simpa
 have nn {x:ℝ} (hx:0< x):0≤ -log (1- exp (-x)):=
   neg_nonneg.mpr (log_nonpos (pos hx).le (sub_le_self _ (exp_pos _).le))
 rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
 apply IntegrableOn.union
 · have hi:IntegrableOn (fun x=>x- log x) (Ioc 0 1):=
    ((continuous_id.intervalIntegrable _ _).sub intervalIntegral.intervalIntegrable_log').1
   refine hi.integrable.mono' (by apply Measurable.aestronglyMeasurable; fun_prop) ?_
   filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
   rw [Real.norm_of_nonneg (nn hx.1)]
   have hl:x* exp (-x)≤1- exp (-x):=by
    have hv:=mul_le_mul_of_nonneg_right (add_one_le_exp x) (exp_pos (-x)).le
    rw [← exp_add,add_neg_cancel,exp_zero] at hv
    linarith
   have h:=log_le_log (mul_pos hx.1 (exp_pos _)) hl
   rw [log_mul hx.1.ne' (exp_pos _).ne',log_exp] at h
   linarith
 · refine ((integrableOn_exp_neg_Ioi 1).integrable.const_mul 2).mono' (by apply Measurable.aestronglyMeasurable; fun_prop) ?_
   filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx:1< x)
   have h0:=zero_lt_one.trans hx
   rw [Real.norm_of_nonneg (nn h0)]
   have h2:2* exp (-x)≤1:=by
    rw [exp_neg,← div_eq_mul_inv]
    exact div_le_one_of_le₀ (by linarith [add_one_le_exp x]) (exp_pos _).le
   have h3:(1- exp (-x))⁻¹≤1+ 2*exp (-x):=by
    rw [← one_div]
    exact (div_le_iff₀ (pos h0)).mpr (by nlinarith [exp_pos (-x)])
   linarith [one_sub_inv_le_log_of_pos (pos h0)]
end Real
variable {E:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {ι:Type*} {K S:Type} [Field K]
theorem Heat.formula (L:Heat ι E K S) {r F} (hf:Good r F):
   Integrable (gain r F) (ν E L.T)∧
     L.U r F=(∫ k,gain r F k ∂ν E L.T):=by
 have:=Geo.geometry
 obtain ⟨μ,hμ,h0,hi,hg,hh⟩:=L.represent hf
 suffices e:μ=ν E L.T by rw [← e]; exact ⟨hi,hg.symm⟩
 have h:Hinge.Transform μ (fun x a=>L.rate ⟨x,-a⟩):=⟨h0,hh⟩
 have dd (a b c:ℝ):a/ b/ c=a/ (b*c):=by ring
 apply h.unique
 · refine ⟨?_,fun x a ha=> ⟨integrable_hinge_ν x ha L.pos,?_⟩⟩
   · have hν:ν E L.T {0}= 0:=le_antisymm
      ((ν_le_Λ _ _ _).trans_eq (Λ_singleton_zero _)) bot_le
     simpa [ae_iff,Set.ofPred_eq_eq_singleton] using hν
   · rw [integral_hinge_ν x ha L.pos]
     simp [Heat.rate,hingeCost,neg_div,dd]
 · intro x
   by_cases hx:x=0
   · simp [Heat.rate,hingeCost,hx]
   have hj:=(integrableOn_Ioi_comp_mul_left_iff
     (fun y=> -Real.log (1-Real.exp (-y))) 0
     (inv_pos.mpr (mul_pos L.pos (norm_pos_iff.mpr hx)))).mpr (by
      rw [mul_zero]; exact kernel_integrable)
   simpa only [Heat.rate,hingeCost,neg_neg,neg_div,dd,inv_mul_eq_div,IntegrableOn]
     using hj.integrable.const_mul ‖x‖
theorem Air.formula (A:Air ι E K S) {t:ι→ℝ} {T:ℝ}
   (hp:0< T) (ht:Tendsto t A.u (𝓝 T)) {r F} (hf:Good r F):
   Integrable (gain r F) (ν E T)∧
    Tendsto (fun i=>thermal (A.price i) (A.site i) (t i) r F) A.u
     (𝓝 (∫ k,gain r F k ∂ν E T)):=
 let L:Heat ι E K S:=⟨A,t,T,hp,ht⟩
 ⟨(L.formula hf).1,(L.formula hf).2 ▸ L.tendsto_thermal hf⟩
def Air.const {W:Finset S→ℝ} {v:AbsoluteValue K ℝ}
  (p:Price W v) (σ:E→ S)
  (h: ∀ x y,p.d (σ x) (σ y)=dist x y):
  Air Unit E K S where
 u:=pure ()
 site:=fun _=>σ
 av:=fun _=>v
 width:=fun _=>W
 price:=fun _=>p
 metric:=fun x y=>by simpa only [h] using tendsto_const_nhds
theorem thermal_formula {W:Finset S→ℝ} {v:AbsoluteValue K ℝ}
   (p:Price W v) (σ:E→ S)
   (h: ∀ x y,p.d (σ x) (σ y)=dist x y)
   {r F} (hf:Good r F) {T} (hp:0< T):
   Integrable (gain r F) (ν E T)∧
     thermal p σ T r F= ∫ k,gain r F k ∂ν E T:=
 let ⟨hi,ht⟩:=(Air.const p σ h).formula hp tendsto_const_nhds hf
 ⟨hi,tendsto_nhds_unique tendsto_const_nhds ht⟩
theorem model_formula {W:Finset E→ℝ} {v:AbsoluteValue K ℝ}
  (p:Price W v) (h: ∀ x y,p.d x y=dist x y)
  {r F} (hf:Good r F):
  model p r F=(↑(∫ k,gain r F k ∂ν E 1):EReal):=by
 rw [← (thermal_formula p id h hf zero_lt_one).2,
  coe_thermal _ hf _ zero_lt_one]
 have e:billPair (id:E→ E) 1=id:=by
  funext p
  simp [billPair]
 rw [e,Finset.image_id]
 rfl
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma gain_le_iff (r:Pair E) (F:Finset (Pair E)) (k:E) (s:ℝ):
  gain r F k≤ s↔ 0≤ s∧
   ∀ p∈ F, ⟪p.site- r.site,k⟫ + p.score- r.score≤ s:=by
 have e (p:Pair E):linear p k 1- linear r k 1=
   ⟪p.site- r.site,k⟫ + p.score- r.score:=by
  rw [inner_sub_left,linear,linear]; ring
 simp [gain,excess,Finset.sup'_le_iff,e]
end RankCircuits.Bose
namespace RankCircuits.Bose.Air
open MeasureTheory Momentum Chip Filter Topology
variable {E:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {ι:Type*} {K S:Type} [Field K]
structure Echo (A:Air ι E K S) (f:ι→ℝ→ℝ) (w:ι→ℝ) (g:E→ℝ):
  Prop where
 doubles: ∃ c, ∀ i,Doubles (f i) (w i) c
 continuous:Continuous g
 integrable (T:ℝ):0< T→ Integrable g (ν E T)
 fixed (t:ι→ℝ) {T:ℝ}:0< T→ Tendsto t A.u (𝓝 T)→
  Tendsto (fun i=>f i (t i)) A.u (𝓝 (∫ k,g k ∂ν E T))
open scoped Classical
variable (A:Air ι E K S)
lemma echo (hd:Doubling S K) {r:Pair E} {F} (h:Good r F):
  A.Echo (fun i t=>thermal (A.price i) (A.site i) t r F)
    (fun i=>A.width i ((sites r F).image (A.site i))) (gain r F) where
 doubles:=
  let ⟨c,hc⟩:=hd r F h
  ⟨c,fun _=>hc _ _⟩
 continuous:=gain_continuous ..
 integrable _ hp:=(A.formula hp tendsto_const_nhds h).1
 fixed _ _ hp ht:=(A.formula hp ht h).2
variable {A} {f f' :ι→ℝ→ℝ} {w w' :ι→ℝ} {g g' :E→ℝ}
namespace Echo
omit [BorelSpace E] in
lemma sub (h:A.Echo f w g) (h' :A.Echo f' w' g'):
  A.Echo (f-f') (w-w') (g-g') where
 doubles:=
  let ⟨_,h⟩:=h.doubles
  let ⟨_,h'⟩:=h'.doubles
  ⟨_,fun i=>(h i).sub (h' i)⟩
 continuous:=h.continuous.sub h'.continuous
 integrable T hp:=(h.integrable T hp).sub (h'.integrable T hp)
 fixed t _ hp ht:=by
  change Tendsto _ _ (𝓝 (∫ k,g k- g' k ∂ν E _))
  rw [integral_sub (h.integrable _ hp) (h'.integrable _ hp)]
  exact (h.fixed t hp ht).sub (h'.fixed t hp ht)
lemma defect_bound (h:A.Echo f w g) {M} (hb: ∀ k, |g k| ≤ M)
  (T:ℝ) (hp:0< T):
  Integrable g (Λ E)∧ |(∫ k,g k ∂ν E T)- (∫ k,g k ∂Λ E)| ≤ M/T:=by
 have hm:=defect_univ_le E T
 have:IsFiniteMeasure (defect E T):=⟨hm.trans_lt ENNReal.ofReal_lt_top⟩
 have hi:Integrable g (defect E T):=
  .of_bound h.continuous.aestronglyMeasurable M (.of_forall hb)
 rw [Λ_eq _ hp,integral_add_measure (h.integrable T hp) hi,sub_add_cancel_left,abs_neg]
 refine ⟨(h.integrable T hp).add_measure hi, ?_⟩
 rw [div_eq_mul_inv]
 refine (norm_integral_le_of_norm_le_const (f:=g) (μ:=defect E T) (.of_forall hb)).trans
  (mul_le_mul_of_nonneg_left ?_ ((abs_nonneg _).trans (hb 0)))
 exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hm).trans_eq (ENNReal.toReal_ofReal (by positivity))
lemma hot (h:A.Echo f w g) (hb: ∃ M, ∀ k, |g k| ≤ M)
  (hw: ∀ᶠ i in A.u,w i=0)
  {t:ι→ℝ} (ht:Tendsto t A.u atTop):
  Integrable g (Λ E)∧Tendsto (fun i=>f i (t i)) A.u (𝓝 (∫ k,g k ∂Λ E)):=by
 obtain ⟨M,hM⟩:=hb
 obtain ⟨c,hc⟩:=h.doubles
 refine ⟨(h.defect_bound hM 1 zero_lt_one).1,Metric.tendsto_nhds.mpr (fun ε hε=> ?_)⟩
 obtain ⟨R,hR,hsmall⟩: ∃ R,0< R∧(2*c+M)/R< ε/2:=
  ((eventually_gt_atTop _).and ((tendsto_const_nhds.div_atTop tendsto_id).eventually_lt_const
    (half_pos hε))).exists
 have split t (h:R≤ t): ∃ s∈ Set.Icc R (2*R), ∃ n:ℕ,t=2^n* s:=by
  obtain ⟨n,h1,h2⟩:=exists_nat_pow_near ((le_div_iff₀ hR).mpr (by simpa)) one_lt_two
    (x:=t/R)
  rw [pow_succ] at h2
  refine ⟨t/2^n,⟨?_,?_⟩,n,by field_simp⟩<;> field_simp at* <;> linarith
 choose! s hs he using fun i (h:R≤ t i)=>split (t i) h
 have hevent:=ht.eventually (eventually_ge_atTop R)
 obtain ⟨T,hT,hlim⟩:=(isCompact_Icc (a:=R) (b:=2*R)).ultrafilter_le_nhds
  (A.u.map s) (le_principal_iff.mpr (hevent.mono hs))
 have hp:=hR.trans_le hT.1
 have tend:=Metric.tendsto_nhds.mp (h.fixed s hp hlim) _ (half_pos hε)
 filter_upwards [tend,hevent,hw] with i hi hti hwi
 obtain ⟨n,en⟩:=he i hti
 have hv:=((hc i).iter n _ (hR.trans_le (hs i hti).1)).trans
  (div_le_div_of_nonneg_left (mul_nonneg zero_le_two (hc i).nonneg) hR (hs i hti).1)
 rw [← en,hwi,zero_mul,sub_zero,← Real.dist_eq] at hv
 have hu:=(h.defect_bound hM T hp).2.trans
  (div_le_div_of_nonneg_left ((abs_nonneg _).trans (hM 0)) hR hT.1)
 rw [← Real.dist_eq] at hu
 refine (dist_triangle4 _ _ _ _).trans_lt
  ((add_lt_add_of_lt_of_le (add_lt_add_of_le_of_lt hv hi) hu).trans ?_)
 rw [add_div] at hsmall
 linarith
end Echo
lemma Echo.pin (h:A.Echo f w g) (hb: ∃ M, ∀ k, |g k| ≤ M)
  {v:ι→ℝ} (c:ℝ)
  (hfv: ∀ T:ℝ,0< T→ ∀ᶠ i in A.u, |f i T- v i| ≤ c/T):
  Tendsto v A.u (𝓝 (∫ k,g k ∂Λ E)):=by
 obtain ⟨M,hM⟩:=hb
 refine Metric.tendsto_nhds.mpr (fun ε hε=> ?_)
 obtain ⟨T,hT,hsmall⟩: ∃ T,0< T∧(c+M)/T< ε/2:=
  ((eventually_gt_atTop _).and ((tendsto_const_nhds.div_atTop tendsto_id).eventually_lt_const
    (half_pos hε))).exists
 have tend:=Metric.tendsto_nhds.mp (h.fixed _ hT tendsto_const_nhds) _ (half_pos hε)
 filter_upwards [tend,hfv T hT] with i hi hv
 have hu:=(h.defect_bound hM T hT).2
 rw [← Real.dist_eq] at hu hv
 rw [dist_comm] at hv
 refine (dist_triangle4 _ _ _ _).trans_lt
  ((add_lt_add_of_lt_of_le (add_lt_add_of_le_of_lt hv hi) hu).trans ?_)
 rw [add_div] at hsmall
 linarith
end Air
end Bose
end RankCircuits
end OAI.NumberTheory
end
end
