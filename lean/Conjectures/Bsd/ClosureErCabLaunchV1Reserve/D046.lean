import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D045
import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D044
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
namespace B053Local
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA
open ShelfModel Transfer Transfer.Prog
universe u v
variable {j b:Stage} {p:Prop} {G:Type u} {A:G→Type v} {I:Obj.{v}} {e:Prog.Env G}
variable {s:Sample→G} {y: ∀ i,A (s i)} {x:I} {f: ∀ t,A t}
private abbrev zm:= @models_empty j
private abbrev zp:= @models_push j G A I e x s y
private abbrev zt:= @rep_readType j G A e s
private abbrev zr {h:Fits G A f e I}:= @rep_read j G A f e I h s
private abbrev zf:= @Prog.fits j G A f e I s
private abbrev zd (w:I) (a:Sample→Type v):= @discharge j b p I w a
private abbrev zx (w:I) (a:Type v):= @dischargeFixed j b p I w a
private abbrev zb:=doneBase j p
private abbrev zc:=doneClose b p
private abbrev zs {C:Type u}:= @rep_std j C
private abbrev zi {C:Sample→Type v} {w: ∀ i,C i}:= @Rep.reidx j I C x w
private abbrev zu (F:G→Type v) {J:Obj.{v}}:=Prog.push G F J
end
end B053Local
open B053Local
open OAI.NumberTheory.RankCircuits.Growth renaming Grow → gr53
section
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open Square Igneous NSA Growth HX
abbrev Igneous.Span (E:EC.Env):=(ProdObj (Facade E) (Actor E))
namespace Archive
variable (z:Archive)
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 400000 in
def scrKey {I:NSA.Obj.{0}} (tag:(Arr (Span z.E) I)):(Arr z.main.coords (ProdObj I Scratch)) :=
 opack fun i:z.main.coords=>
  ipair (tag (ipair (isnd i) (ifst (ifst (isnd (ifst i))))))
   (isnd (isnd (ifst (isnd (isnd (ifst i))))))
def actorTag (E:EC.Env):(Arr (Span E) (Actor E)):=opack fun i:Span E=>isnd i
abbrev rawDeck:=z.main.X hiSlot
def Gobo {I:NSA.Obj.{0}} (tag:(Arr (Span z.E) I)) (x:z.Z.Pt):Prop :=
 ∃ X:z.rawDeck.Flag,
  z.Z.Projects X x∧X.Fits gS ∧
  ∀ a (M:z.realGrid),z.Focused M →
   (∀ i j,z.scrKey tag i≠z.scrKey tag j→M i j=0) →
   (z.projector M).image (X.cut a)≤X.cut a
section
variable {z}
def Pins (pins:z.rawDeck.End→Prop) (u:z.rawDeck.Sub):Prop :=
 ∀ f,pins f→f.image u≤u
structure PinArray (pins:z.rawDeck.End→Prop) (u:Span z.E→z.rawDeck.Sub):Prop where
 legal:Legal u
 pinned (i):Pins pins (u i)
end
class Paver where
 pins:z.rawDeck.End→Prop
 PureCut:z.rawDeck.Sub→Prop
 pave (u:Span z.E→z.rawDeck.Sub):PinArray pins u→z.rawDeck.Sub
 pave_legal:Legal pave
export Paver (pins PureCut pave pave_legal)
variable [z.Paver]
abbrev Pinned:=Pins z.pins
abbrev Pavable:=PinArray z.pins
class PaverOK [z.Ukulele]:Prop where
 pinned {u}:z.PureCut u→z.Pinned u
 pure_top:z.PureCut ⊤
 pure_bot:z.PureCut ⊥
 pave_const (x) (h):z.pave (fun _=>x) h=x
 pave_dim (u hu) :
  (z.pave u hu).dim=ravg fun i=>(u i).dim
 pave_leak (u v hu hv) :
  (z.pave u hu).leak (z.pave v hv)=ravg fun i=>(u i).leak (v i)
 perm {u v hu hv} (p:HPerm (Actor z.E))
   (e: ∀ a i,v (ipair a (p i))=u (ipair a i)) :
  (z.pilotZ (awaken z.E (z.k.pm p))).image (z.pave u hu)=z.pave v hv
 drive {u hu} {I:NSA.Obj.{0}} (tag:(Arr (Actor z.E) I))
   (e: ∀ i j,tag (isnd i)=tag (isnd j)→u i=u j)
   {A:ActorMat z.E} (a:NF.Audition A)
   (supp: ∀ i j,A i j≠0→tag i=tag j) :
  (z.pilotZ (awaken z.E A)).image (z.pave u hu)=z.pave u hu
 project {u hu} {I:NSA.Obj.{0}} (tag:(Arr (Span z.E) I))
   (e: ∀ i j,tag i=tag j→u i=u j)
   {M:z.realGrid} (m:z.Focused M)
   (supp: ∀ i j,z.scrKey tag i≠z.scrKey tag j→M i j=0) :
  (z.projector M).image (z.pave u hu)≤z.pave u hu
def RawBaking (P:z.Z.Pt→Prop):Prop :=
 ∀ (u) (hu:z.Pavable u),(∀ i,z.PureCut (u i)) →
  (∀ i j,isnd i=isnd j→u i=u j) →
   P (z.Z.flashFlag (z.pave u hu))
structure CutRecord (c:XTR.Concert) where
 book:c.Book z.rawDeck
 pure (v l t):z.PureCut ((book.flag v l).cut t)
end Archive
end OAI.NumberTheory.RankCircuits
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth
open Stairs Square
namespace Skylight
variable {r:Aperture} {z:Station} {s:Slot}
def spill (r:Aperture) (s:Slot):(fixed ℝ):=r.w/(s.t*r.p.log)
lemma spill_bound (h:r.Fits z s):0 ≤ spill r s∧spill r s≤1:=by
 have d:=mul_pos s.t_pos r.p.log_pos
 exact ⟨div_nonneg h.ok.width.1 d.le,(div_le_one d).mpr
  ((le_add_of_nonneg_right (mul_nonneg h.ok.2.2.2.2.2.2.1 s.b_pos.le)).trans h.2.2.2)⟩
abbrev part (r:Aperture) (x:(fixed ℝ)):=r.crop r.w (x*r.h)
variable {x y:(fixed ℝ)}
private lemma m53 (h:r.OK z):z.G.Mod r.h:=
 B35.down (z.gaps.2.2.2.1.mono (z.gaps.2.2.2.2.1.trans z.gaps.2.2.2.2.2).le)
  h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2
private lemma x53 (G:Scale) (p:StairFrac x):G.Mod x:=B35.down G.mod_one p.1.le p.2.le
lemma trim (h:r.OK z) (p:StairFrac x):r.CanTrim z r.w (x*r.h) :=
 ⟨h,h.width.1,le_rfl,mul_nonneg p.1.le h.2.2.2.2.2.2.1,
   mul_le_of_le_one_left h.2.2.2.2.2.2.1 p.2.le⟩
lemma depth (h:r.OK z) (p:StairFrac x) :
  (part r x).depth z=z.G.res x*r.depth z:=by
 rw [(trim h p).crop_ok.depth,h.depth]
 exact Scale.res_mul (x53 _ p) (m53 h)
lemma thinner (h:r.Fits z s)
   (p:StairFrac x) (q:StairFrac y) (l:spill r s+y≤x) :
   (part r y).Fits z (s.thin x):=by
 refine ⟨(trim h.ok q).crop_ok,h.live.mono (s.thin_le x),?_,?_⟩
 · simpa [Aperture.Aligned,part,Aperture.crop,Slot.a,Slot.b] using h.aligned
 rw [s.thin_t p,show (s.thin x).b=s.b by simp [Slot.b]]
 change r.w+y*r.h*s.b≤x*s.t*r.p.log
 rw [mul_assoc y,mul_assoc x]
 have d:=mul_pos s.t_pos r.p.log_pos
 apply le_trans _ (mul_le_mul_of_nonneg_right l d.le)
 rw [add_mul,spill,div_mul_cancel₀ _ d.ne']
 exact add_le_add le_rfl (mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left h.ok.width.1).trans h.2.2.2) q.1.le)
def tail (z:Station) (r:Aperture) (x) :=
 (r.chamber z).rollIm ((part r x).depth z)
lemma legal_tail:Legal (tail z):=by
 refine legal_fun fun _ _ v=>plot_fun fun _ a _ x=>?_
 have r:=v.reindex a
 have u:=((((Aperture.legal_mk.map (Aperture.legal_p.map r)).app
  (Aperture.legal_a.map r)).app (Aperture.legal_b.map r)).app (Aperture.legal_w.map r)).app
  (PV.mul x (Aperture.legal_h.map r))
 exact (Obj.legal_rollIm.map ((Aperture.legal_chamber z).map r)).app ((Aperture.legal_depth z).map u)
def pennon (z:Station) (r:Aperture):=ramp (tail z r) (legal_tail.app (legal_all r))
lemma legal_pennon:Legal (pennon z):=by
 refine legal_fun fun I R v=>?_
 exact ((legal_ramp.map ((Aperture.legal_chamber z).map v)).app (legal_tail.map v)).app
  (plot_proof fun i=>legal_tail.app (legal_all (R i)))
lemma ker (h:r.OK z) (p:StairFrac x) :
 (r.trim z r.w (x*r.h)).ker=tail z r x:=(trim h p).trim_depth_ker
lemma spillway (h:r.Fits z s)
  (p:StairFrac x) (q:StairFrac y) (l:spill r s+y≤x) :
  (r.shutter z s).image (z.suffixY s r.p .canon x)≤tail z r y:=by
 have k:=trim h.ok q
 have f:=(k.crop_fits h).shutter_resY (thinner h p q l) (s.thin_le x)
 rw [← ker h.ok q]
 exact move_ker ((k.trim_shutter h).trans f.symm)
def slope (h:r.OK z):Slope (r.chamber z) where
 tail:=tail z r
 legal:=legal_tail.app (legal_all r)
 nested _ _ p q l:=by
  apply rollIm_anti
  rw [depth h p,depth h q]
  exact mul_le_mul_of_nonneg_right ((Scale.res_le_iff (x53 _ p) (x53 _ q)).mpr (AlmostLE.of_le l)) (r.depth_nonneg z)
 fair {x} p:=by
  have k:=trim h p
  rw [← ker h p,ker_dim k.trim_surj,k.crop_ok.dim,h.dim]
  change _-z.G.res (x*r.h*(r.w*r.mass))=_
  rw [mul_assoc x,Scale.res_mul (x53 z.G p) ((m53 h).mul ((h.width.2.mono z.dg35).mul (B35.down z.G.mod_one h.mass.1 h.mass.2)))]
  ring
lemma via (h:r.OK z) (f:(OAI.NumberTheory.RankCircuits.HX.Hom (r.chamber z) (r.chamber z))) :
  (pennon z r).Via f (pennon z r) :=
 (slope h).via (slope h) (fun x _=>by
  show f.image ((r.chamber z).rollIm _)≤_
  rw [Hom.image_rollIm]
  exact Sub.roll_le_rollIm ..)
lemma rolled (h:r.OK z) (t:(fixed ℝ)) :
  ∃ a,(pennon z r).cut t=(r.chamber z).rollIm a :=
 (slope h).follows.all (fun U=> ∃ a,U=(r.chamber z).rollIm a)
  ⟨0,by simp⟩ ⟨_,h.free.kill.symm⟩ (fun _ _=>⟨_,rfl⟩) _
lemma suffix (h:r.OK z) {m:Scale} {a:(fixed ℝ)} (p:0≤a) (d:m.Mod a) (e:z.G.Mod a) :
   Prism.Suffix m r ((pennon z r).scale a e):=by
 change Prism.Suffix m r ((slope h).flag.scale a e)
 refine ⟨((slope h).box.fits (B35.down m.mod_one (by norm_num) (by norm_num))).scale d,?_,fun t=> ?_⟩
 · rw [Flag.ntr_eq,Flag.tr_scale _ _ _,(slope h).fairFlag.tr]
   rw [mul_zero,zero_div,Scale.R.val_zero];exact m.tiny_zero
 rcases p.eq_or_lt with rfl|p
 · rw [Flag.scale_zero,Flag.cut_zero]
   split
   · exact ⟨0,by simp⟩
   · exact ⟨_,h.free.kill.symm⟩
 rw [Flag.cut_scale p]
 exact rolled h _
end Skylight
end OAI.NumberTheory.RankCircuits.Collision
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Bisque
open Square Igneous NSA Growth ScaleSeq HX HX.Obj Archive Tally
variable {z:Archive}
def δ:(fixed ℝ):=(Q 2000000)⁻¹
def steps (i:ℕ):(fixed ℤ) :=
 (Lift.map₂ (fun (w0 w1:ℕ)=>(↑w0:ℤ)*(↑w1:ℤ)) (ScaleSeq.QN i) (ScaleSeq.QN 2000000))
theorem steps_eq (i:ℕ):(steps i:(fixed ℝ))=Q i*Q 2000000:=by
 obtain ⟨j,A,B,u,v⟩:=pair_rep_hy (QN i) (QN 2000000)
 have d:=Lift.rep_map₂ (fun a b:ℕ=>(a:ℤ)*(b:ℤ)) u v
 exact ((phint (α:=ℝ) d).eq_iff (pm (phnat (α:=ℝ) u) (phnat (α:=ℝ) v))).mpr
  (Filter.Eventually.of_forall fun n=>by push_cast;rfl)
theorem steps_pos (i:ℕ):0<steps i:=by
 apply (hintCast_strictMono (α:=ℝ)).lt_iff_lt.mp
 rw [hintCast_zero,steps_eq]
 exact mul_pos (Q_pos _) (Q_pos _)
private theorem delta53:0<δ:=inv_pos.mpr (Q_pos _)
private theorem dmod53 (G:Scale):G.Mod δ:=
 B35.down G.mod_one delta53.le (inv_le_one_of_one_le₀ (VF.N36.one _))
abbrev jumbo:=steps 1240000
abbrev short:=steps 980
abbrev Dust (z:Archive):={x:z.rawDeck.Flag // x.ZOn (-jumbo) jumbo}
namespace Dust
variable (x:Dust z)
def toRaw:=x.val.scale δ (dmod53 _)
def Box (r:(fixed ℤ)):=x.val.ZOn (-r) r
theorem box:x.Box jumbo:=x.property
theorem legal_toRaw:Legal (@toRaw z):=by
 apply legal_fun
 intro I f h
 exact (((Flag.legal_scale.map (legal_auto z.rawDeck I)).app
  (show Plot (fun i=>(f i).val) from h)).app (legal_auto δ I)).app (plot_proof fun _=>dmod53 _)
theorem toRaw_box (i) (b:x.Box (steps i)):x.toRaw.box (Q i):=by
 unfold toRaw
 have h:=b.within
 rw [show ((-steps i:(fixed ℤ)):(fixed ℝ)) = -(steps i:(fixed ℝ)) by rw [hintCast_neg]] at h
 have q:x.val.box (steps i):=h
 have e:max δ 0*steps i=Q i:=by
  rw [steps_eq,max_eq_left delta53.le]
  unfold δ
  have:=Q_pos 2000000
  field_simp
 rw [← e];exact q.scale δ (dmod53 _)
theorem fits:x.toRaw.Fits topS :=
 ⟨_,VF.N36.mq (by decide:1240000≤1260000),x.toRaw_box _ x.box⟩
def valPt:z.Z.Pt:=z.Z.project _ x.fits
theorem legal_valPt:Legal (@valPt z):=by
 apply legal_fun
 intro I f h
 exact ((Arena.Obj.legal_project.map (legal_auto z.Z I)).app
  (legal_toRaw.map h)).app (plot_proof fun i=>(f i).fits)
theorem projects:z.Z.Projects x.toRaw x.valPt :=
 z.Z.projects_project ..
theorem val_box (i) (m:i≤1240000) (b:x.Box (steps i)) :
  x.valPt.box (topS.res (Q i)):=by
 exact z.Z.box_project (VF.N36.mq (m.trans (by decide:1240000≤1260000))) (x.toRaw_box i b)
theorem cut (t):x.toRaw.cut t=x.val.cut (t/δ) :=
 Flag.cut_scale delta53
end Dust
theorem easy: -jumbo≤jumbo :=
 neg_le_self (steps_pos _).le
theorem mbig (z:Archive):z.main.G.Mod jumbo :=
 by
  rw [jumbo,steps_eq]
  exact ((VF.N36.mq (by decide:1240000≤200000000)).mul
   (VF.N36.mq (by decide:2000000≤200000000))).mono VF.N36.camp
theorem mneg (z:Archive):z.main.G.Mod ((-jumbo:(fixed ℤ)):(fixed ℝ)):=by
 rw [show ((-jumbo:(fixed ℤ)):(fixed ℝ)) = -(jumbo:(fixed ℝ)) by rw [hintCast_neg]]
 exact (mbig z).neg
def net (z:Archive):Grain z.main.G :=
 ZSeg.grain _ _ _ easy (mneg z) (mbig z)
def scaled (z:Archive):Grain z.main.G :=
 (net z).map (fun t=>max δ 0*t) (fun _ h=>((dmod53 _).max (Scale.mod_zero _)).mul ((net z).mod h)) (legal_fun fun I _ h=>Lift.plot_map₂ (· * · : ℝ→ℝ→ℝ) (legal_auto _ I) h)
theorem Dust.on_net (x:Dust z):x.val.On (net z) :=
 x.property.on easy (mneg z) (mbig z)
theorem Dust.on (x:Dust z):x.toRaw.On (scaled z) :=
 x.on_net.scale (fun _ h=>Grain.mem_map.mpr ⟨_,h,rfl⟩)
namespace Dust
def null (z:Archive):Dust z :=
 ⟨0,Flag.zOn_zero.mono (neg_nonpos.mpr (steps_pos _).le) (steps_pos _).le⟩
@[simp] theorem val_null:(null z).val=0:=rfl
@[simp] theorem valPt_null:(null z).valPt=0:=by
 have h:=(null z).projects
 simp only [toRaw,val_null] at h
 have e:((0:z.rawDeck.Flag).scale δ (dmod53 _))=0:=by
  apply HX.Obj.Flag.ext; intro t
  simp only [Flag.cut_scale delta53,Flag.cut_zero,
   div_le_iff₀ delta53,zero_mul]
 rw [e] at h
 exact h.uniq (.zero _)
end Dust
end OAI.NumberTheory.RankCircuits.Bisque
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Archive
open Square Igneous NSA Growth HX
variable {z:Archive} {I:NSA.Obj.{0}} {tag:(Arr (Span z.E) I)} {x:z.Z.Pt}
open Arena
theorem Gobo.projected (h:z.Gobo tag x) :
  z.Projected (z.scrKey tag) (z.Zdrop x):=by
 intro M f s
 obtain ⟨X,p,b,i⟩:=h
 have q:=z.Zg.drop_rep (h:=topS) ⟨ScaleSeq.QS_strictMono.monotone (by decide:1000000≤1260000),(inferInstance:Fact (topS<Camp.main.G)).out.le⟩ p b
 exact (q.leak _ q).eq (Arena.Obj.reads_zero _)
  (HX.Obj.Flag.leak_eq_zero _ _ _ fun a=>i a _ f s)
theorem Gobo.walk (h:z.Gobo (actorTag z.E) x):z.walk (z.Zdrop x)=z.Zdrop x:=by
 refine z.walk_fixed h.projected ?_
 have u:Legal (fun i:z.main.coords=>
  ipair (actorTag z.E (ipair (isnd i) (ifst (ifst (isnd (ifst i))))))
   (isnd (isnd (ifst (isnd (isnd (ifst i))))))):=by
  apply legal_fun
  intro P i p
  have a:=legal_isnd.map (legal_ifst.map p)
  have t:=legal_ifst.map (legal_ifst.map a)
  have f:=(legal_ipair.map (legal_isnd.map p)).app t
  have s:=legal_isnd.map (legal_isnd.map (legal_ifst.map (legal_isnd.map a)))
  exact (legal_ipair.map ((legal_ieval_const (actorTag z.E)).map f)).app s
 intro i j e
 unfold scrKey
 rw [opack_apply u i,opack_apply u j]
 unfold actorTag
 rw [opack_apply legal_isnd,opack_apply legal_isnd,isnd_ipair,isnd_ipair,e]
theorem driveActor_of_maps_cut [z.Ukulele] (A:ActorMat z.E) {y X Y}
  (p:z.Z.Projects X x) (q:z.Z.Projects Y y)
  (e: ∀ a,(z.pilotZ (awaken z.E A)).image (X.cut a)=Y.cut a) :
  z.driveActor A x=y:=by
 have g:(z.pilotZ (awaken z.E A)).move X=Y:=HX.Obj.Flag.ext e
 subst Y
 exact (p.act _).eq.symm.trans q.eq
end OAI.NumberTheory.RankCircuits.Archive
end
end
section
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Archive
open Square Igneous NSA Growth HX
variable (z:Archive)
variable {I:NSA.Obj.{0}}
def stringKey (tag:(Arr (Actor z.E) I)):(Arr z.lanes (ProdObj I Scratch)) :=
 opack fun i:z.lanes=>ipair (tag (ifst (ifst (isnd i)))) (isnd (isnd (ifst (isnd (isnd i)))))
def Strung (tag:(Arr (Actor z.E) I)) (U:z.rawDeck.Sub):Prop :=
 ∀ A:z.main.mat,
  z.main.Pass z.scope.w z.scope.double A →
  (∀ i j,A i j≠0→z.stringKey tag i=z.stringKey tag j) →
  (z.main.vx z.scope.w z.scope.double A).image U ≤
   (z.scope.wind z.scope.width).image (U.prod U)
def HasStrings [z.Ukulele]:Prop :=
 ∀ {I:NSA.Obj.{0}} (tag:(Arr (Actor z.E) I)) (U:z.rawDeck.Sub),
  z.Strung tag U → ∀ A:ActorMat z.E,NF.Audition A →
  (∀ i j,A i j≠0→tag i=tag j) →
  (z.packed (awaken z.E A)).image U≤U
end OAI.NumberTheory.RankCircuits.Archive
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Archive
open Square Igneous NSA Growth HX
variable (z:Archive)
def Unblemished (u:z.rawDeck.Sub):Prop :=
 ∃ U,z.main.FineCut U∧z.main.restrict U hiSlot.mu=u
private theorem one_dim:(z.main.V 1).dim=1:=by rw [z.main.dim_V ⟨zero_le_one,z.main.d.mod_one⟩,Scale.res_one]
private theorem one_volume:(z.main.V 1).volumeUnit=1:=by
 rw [HX.Obj.volumeUnit,z.one_dim,max_eq_left]
 apply C38.unit (z.main.gaps_d.1.trans_le z.main.dg35) zero_le_one
 rw [Scale.R.val_one]
 exact fun h=>h (OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.refl _)
theorem rawDeck_dim:z.rawDeck.dim=z.main.G.res hiSlot.mu :=
 z.main.dim_V z.scope.width
theorem rawDeck_volume:z.rawDeck.volumeUnit=z.rawDeck.dim:=by
 rw [z.rawDeck_dim]
 exact z.unit_Zg
variable {c:XTR.Concert}
private theorem norm_adjust (a:z.main.G.R) :
  z.rawDeck.volumeUnit⁻¹*(a*z.main.G.res hiSlot.mu) =
  (z.main.V 1).volumeUnit⁻¹*a:=by
 rw [z.one_volume,inv_one,one_mul,← z.rawDeck_dim,← z.rawDeck_volume,mul_comm a,
  ← mul_assoc,inv_mul_cancel₀ z.rawDeck.volumeUnit_pos.ne',one_mul]
private theorem mu53:hiSlot.mu≤1:=by
 have u:0<wickRatio:=inv_pos.mpr (ScaleSeq.Q_pos _)
 have v:wickRatio≤1:=inv_le_one_of_one_le₀ (VF.N36.one _)
 have e:=(trop_hsqrt wickRatio).2
 rw [max_eq_left u.le] at e
 apply (mul_le_of_le_one_right hiSlot.t_pos.le hiSlot.ell_lt.le).trans
 rw [hiSlot_eq.2.2]
 nlinarith
set_option maxHeartbeats 800000 in
def replayAlbum (d:Album z.main c):XTR.Replay d.book z.rawDeck where
 cut t l a:=z.main.restrict (d.side t l a) hiSlot.mu
 legal:=legal_fun fun _ _ ht=>plot_fun fun _ r _ hl=>plot_fun fun P s _ ha=>
  (z.main.legal_restrict.map (((((d.legal_side.map ht).reindex r).app hl).reindex s).app ha)).app
   (legal_auto hiSlot.mu P)
 v:=by rw [z.one_volume,z.one_dim]
 w:=z.rawDeck_volume.symm
 dim t l a:=by
  rw [← d.cut,(d.good t l a).dim_restrict z.scope.width]
  exact z.norm_adjust _
 leak t l a u k b:=by
  rw [← d.cut,← d.cut,Station.restrict_leak (d.good ..) (d.good ..) hiSlot.mu_pos.le mu53]
  exact z.norm_adjust _
theorem transferredAlbum [Testable (XTR.Lane c.I XTR.lanes)] (d:Album z.main c) :
   ∃ b:c.Book z.rawDeck,∀ t l a,z.Unblemished ((b.flag t l).cut a) :=
 ⟨(z.replayAlbum d).book,fun t l a=>⟨_,d.good t l a,rfl⟩⟩
end OAI.NumberTheory.RankCircuits.Archive
end
end
section
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming Much → pmc
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Bisque
open Igneous NSA Growth ScaleSeq
open Igneous.Radio Ramp
open scoped Rack
variable {E:EC.Env}
set_option synthInstance.maxSize 2048 in
def Bin (E:EC.Env):NSA.Obj:=(Prog.readType _ (fun ρ=>{p:Equiv.Perm (Igneous.Rack.Packet ρ.1.2 ρ.2) // Igneous.Rack.Binned p}) (zu (fun ρ=>EC.Job E) (zu (fun ρ=>Igneous.Rack) Prog.empty Igneous.rack) (Igneous.job E)))
namespace Bin
open NSA.Pin21 hiding ask im ad
open NSA.Pin25
private abbrev env53 (E:EC.Env):=ad (ad start rack) (job E)
instance:Nonempty (Bin E):=by
 refine (ask (env53 E) _).use ?_
 rintro ⟨⟨_,r⟩,j⟩
 exact ⟨1,Rack.binned_one⟩
set_option synthInstance.maxSize 2048 in
instance:HFinite (Bin E):=by
 refine (ask (env53 E) _).use ?_
 rintro ⟨⟨_,r⟩,j⟩
 infer_instance
private theorem routes_inj (r:Rack) :
  Function.Injective (fun u:r.Route=>(u.g:r.Row → r.Row)):=by
 rintro ⟨u,a⟩ ⟨v,b⟩ h
 have:u=v:=Equiv.ext (congrFun h)
 cases this; rfl
private theorem card_std (r:Rack) (j:EC.Job E) :
   Nat.card {p // Rack.Binned (r:=r) (j:=j) p} ≤
   Nat.card ((r.Row → r.Row)×r.Registry j):=by
 let:=Finite.of_injective _ (routes_inj r)
 apply le_trans (b:=Nat.card (r.Route×r.Registry j))
 · apply Nat.card_le_card_of_surjective (fun ux =>
    ⟨Rack.advance ux.2*ux.1.pile j,ux.1,ux.2,rfl⟩)
   rintro ⟨p,u,x,rfl⟩; exact ⟨⟨u,x⟩,rfl⟩
 · rw [Nat.card_prod,Nat.card_prod]
   gcongr
   exact Nat.card_le_card_of_injective _ (routes_inj r)
open NSA.ShelfModel NSA.Lift
private theorem cost53bin:(QS 502).Mod (info (Bin E)):=by
 have h:info (Bin E) ≤ info ((ProdObj ((Arr Row Row)) (Registry E))):=by
  have f:HFinite (Bin E):=inferInstance
  have n:Nonempty (Bin E):=inferInstance
  revert f n
  refine (ask (env53 E) _).use ?_
  rintro ⟨⟨_,r⟩,j⟩ f n
  apply Real.log_le_log (by exact_mod_cast Nat.card_pos)
  exact_mod_cast card_std _ _
 have m:Nonempty ((Arr Row Row)):=by
  refine (ask (ad start Row) _).use ?_
  rintro ⟨_,u⟩;exact ⟨id⟩
 rw [info_prod,info_array] at h
 have a:info Row ≤ hcard Row:=by
  obtain ⟨j,a,h⟩:=exists_rep_hy (hcard Row)
  apply (ple (rep_map Real.log (phnat (α:=ℝ) h)) (phnat (α:=ℝ) h)).mpr
  apply Filter.Eventually.of_forall
  intro t
  cases a t with
  | zero => simp
  | succ n => exact Real.log_le_self (by positivity)
 have c:=B35.down (VF.N36.mq (by decide:451≤502)) (trop_hnatCast (hcard Row)) row_card_bound.le
 have r:(QS 502).Mod (info (Registry E)):=Grow.trans (Much.grow (info_registry E)).weaken (VF.N36.mq le_rfl)
 exact B35.down ((c.mul (B35.down c (info_nonneg Row) a)).add r) (info_nonneg _) h
private theorem size:(pmc 2 (info (Bin E)) (Q 30000)):=by
 have h:=Grow.trans_much (Grow.change (cost53bin (E:=E)) (QS_cmp 502).1) (Q_gap (by decide:502<30000))
 exact fun e=>h e.weaken
set_option synthInstance.maxSize 2048 in
def recode (g:Bin E):HPerm (Packet E):=(Prog.read _ (fun ρ=>Equiv.Perm (Igneous.Rack.Packet ρ.1.1.2 ρ.1.2)) (fun ρ=>ρ.2.1) (zu (fun ρ=>{p:Equiv.Perm (Igneous.Rack.Packet ρ.1.2 ρ.2) // Igneous.Rack.Binned p}) (zu (fun ρ=>EC.Job E) (zu (fun ρ=>Igneous.Rack) Prog.empty Igneous.rack) (Igneous.job E)) g) (HPerm (Igneous.Packet E)) (zc (fun _=>zx Igneous.rack _ (zs Igneous.Rack) (fun _ h4=>zx (Igneous.job E) _ (zs (EC.Job E)) (fun _ h6=>zd g _ (zt (zp (zp zm h4) h6)) (fun r7 _ h9=>zb (zf (zp (zp (zp zm (zi h4 r7)) (zi h6 r7)) h9) (zt (zp (zp zm (zt (zp (zp zm (zi h4 r7)) (zi h6 r7)))) (zt (zp (zp zm (zi h4 r7)) (zi h6 r7))))))))))))
theorem terse (g:Bin E):Terse (recode g):=by
 have b:Terse (Bin E):=brief_readType _ _ _ (brief_push _ _ _ _ _
  (brief_push _ _ _ _ _ brief_empty (brief_rack terseBudget)) (brief_job terseBudget E))
 have h:=terse_info b ((cost53bin (E:=E)).mono (QS_strictMono.monotone (by decide:502≤30000))) g
 exact brief_read _ _ _ _ _ _ (brief_push _ _ _ _ _ (brief_push _ _ _ _ _
  (brief_push _ _ _ _ _ brief_empty (brief_rack terseBudget)) (brief_job terseBudget E)) h)
instance:Testable (Bin E):=by
 apply info_testable
 have d:=(cost53bin (E:=E)).mono (QS_strictMono.monotone (by decide:502≤509999999))
 have h:=(Grow.trans_much (Grow.change d (QS_cmp _).1) (Q_Slack_gap 1)).abs_lt
 rw [abs_of_pos (Slack_positive _)] at h
 exact (le_abs_self _).trans h.le
theorem reindex {p:HPerm (Packet E)} (b:Binned p) :
  ∃ r:HPerm (Bin E),∀ g,recode (r g)=recode g*p:=by
 revert b
 refine (ask (ad (env53 E) p) _).use ?_
 rintro ⟨_,p⟩ b
 exact ⟨⟨fun g=>⟨_,g.property.mul b⟩,fun g=>⟨_,g.property.mul b.inv⟩,
  fun g=>Subtype.ext (mul_inv_cancel_right ..),
  fun g=>Subtype.ext (inv_mul_cancel_right ..)⟩,fun _=>rfl⟩
theorem codon_rule (g:Bin E) (w):codon E (recode g w)=codon E w:=by
 refine (ask (ad (ad (env53 E) g) w) _).use ?_
 rintro ⟨⟨_,g⟩,w⟩
 rcases g with ⟨p,u,x,rfl⟩
 rfl
end Bin
end OAI.NumberTheory.RankCircuits.Bisque
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Bisque
open Square Igneous NSA Growth ScaleSeq HX HX.Obj Archive Tally
variable {z:Archive}
theorem same_spot {A B:z.rawDeck.Flag} {x y}
  (p:z.Z.Projects A x) (q:z.Z.Projects B y)
  {F:z.rawDeck.Frame} (a:F.Code A) (b:F.Code B)
  (h: ∀ i,|a.val i-b.val i| ≤ δ):x=y:=by
 have e:topS.Tiny (δ-(0:topS.R).val):=by
  rw [Scale.R.val_zero,sub_zero]
  intro f
  have k:=Grow.mul f (Grow.refl (Q 2000000))
  rw [δ,one_mul,inv_mul_cancel₀ (Q_pos _).ne'] at k
  exact Q_gap (by decide:1260000<2000000) (Grow.change k (QS_cmp 1260000).1)
 have md:=dmod53 z.main.G
 have l:x≤y.shift 0 :=
  p.le (q.shift e) ((a.le_iff (b.shift δ)).mpr fun i _=>by
    rw [Frame.Code.val_shift]
    linarith only [(abs_le.mp (h i)).2])
 have u:y≤x.shift 0 :=
  q.le (p.shift e) ((b.le_iff (a.shift δ)).mpr fun i _=>by
    rw [Frame.Code.val_shift]
    linarith only [(abs_le.mp (h i)).1])
 exact le_antisymm (by simpa using l) (by simpa using u)
namespace Dust
variable {x y w:Dust z}
theorem of_add (h:w.val=x.val+y.val) :
  w.valPt=x.valPt+y.valPt:=by
 have p:=w.projects
 unfold toRaw at p
 rw [h,Flag.scale_add] at p
 exact p.uniq (x.projects.add y.projects)
open NSA.Transfer NSA.P743Read NSA.ShelfModel in
private theorem floor53 (x:Hy ℝ): (hfloor x:Hy ℝ)≤x ∧ x-(hfloor x:Hy ℝ)≤1:=by
 obtain ⟨j,a,h⟩:=exists_rep_hy x
 have k:Rep j (hfloor x) (λ i=> ⌊a i⌋):=
  Prog.rep_read _ (λ _=>ℤ) (λ u:Root ℝ=> ⌊u.2⌋) _ _
   (Prog.fits _ _ _ _ _ _ (model h) (rep_std j ℤ)) _ (model h)
 have t:=Lift.rep_map (Int.cast:ℤ→ℝ) k
 exact ⟨(predRep₂ (· ≤ ·) t h).mpr (.of_forall λ _=>Int.floor_le _),
  (predRep₂ (· ≤ ·) (mapRep₂ (· - ·) h t) (rep_std j (1:ℝ))).mpr
   (.of_forall λ _=>(Int.fract_lt_one _).le)⟩
private theorem price_round (a c:(fixed ℝ)) (l:0≤c) (u:c≤1) :
  |δ*hfloor (a+c)-δ*a| ≤ δ:=by
 rw [← mul_sub,abs_mul,abs_of_pos delta53]
 apply mul_le_of_le_one_right delta53.le
 obtain ⟨e,f⟩:=floor53 (a+c)
 rw [abs_le]
 constructor <;> linarith
theorem of_halve (u) (h:w.val=x.val.halve y.val u) :
  w.valPt=x.valPt.seg y.valPt (1/2):=by
 have p:=w.projects
 unfold toRaw at p
 rw [h,Flag.halve] at p
 obtain ⟨F,a,b,_⟩:=x.val.frame y.val
 refine same_spot p (x.projects.seg y.projects
  (t:=1/2) (by rw [Scale.R.val_div,Scale.R.val_one,Scale.R.val_ofNat,sub_self]; exact Scale.tiny_zero _))
  ((((a.add b).scale _ _).shift _ _).zfloor.scale _ _)
  ((a.scale _ _).seg (b.scale _ _) _)
  (fun i=> ?_)
 have e:(0:(fixed ℝ))≤1/2:=by norm_num
 simp only [Frame.Code.val_scale,max_eq_left delta53.le,Frame.Code.val_zfloor,
  Frame.Code.val_shift,Frame.Code.val_seg,max_eq_left e,Frame.Code.val_add,
  min_eq_left (by norm_num:(1:(fixed ℝ))/2≤1)]
 rw [show (1-1/2)*(δ*a.val i)+1/2*(δ*b.val i)=δ*(1/2*(a.val i+b.val i)) by ring]
 apply price_round <;> split <;> norm_num
end Dust
end OAI.NumberTheory.RankCircuits.Bisque
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Bisque
open Square Igneous NSA Growth ScaleSeq HX HX.Obj Archive Tally
variable {z:Archive}
abbrev Tooth:={i:ℕ // i≤1240000}
def fine:Tooth:=⟨980,by decide⟩
def big:Tooth:=⟨1240000,le_rfl⟩
namespace Tooth
variable (b:Tooth) (X Y:z.rawDeck.Flag)
def radius:=Q b.val
theorem pos:0<b.radius:=Q_pos _
theorem mod:topS.Mod b.radius:=by
 exact VF.N36.mq (b.property.trans (by decide:1240000≤1260000))
theorem mod' (z:Archive):z.main.G.Mod b.radius:=
 VF.N36.mq (b.property.trans (by decide:1240000≤200000000)) |>.mono z.main.ug35
private theorem large53 (z:Archive):z.main.G.Mod δ⁻¹:=by
 rw [δ,inv_inv]
 exact (VF.N36.mq (by decide:2000000≤200000000)).mono z.main.ug35
private theorem inv53:0<δ⁻¹:=inv_pos.mpr delta53
def lower:=((X.clip b.radius (b.mod' z)).scale δ⁻¹ (large53 z)).zfloor
theorem fits:(b.lower X).ZOn (-(steps b.val)) (steps b.val):=by
 apply Flag.zOn_zfloor
 rw [show ((-steps b.val:(fixed ℤ)):(fixed ℝ)) = -(steps b.val:(fixed ℝ)) by rw [hintCast_neg],
  steps_eq,mul_comm,← show max δ⁻¹ 0=Q 2000000 by rw [max_eq_left inv53.le,δ,inv_inv]]
 exact Flag.box.scale (Flag.clip_box b.pos.le) _ (large53 z)
def chop:Dust z :=
 let a:steps b.val≤jumbo:=by
   apply (hintCast_strictMono (α:=ℝ)).le_iff_le.mp
   show (steps b.val:(fixed ℝ))≤jumbo
   ·
     rw [steps_eq,jumbo,steps_eq]
     exact mul_le_mul_of_nonneg_right (Q_strictMono.monotone b.property) (Q_pos _).le
 ⟨_,(b.fits X).mono (neg_le_neg a) a⟩
theorem legal_chop:Legal (@chop z b):=by
 apply legal_fun
 intro I _ x
 have v:=legal_auto z.rawDeck I
 have p:=(((Flag.legal_clip.map v).app x).app (legal_auto b.radius I)).app (plot_proof fun _=>b.mod' z)
 exact (Flag.legal_zfloor.map v).app ((((Flag.legal_scale.map v).app p).app
  (legal_auto δ⁻¹ I)).app (plot_proof fun _=>large53 z))
theorem pure [z.Ukulele] [z.Paver] [z.PaverOK]
   (h: ∀ t,z.PureCut (X.cut t)) (t):z.PureCut ((b.chop X).val.cut t):=by
 simp only [chop,lower,Flag.cut_zfloor,Flag.cut_scale inv53,Flag.cut_clip]
 split_ifs
 · exact PaverOK.pure_bot
 · exact PaverOK.pure_top
 · exact h _
@[simp] theorem chop_zero:b.chop (0:z.rawDeck.Flag)=Dust.null z:=by
 apply Subtype.ext
 change b.lower (0:z.rawDeck.Flag) = 0
 have c:(0:z.rawDeck.Flag).box b.radius:=by
  constructor
  · intro t p; rw [Flag.cut_zero,if_pos (p.trans (neg_nonpos.mpr b.pos.le))]
  · intro t p; rw [Flag.cut_zero,if_neg (not_le.mpr (b.pos.trans p))]
 rw [lower,c.clip,Flag.zero_scale]
 apply HX.Obj.Flag.ext
 intro t
 rw [Flag.cut_zfloor,Flag.cut_zero,Flag.cut_zero]
 have l:((hceil t:fixed ℝ)≤0)↔t≤0:=by
  simpa only [hintCast_zero] using ((hintCast_le (α:=ℝ) (x:=hceil t) (y:=0)).trans hceil_le)
 simp only [l]
private theorem near53:
  (b.chop X).toRaw.d (X.clip b.radius (b.mod' z)) ^ 2 ≤
  (z.main.G.res δ)^2*z.rawDeck.dim:=by
 let P:=X.clip b.radius (b.mod' z)
 let R:=(b.chop X).toRaw
 obtain ⟨F,u,_,_⟩:=P.frame P
 let c:F.Code R:=((u.scale _ (large53 z)).zfloor.scale _ (dmod53 _))
 have k (i):c.val i≤u.val i∧u.val i≤c.val i+δ:=by
  dsimp only [c]
  rw [Frame.Code.val_scale,Frame.Code.val_zfloor,Frame.Code.val_scale,
   max_eq_left delta53.le,max_eq_left inv53.le]
  obtain ⟨a,d⟩:=Dust.floor53 (δ⁻¹*u.val i)
  have e:δ*(δ⁻¹*u.val i)=u.val i:=by rw [←mul_assoc,mul_inv_cancel₀ delta53.ne',one_mul]
  refine ⟨(mul_le_mul_of_nonneg_left a delta53.le).trans_eq e,?_⟩
  have j:=mul_le_mul_of_nonneg_left d delta53.le
  rw [mul_sub,e,mul_one] at j
  exact sub_le_iff_le_add'.mp j
 have l:R≤P:=(c.le_iff u).mpr fun i _=>(k i).1
 have r:P≤R.shift δ (dmod53 _):=(u.le_iff (c.shift δ (dmod53 _))).mpr fun i _=>(k i).2
 have a:=Arena.Pt.d_sq_chain _ _ _ (Flag.finePt_mono l) (Flag.finePt_mono r)
 refine le_trans (le_add_of_nonneg_right (sq_nonneg _)) (a.trans_eq ?_)
 rw [Flag.finePt_shift,Arena.Pt.d_comm,Arena.Pt.d_shift_sq,Arena.Pt.d_self,
  sub_self,mul_zero,zero_pow (by decide:2≠0),zero_add,zero_add,HX.Obj.mass_fine]
private theorem thirds {G:Scale} {w a c d:G.R} (h: |w| ≤ |a| + |c| + |d|) :
  w^2≤3*(a^2+c^2+d^2):=by
 rw [← sq_abs w,← sq_abs a,← sq_abs c,← sq_abs d]
 apply le_trans (pow_le_pow_left₀ (abs_nonneg _) h 2)
 linarith only [sq_nonneg (|a|-|c|),sq_nonneg (|a|-|d|),sq_nonneg (|c|-|d|)]
theorem change:(b.chop X).toRaw.d (b.chop Y).toRaw^2 ≤
  16*(X.d Y^2+z.main.G.res' δ (dmod53 _)^2*z.rawDeck.dim):=by
 let U:=X.clip b.radius (b.mod' z)
 let V:=Y.clip b.radius (b.mod' z)
 let P:=(b.chop X).toRaw
 let R:=(b.chop Y).toRaw
 have a:=P.finePt.d_triangle U.finePt R.finePt
 have c:=U.finePt.d_triangle V.finePt R.finePt
 rw [Arena.Pt.d_comm V.finePt] at c
 have h:U.d V≤X.d Y:=by
  rw [Flag.d_def,Flag.finePt_clip _ _ b.pos.le,Flag.finePt_clip _ _ b.pos.le]
  exact Arena.Pt.d_clip ..
 have e:P.d R≤X.d Y+P.d U+R.d V:=by
  exact a.trans ((add_le_add_right c _).trans ((add_le_add_right (add_le_add_left h _) _).trans_eq (by ring)))
 apply le_trans (thirds (a:=X.d Y) (c:=P.d U) (d:=R.d V) (by
  simp only [Flag.d,abs_of_nonneg (Arena.Pt.d_nonneg ..)]
  exact e))
 have k:=b.near53 X
 have j:=b.near53 Y
 unfold Scale.res'
 dsimp only [P,U,V,R]
 linarith only [k,j,sq_nonneg (X.d Y),sq_nonneg ((b.chop X).toRaw.d (X.clip b.radius (b.mod' z)))]
theorem error :
  let u:=z.main.G.res' (-b.radius) (b.mod' z).neg
  (b.chop X).toRaw.d X^2≤3*(X.tail 0 u^2+Flag.tail 0 X u^2 +
    z.main.G.res' δ (dmod53 _)^2*z.rawDeck.dim):=by
 dsimp only [Scale.res']
 let U:=X.clip b.radius (b.mod' z)
 let P:=(b.chop X).toRaw
 let a:=z.main.G.res b.radius
 have n:0≤a:=B35.nonneg (b.mod' z) b.pos.le
 have e:U.d X^2 ≤ X.tail 0 (-a)^2+Flag.tail 0 X (-a)^2:=by
  unfold U Flag.d Flag.tail
  rw [Flag.finePt_clip _ _ b.pos.le,Flag.finePt_zero]
  let j:=X.finePt.joint 0
  apply j.stat_le (j.stat_d (j.rep_clip a j.rep_X) j.rep_X)
    (j.stat_add (j.stat_tail (-a) j.rep_X j.rep_zero) (j.stat_tail (-a) j.rep_zero j.rep_X))
  apply j.of_all
  intro x y
  simp only [sub_zero,zero_sub]
  rcases le_total x (-a) with h|h
  · rw [max_eq_right h,min_eq_left (neg_le_self n)]
    rw [max_eq_left (by linarith:0 ≤ -x + -a)]
    exact le_trans (le_of_eq (by ring)) (le_add_of_nonneg_left (sq_nonneg _))
  rw [max_eq_left h]
  rcases le_total x a with k|k
  · rw [min_eq_left k,sub_self,zero_pow (by decide:2≠0)]
    exact add_nonneg (sq_nonneg _) (sq_nonneg _)
  rw [min_eq_right k,max_eq_left (by linarith:0≤x+-a)]
  exact le_trans (le_of_eq (by ring)) (le_add_of_nonneg_right (sq_nonneg _))
 rw [Scale.res_neg]
 have d:P.d X≤P.d U+U.d X:=Arena.Pt.d_triangle ..
 have g:0≤P.d X:=Arena.Pt.d_nonneg ..
 have k:=pow_le_pow_left₀ g d 2
 have m:P.d U^2≤a^0*((z.main.G.res δ)^2*z.rawDeck.dim):=by rw [pow_zero,one_mul];exact b.near53 X
 rw [pow_zero,one_mul] at m
 change P.d X^2≤3*(X.tail 0 (-a)^2+Flag.tail 0 X (-a)^2+(z.main.G.res δ)^2*z.rawDeck.dim)
 nlinarith only [e,k,m,sq_nonneg (P.d U-U.d X),sq_nonneg (P.d U),sq_nonneg (U.d X)]
end Tooth
end OAI.NumberTheory.RankCircuits.Bisque
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Bisque
open Square Igneous NSA Growth ScaleSeq HX HX.Obj Archive Tally
variable {z:Archive}
example:Testable (Span z.E):=inferInstance
example:Nonempty (Span z.E):=inferInstance
example:HFinite (Span z.E):=inferInstance
abbrev Pebble (z:Archive) [z.Paver] :=
 {x:Dust z // ∀ t,z.Pinned (x.val.cut t)}
abbrev Pile (z:Archive) [z.Paver] :=
 {x:Span z.E→Pebble z // Legal x}
namespace Pile
variable [z.Paver]
section
variable (x y:Pile z)
def grain (i:Span z.E):Dust z:=(x.val i).val
theorem legal_grain:Legal (@grain z _):=by
 apply legal_fun
 intro P X hX
 apply plot_fun
 intro I r i hi
 have p:Plot (fun j=>(X (r j)).val):=hX.reindex r
 exact p.app hi
theorem rows (t):z.Pavable (fun i=>(x.grain i).val.cut t) :=
 ⟨legal_fun (fun P f h=>((HX.Obj.Flag.legal_cut.map (legal_auto z.rawDeck P)).app
   (show Plot (fun j=>((x.val (f j)).val).val) from x.property.map h)).app (legal_auto t P)),
   fun i=>(x.val i).property t⟩
def cross (t:(fixed ℝ)):=z.pave _ (x.rows t)
theorem legal_cross:Legal (@cross z _):=by
 apply legal_fun
 intro P X hX
 apply plot_fun
 intro I r t ht
 have c:Plot (fun i:I=>fun j=>((X (r i)).grain j).val.cut (t i)):=by
  apply plot_fun
  intro J u f hf
  have l:=(legal_grain.map ((hX.reindex r).reindex u)).app hf
  exact ((HX.Obj.Flag.legal_cut.map (legal_auto z.rawDeck J)).app
   (show Plot fun j=>((X (r (u j))).grain (f j)).val from l)).app (ht.reindex u)
 exact (z.pave_legal.map c).app (plot_proof fun i=>(X (r i)).rows (t i))
end
variable [z.Ukulele] [z.PaverOK] (x y:Pile z)
theorem leak (t u):(x.cross t).leak (y.cross u)=ravg fun i =>
  ((x.grain i).val.cut t).leak ((y.grain i).val.cut u) :=
 PaverOK.pave_leak ..
theorem mono {t u} (h: ∀ i,(x.grain i).val.cut t≤(y.grain i).val.cut u) :
  x.cross t≤y.cross u:=by
 rw [← Sub.leak_eq_zero,leak]
 simp_rw [fun i=>Sub.leak_eq_zero.mpr (h i)]
 rw [ravg_const]
theorem flat {t} {u} (h: ∀ i,(x.grain i).val.cut t=u) :
  x.cross t=u:=by
 have a (f) (e:f=fun _=>u) (p:z.Pavable f):z.pave f p=u:=by
  subst f; exact PaverOK.pave_const ..
 exact a _ (funext h) _
theorem agrees (t):x.cross (hceil t)=x.cross t :=
 le_antisymm (x.mono x (fun i=>((x.grain i).box.integral t).le))
  (x.mono x (fun i=>((x.grain i).box.integral t).ge))
theorem cuts:Flag.StepCuts (fun n=>x.cross n) (-jumbo) jumbo where
 anti:=fun _ _ h=>x.mono x (fun i=>Flag.antitone _ (hintCast_le.mpr h))
 full:=x.flat (fun i=>(x.grain i).box.within.low le_rfl)
 empty t h:=x.flat (fun i=>(x.grain i).box.within.high (hintCast_lt.mpr h))
private theorem crossInt53:Legal (fun n:fixed ℤ=>x.cross n):=
 legal_fun fun _ _ h=>((legal_cross.app (legal_auto x)).map (Lift.plot_map (fun n:ℤ=>(n:ℝ)) h))
def paved:Dust z :=
 ⟨x.cuts.flag easy (mneg z) (mbig z) x.crossInt53,x.cuts.zOn ..⟩
set_option maxHeartbeats 500000 in
theorem legal_paved:Legal (paved (z:=z)):=by
 apply legal_fun
 intro P X hX
 have s:Plot (fun i:P=>fun n:fixed ℤ=>(X i).cross n):=
  plot_fun fun _ r _ h=>((legal_cross.map (hX.reindex r)).app
   (Lift.plot_map (fun n:ℤ=>(n:ℝ)) h))
 have k:=(((HX.Obj.Flag.StepCuts.legal_flag.map (legal_auto z.rawDeck P)).app
  (legal_auto (-jumbo) P)).app (legal_auto jumbo P)).app s
 exact ((((k.app (plot_proof fun i=>(X i).cuts)).app (plot_proof fun _=>easy)).app
  (plot_proof fun _=>mneg z)).app (plot_proof fun _=>mbig z)).app
  (plot_proof fun i=>(X i).crossInt53)
theorem cut (t):x.paved.val.cut t=x.cross t:=x.agrees t
theorem box {r} (h: ∀ i,(x.grain i).Box r):x.paved.Box r:=by
 refine ⟨x.paved.box.integral,⟨?_,?_⟩⟩
 · intro t a; rw [cut]; exact x.flat (fun i=>(h i).within.low a)
 · intro t a; rw [cut]; exact x.flat (fun i=>(h i).within.high a)
def plant:z.Z.Pt:=x.paved.valPt
theorem legal_plant:Legal (plant (z:=z)):=legal_fun fun _ _ h=>Dust.legal_valPt.map (legal_paved.map h)
theorem plant_box (i) (m:i≤1240000) (b: ∀ a,(x.grain a).Box (steps i)) :
 x.plant.box (topS.res (Q i)):=x.paved.val_box i m (x.box b)
theorem plant_flat {d:Dust z} (e: ∀ i,x.grain i=d) :
  x.plant=d.valPt:=by
 unfold plant; congr 1
 refine Subtype.ext (HX.Obj.Flag.ext fun t=> ?_)
 rw [cut]; exact x.flat (fun i=>by rw [e])
theorem blank (e: ∀ i,x.grain i=Dust.null z):x.plant=0:=by
 rw [x.plant_flat e,Dust.valPt_null]
end Pile
end OAI.NumberTheory.RankCircuits.Bisque
end
end
section
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Ramp
open NSA Growth ScaleSeq Igneous Leaf Igneous.Radio
open scoped Rack
variable (E:EC.Env)
open NSA.Pin21 hiding im ad ask
open NSA.Pin25
private theorem limit53 (i:ℕ):(idx:fixed ℝ)≤Q i/2:=by
 have a:(idx:fixed ℝ)≤hlog (Q 0):=by
  by_contra! h
  apply idx_growth.2.2
  refine ⟨1,?_⟩
  rw [abs_of_pos (logQ_large 0).1,abs_one,mul_one,pow_one]
  exact h.le.trans ((le_abs_self _).trans (le_max_right _ _))
 have b:2*hlog (Q 0)≤Q 0:=by
  by_contra! h
  apply (logQ_large 0).2.2
  refine ⟨2,?_⟩
  rw [abs_of_pos (Q_pos _),abs_one,mul_one]
  have u:hlog (Q 0)≤ max (2:fixed ℝ) |hlog (Q 0)|:=(le_abs_self _).trans (le_max_right _ _)
  exact h.le.trans (by rw [sq];exact mul_le_mul (le_max_left ..) u (logQ_large 0).1.le (by exact le_trans (by norm_num) (le_max_left ..)))
 linarith only [a,b,Q_strictMono.monotone (Nat.zero_le i)]
set_option maxHeartbeats 90000 in
private lemma wideBlob53:Broad (HPerm (Blob E)):=by
 have a:Broad (wordLength E):=
  (((brief_rack wideBudget).has.map₂ Rack.Radio.wordLength (brief_job wideBudget E).has)).brief
 have h:Broad (Button E):=brief_readType _ _ _ (brief_push _ _ _ _ _ brief_empty a)
 have d:Broad (Blob E):=brief_readType _ _ _ (brief_push _ _ _ _ _
  (brief_push _ _ _ _ _ brief_empty h) (Brief.standard wideBudget Bool))
 exact brief_readType _ _ _ (brief_push _ _ _ _ _ (brief_push _ _ _ _ _ brief_empty d) d)
private lemma filt53 {X:NSA.Obj.{0}} [f:HFinite X] (q:IPred X):
   ∃ P:HFinset X,HFinset.card P=hcard (ISub q) ∧ ∀x:X,x∈q→x∈P:=by
 classical
 obtain ⟨j,A,u⟩:=exists_rep_hy X
 obtain ⟨r,Q,h⟩:=(rep_arr u (rep_std _ Prop)).exists_rep q
 obtain ⟨l,_,F⟩:=reindex_of_eventually ((rep_finite (u.reidx r)).mp f.out)
 have d:=(u.reidx r).reidx l
 let L (i):Fintype (A (r (l i))):=by letI:=F i;exact Fintype.ofFinite _
 let Y (i):Finset (A (r (l i))):=by letI:=L i;exact Finset.univ.filter (Q (l i))
 obtain ⟨P,k⟩:=(rep_hFinset d).exists_represented Y
 refine ⟨P,?_,?_⟩
 · refine ((HFinset.rep_card d k).eq_iff (rep_hcard (rep_isubtype d (h.reidx l)))).mpr (.of_forall ?_)
   intro i;letI:=L i;rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
 intro x a
 obtain ⟨t,w,g⟩:=d.exists_rep x
 refine (HFinset.rep_mem (d.reidx t) (k.reidx t) g).mpr ?_
 filter_upwards [(rep_truth (rep_ieval (d.reidx t) (rep_std _ Prop) ((h.reidx l).reidx t) g)).mp a] with i b
 letI:=L (t i)
 exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,b⟩
private lemma logCard53 (n:Hy ℕ) (h:hlog n≤Q 60000000):XTR.precision.Mod (hlog (n+1)):=by
 have t:0≤hlog (n+1)∧hlog (n+1)≤hlog n+hlog 2:=by
  refine (ask (ad start n) _).use ?_
  rintro ⟨_,n⟩
  refine ⟨Real.log_nonneg (by simp),?_⟩
  cases n with
  | zero=>simpa using Real.log_nonneg (by norm_num:(1:ℝ)≤2)
  | succ n =>
   rw [← Real.log_mul (by positivity) (by positivity)]
   apply Real.log_le_log (by positivity)
   push_cast; linarith
 exact B35.down ((VF.N36.mq (by decide:60000000≤502900000)).add (Scale.mod_one _)) t.1
  (t.2.trans (add_le_add h hlog_two.2))
open Classical in
set_option maxHeartbeats 220000 in
theorem ticket_exists :
  ∃ p:XTR.Menu (Button E),
   XTR.precision.Mod (hlog (HFinset.card p+1)) ∧
   (∀ g:HPerm (Blob E),Broad g → g ∈ p):=by
 obtain ⟨q,h,c,_⟩:=wideBudget.capture (Q 60000000) (limit53 _)
  (by rw [wide_scale];exact fun r=>Q_gap (by decide:50000000<60000000) (Grow.change r (QS_cmp _).1))
  (wideBlob53 E)
 obtain ⟨P,e,t⟩:=filt53 q
 refine ⟨P,?_,fun g b=>t _ (c g b)⟩
 rw [e]
 exact logCard53 _ h
def ticket:XTR.Concert where
 I:=Button E
 size:=by
  rw [fin_card]; unfold XTR.precision
  exact Grow.trans (Much.grow (wordLength_bound E)).weaken (VF.N36.mq (by decide:1401000≤502900000))
 menu:=(ticket_exists E).choose
 bound:=(ticket_exists E).choose_spec.1
theorem ticket_wants (g:HPerm (Blob E)) (h:Broad g) :
 g∈(ticket E).menu:=(ticket_exists E).choose_spec.2 g h
theorem ticket_testable:Testable (XTR.Lane (ticket E).I XTR.lanes):=by
 rw [XTR.lanes,← replicas_eq]
 exact inferInstanceAs (Testable (Ear E))
end OAI.NumberTheory.RankCircuits.Ramp
end
end
section
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth HX HX.Obj Square Igneous Freeze VF ScaleSeq Pas Prism Assembly Collision
namespace Collision
def pairPerm {N:ℕ} (b:Bool):Equiv.Perm (Fin N×Bool) :=
 Function.Involutive.toPerm (fun i=>(i.1,b ^^ i.2)) (by intro i; cases b <;> simp)
set_option synthInstance.maxSize 2048 in
def baton (b:Bool):HPerm lane:=(Prog.read _ (fun ρ=>Equiv.Perm ((Fin ρ.2)×Bool)) (fun ρ=>Collision.pairPerm b) (zu (fun ρ=>ℕ) Prog.empty (ScaleSeq.QN 1000000000)) (HPerm Prism.lane) (zc (fun _=>zx (ScaleSeq.QN 1000000000) _ (zs ℕ) (fun _ h3=>zb (zf (zp zm h3) (zt (zp (zp zm (zt (zp (zp zm (zt (zp zm h3))) (zs Bool)))) (zt (zp (zp zm (zt (zp zm h3))) (zs Bool))))))))))
def pass (b:Bool):Stage.Reindex :=
 (Prog.read _ (fun ρ=>((Fin ρ.2)×Bool)→(Fin ρ.2)×Bool) (fun ρ=>fun i=>(i.1,Bool.xor b i.2)) (zu (fun ρ=>ℕ) Prog.empty (ScaleSeq.QN 1000000000)) Collision.Stage.Reindex (zc (fun _=>zx (ScaleSeq.QN 1000000000) _ (zs ℕ) (fun _ h3=>zb (zf (zp zm h3) (zt (zp (zp zm (zt (zp (zp zm (zt (zp zm h3))) (zs Bool)))) (zt (zp (zp zm (zt (zp zm h3))) (zs Bool))))))))))
open Classical in
def active (χ:Window.Color):Bool:=decide (χ≠Window.clear)
def Allowed (z:Archive) (χ:Window.Color):Prop :=
 χ=Window.clear∨χ=z.E.flip
@[simp] theorem active_clear:active Window.clear=false:=by simp [active]
end Collision
namespace Assembly.Cab
variable [PlaceAPI]
variable {z:Archive} (F:Cab z)
def batonZ (b:Bool):=hpInf F.air.mix (zRot (baton b))
def batonMat (b:Bool):=z.hawser.map (F.batonZ b)
def ink (χ:Window.Color):z.main.branch :=
 dye z (F.batonMat (active χ))
def twist (χ:Window.Color) (s:Slot):(z.main.X s).Aut :=
 z.main.pilot s (F.ink χ)
theorem legal_twist (χ):Legal (F.twist χ):=legal_fun fun I _ h=>
 (z.main.legal_pilot.map h).app (legal_auto (F.ink χ) I)
end Assembly.Cab
end OAI.NumberTheory.RankCircuits
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth HX HX.Obj Square Igneous Freeze VF ScaleSeq Pas Prism Assembly Collision
variable [PlaceAPI]
variable {z:Archive} (F:Cab z)
open SQ Eng
namespace Assembly.Recipe
def number (d:Recipe):d.Reg→ℕ
 | none=>0
 | some j=>j.val+1
end Assembly.Recipe
variable (d:Recipe) (q:Strip) (j:d.Reg) {ε:(fixed ℝ)}
namespace Assembly.Cab
def daub (ε:(fixed ℝ)):=F.torch.vertical (F.torch.flag (F.word d q (d.number j) ε))
private theorem cost53 {x r p e s:Hy ℝ}
  (t:(QS 2000).Mod x) (m:Grow 2 r 1) (n:Grow 2 p 1)
  (f:0<e) (k:(Q 2000)⁻¹<e*p^2) (l:1 ≤ s):
  r*x^2/e*(1+1/s)≤Q 29999:=by
 have v:(QS 2000).Mod e⁻¹:=by
  refine Grow.trans (Grow.of_abs_le ?_) ((N36.mq le_rfl).mul ((show (QS 2000).Mod p from n.weaken).pow 2))
  rw [abs_of_pos (inv_pos.mpr f)]
  apply le_trans _ (le_abs_self _)
  rw [←one_div,div_le_iff₀ f]
  rw [←one_div,div_lt_iff₀ (Q_pos _)] at k
  exact k.le.trans_eq (by ring)
 have d:(QS 2000).Mod (1/s):=N36.inv l (Scale.mod_one _)
 rw [div_eq_mul_inv (r*_)]
 have b:=(((show (QS 2000).Mod r from m.weaken).mul (t.pow 2)).mul v).mul
  (((QS 2000).mod_one).add d)
 by_contra! a
 apply (QS_strictMono (by decide:2000<29999)).not_ge
 apply (Scale.of_le (h:=Q_below 29999)).mpr
 exact Grow.trans (Grow.of_abs_le (by rw [abs_of_pos (Q_pos _)];exact a.le.trans (le_abs_self _))) b
set_option maxHeartbeats 650000 in
lemma stub_mod (he:Eps ε) (i) :
  F.torch.stub (F.word d q (d.number j) ε i)≤Q 29999:=by
 rw [word_eq,icomp_apply,Torch.stub_formula]
 have k:=(levelPrice_bound z.E F.torch.level ver).2
 rw [targetPrice_ver] at k
 refine cost53 ?_ (rank_size z.E).2 (primeBase_size z.E).2 F.torch.eta_pos k
  (P743Read.simpleMono (expJ_large 3).1 (expJ_large 3).2)
 have y:=marker_bound d q (d.number j) he.1.le (hpGet F.air.mix i)
 have m:(QS 2000).Mod (ε/std (d.N:ℝ)*std (|(beat d (d.number j):ℝ)|+d.η)):=by
  rw [div_eq_mul_inv,← std_inv]
  exact ((show (QS 2000).Mod ε from he.2.1.weaken).mul ((QS 2000).mod_std _)).mul
   ((QS 2000).mod_std _)
 refine Grow.trans (Grow.of_abs_le ?_) m
 apply le_trans _ (le_abs_self _)
 have u:0<shearBase:=(expU_large 5119).1
 rw [abs_div,abs_of_pos u,div_le_iff₀' u]
 exact y.trans_eq (by ring)
lemma daub_cost (he:Eps ε):(QS 30000).Mod (z.main.price (F.daub d q j ε)):=by
 have h:=(F.torch.flag_signal (F.stub_mod d q j he)).price_st F.torch
 rw [Torch.branch_uniform,Params.priceB_vert] at h
 unfold daub
 have e:=OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much.abs_lt h
 rw [abs_one] at e
 apply B35.down ((N36.mq (by decide:29999≤30000)).add (Scale.mod_one _)) (z.main.price_nonneg _)
 exact sub_le_iff_le_add'.mp ((le_max_left _ _).trans ((le_abs_self _).trans e.le))
end Assembly.Cab
def Assembly.Cab.seal (he:Eps ε):Marker z.main (QS 30000) where
 matrix:=F.daub d q j ε
 cheap:=F.daub_cost d q j he
 atSlot:=F.mark d q (d.number j) ε
 eq_ver h:=F.torch.mast_hom h (F.word_load d q _ _ he)
namespace Assembly.Cab
lemma seal_eq (he:Eps ε) :
 (F.seal d q j he).atSlot=F.mark d q (d.number j) ε:=rfl
lemma main_seal (k:d.Run) (he:Eps ε) (q': Strip) :
  (F.seal d q (some k) he).atSlot=F.mark d q' (k.val+1) ε :=
 F.mark_independent _ _ (k.val+1) _ (Or.inl (by omega)) _
end Assembly.Cab
end OAI.NumberTheory.RankCircuits
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth ScaleSeq Square Igneous Freeze HX HX.Obj VF Pas
variable [PlaceAPI] {z:Archive}
open NSA.Pin21
private theorem pu53 (z:Archive):VF.pin≤z.main.u:=QS_strictMono.monotone (by decide:30000000≤200000000)
private theorem gp53:gS≤VF.pin:=gS_brisk.le.trans brisk_pin.le
private theorem pl53 {s:Slot} (z:Archive) (p:s.Good VF.pin):z.main.Live s:=
 z.main.live (Slot.later35 p.1 (pu53 z))
set_option maxHeartbeats 1200000 in
private theorem bound53 (k:NF) {S:NSA.Obj.{0}} [q:HFinite S] (P:zMat S):
  let A:k.mat S S:=(by refine (im (ad (ad (ad start k) S) P) _).pick ?_;rintro ⟨⟨⟨_,k⟩,S⟩,P⟩;exact icast k.K P)
  0≤NF.price A∧NF.price A≤zHt P:=by
 have v:=q
 revert v
 refine (ask (ad (ad (ad start k) S) P) _).use ?_
 rintro ⟨⟨⟨_,k⟩,S⟩,P⟩ v
 letI:=v
 let:=Fintype.ofFinite S
 exact ⟨rowPrice_nonneg _,(integral_icast _ _).rowPrice_le.trans_eq (icast_zHeight ..)⟩
private theorem pack53 (z:Archive):PackLog (z.main.G.res (Q 1000000)) z.Spect:=by
 have m:z.main.G.Mod (Q 1000000):=(N36.mq le_rfl).mono (gS_G z)
 have e:=Scale.res_approx m
 have n:|Q 1000000-(z.main.G.res (Q 1000000)).val|≤1:=
  le_of_not_ge fun f=>e (Grow.of_abs_le (by rwa [abs_one]))
 have t:=Grow.add (Grow.refl (g:=(z.main.G.res (Q 1000000)).val) 1)
  (K36.same (z.main.G.res (Q 1000000)).val)
 exact Grow.change (Grow.change z.spect_mod (QS_cmp 1000000).1)
  (Grow.trans (K36.rise (Q_pos _).le (by linarith only [(abs_le.mp n).2])) t)
namespace VF.Dawn
variable {o:Output z} (h:Dawn o) {s:Slot}
include h
lemma stableY (hs:s.Good VF.pin):Station.SheetStable pin (o.Y s) :=
 ⟨(h.boxY _).fits (N36.mq (by decide:1100≤30000000)),h.stable hs⟩
lemma loftY (hs:s.Good VF.pin):Loft (o.Y s) where
 le:=gS_G z
 eq:=(z.main.weftOK (Slot.good37 hs (pu53 z))).unit_X
 box:=(h.boxY _).mono (Q_strictMono.monotone (by decide:1100≤1200))
lemma seatY (hs:s.Good VF.pin) {P} (hp:LoadsMat P) (t) :
  HX.LeAt (Scale.eye pin _) (((z.helm s).seat P).image ((o.Y s).cut t)) ((o.Y s).cut t):=by
 rw [z.helm_seat]
 refine h.spectator hs _ ?_ _
 have v:=bound53 z.k P
 have hh:Grow pin.v (zHt P) pencilWidth:=Grow.change hp (N36.mq (by decide:25000000≤30000000))
 have d:=Grow.mul hh (Grow.refl (pencilWidth⁻¹))
 rw [mul_inv_cancel₀ (Q_pos _).ne',←div_eq_mul_inv] at d
 rw [z.main_n,pencilWidthN_cast]
 exact B35.down d (div_nonneg v.1 (Q_pos _).le) (div_le_div_of_nonneg_right v.2 (Q_pos _).le)
set_option maxHeartbeats 700000 in
lemma linenY (hs:s.Good VF.pin):Linen (z.helm s) (o.Y s) where
 toLoft:=h.loftY hs
 fueled:=z.cold_fueled (pl53 z hs)
 log:=pack53 z
 seat _ hp:=Bye.of_cut (h.loftY hs) _ (fun t=>by
  rw [Station.volume_X _ (Slot.good37 hs (pu53 z)),div_eq_mul_inv]
  have r:pin.Mod ((z.main.G.res s.mu).val)⁻¹:=by
   have m:=(Slot.mu35 hs.1).mono (pin_G z)
   have i:=Slot.miMu37 hs
   have a:=B35.resMod (pin_G z) i
   rw [Scale.res_inv m (fun u=>by
    have k:=u.mul_mod (i.mono (pin_G z))
    rw [mul_inv_cancel₀ s.mu_pos.ne'] at k
    exact k (Grow.refl _)),Scale.R.val_inv] at a
   exact a
  have a:=(h.seatY hs hp t).tiny.mul_mod r
  exact fun f=>a (Grow.change f (B35.resMod (pin_G z) (N36.mq (by decide:1000000≤30000000)))))
end VF.Dawn
omit [PlaceAPI] in
lemma Square.Station.SheetStable.move {s:Slot} {g:Scale} {Y:(z.main.X s).Flag}
  (h:Station.SheetStable g Y) {f:(z.main.X s).Aut} (hs:z.main.Live s) (le:g≤z.main.d)
  (hf:Neat f) :
  Station.SheetStable g (f • Y):=by
 rw [Flag.smul_eq]
 obtain ⟨a,ma,ha⟩:=h.fits
 refine ⟨⟨a,ma,ha.move _⟩,fun t=> ?_⟩
 rw [Iso.cut_move]
 exact hf.stable hs le (h.stable _)
namespace Assembly.Cab
variable (F:Cab z) {s:Slot} {p:HParam}
lemma lamp_linen (hs:s.Good VF.pin) (hp:NS p) :
  Linen (z.helm s) (F.lamp s p) :=
 (F.dawn_ret hp).linenY hs
lemma lamp_stable (hs:s.Good VF.pin) (hp:NS p) :
  Station.SheetStable pin (F.lamp s p) :=
 (F.dawn_ret hp).stableY hs
lemma neat_glide (s w):Neat (F.glide s w):=Neat.swing ..
lemma move_stable (hs:s.Good VF.pin) (w) (hp:NS p) :
  Station.SheetStable pin (F.move s w p) :=
 (F.lamp_stable hs hp).move (pl53 z hs) (pin_d z) (F.neat_glide s w)
end Assembly.Cab
end OAI.NumberTheory.RankCircuits
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth HX HX.Obj Square Igneous Freeze VF ScaleSeq Pas Prism Assembly Collision
variable [PlaceAPI]
variable {z:Archive} (F:Cab z)
namespace Assembly.Cab
variable {s:Slot} {p:HParam} {ε:(fixed ℝ)}
private lemma loads53 {S:NSA.Obj.{0}} {M:zMat S} (hm:zHt M=0):LoadsMat M:=by
 unfold LoadsMat
 rw [hm];exact Grow.zero _
private lemma live53 (z:Archive) (hs:s.Good gS):z.main.Live s:=pl53 z (Slot.good37 hs gp53)
private lemma lt53 (z:Archive):gS<z.main.G:=lt_of_lt_of_le gS_brisk (brisk_G z)
lemma base_fits (h:Spot ε p s):(F.base ε p s).Fits gS:=by
 rw [F.base_eq h.eps]
 exact (dawn_fits (F.dawn_ret h.ns) s).scale h.eps.2.2
lemma turn_ready {w:Paint lane} (hw: ∀ i,(Grow 2 (w i) 1)) :
  Pas.Ready F.air.home (tickMany (icomp w (hpGet F.air.mix))) :=
 .tick vol_volLong ((F.air.orth_mix_wing _ _).symm.get.map w)
  (fun i=>by rw [icomp_apply]; exact (hw _).weaken)
lemma turn_fits (hs:z.main.Live s) {w v:Paint lane} (hw: ∀ i,(Grow 2 (w i) 1))
  (hv: ∀ i,(Grow 2 (v i) 1)) {M} (hm:zHt M=0) (hf:Fits M w v) :
  SemiconjBy ((F.board s).seat M) (F.turn s w).hom (F.turn s v).hom :=
 (F.torch.trio hs).gun.fits_move (F.turn_ready hw) (F.turn_ready hv)
  (F.air.orth_mix_wing _ _).symm (loads53 hm) (hf.inf _).tick
lemma venue (hs:s.Good gS):Venue gS (F.board s) where
 small:=lt53 z
 lower:=by
  rw [z.main.dim_X (live53 z hs)]
  have i:=Slot.miMu37 hs
  have d:=Grow.mul i (Grow.refl s.mu)
  rw [inv_mul_cancel₀ s.mu_pos.ne',one_mul] at d
  have e:=Scale.res_approx ((Slot.mu35 hs.1).mono (gS_G z))
  have a:=Much.abs_lt (((Scale.Tiny.mono e (gS_G z)).mul_mod i).mul_mod (B35.twoMod gS))
  rw [abs_one] at a
  have v:=(abs_lt.mp a).2
  rw [mul_right_comm,←div_eq_mul_inv,div_lt_iff₀ s.mu_pos] at v
  have m:Grow 2 (2*(z.main.G.res s.mu).val) (z.main.G.res s.mu).val:=by
   simpa only [one_mul] using B35.twice.mul (Grow.refl (z.main.G.res s.mu).val)
  exact Grow.trans d (Grow.trans (K36.rise s.mu_pos.le (by linarith only [v])) m).weaken
 upper:=by
  rw [z.main.dim_X (live53 z hs)]
  exact B35.resMod (gS_G z) (Slot.mu35 hs.1)
 seats:=⟨PackLog.focus F.air.mix (C38.rise (gS_G z) z.spect_mod),
  ((z.cold_fueled (live53 z hs)).focus F.air.mix).toCovers.slim⟩
lemma hears_lamp (hs:s.Good gS) (hp:NS p) {M:zMat z.Spect} (hm:zHt M=0) :
  Hears gS (F.lamp s p) ((z.helm s).seat M) (F.lamp s p):=by
 refine hears_of_cut (gS_G z) (dawn_fits (F.dawn_ret hp) s)
  (dawn_fits (F.dawn_ret hp) s) ?_
 intro u
 exact ((F.dawn_ret hp).seatY (Slot.good37 hs gp53) (loads53 hm) u).tiny.mono gp53
lemma sound (h:Spot ε p s):(F.stage ε p s).Sound gS:=by
 have hs:=h.good
 have hl:z.main.Live s:=live53 z hs
 let:HFinite z.Spect:=inferInstance
 refine
   { large:=lt_trans (QS_strictMono (by decide:400000<1000000)) (lt53 z)
     covers:=(F.venue hs).seats.covers
     box:=z.main.rampX_box s
     ys:=⟨F.base_fits h,?_⟩
     Ps:=⟨(z.main.rampX_box s).fits (B35.down gS.mod_one (by norm_num) (by norm_num)),?_⟩
     turns:=fun _ _ hw hv _=>F.turn_fits hl hw hv }
 · intro M hm
   change Hears _ (F.base ε p s) ((z.helm s).seat (hpInf F.air.mix M)) (F.base ε p s)
   rw [F.base_eq h.eps]
   exact (F.hears_lamp hs h.ns (le_antisymm ((zHt_inf _ _).trans_eq hm)
     (zHt_nonneg _))).scale h.eps.2.2
 · intro M hm
   exact Hears.via (z.main.rampX_ver hl
     (z.hawser.cheap (P:=hpInf F.air.mix M) (Hawser.fits_of_loads (N36.mq (by decide:25000000≤200000000)) (Grow.refl _)
      ((loads53 hm).inf F.air.mix))))
end Assembly.Cab
end OAI.NumberTheory.RankCircuits
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
namespace HitSide
def depthFactor (n:HitSide) (L H:Slot):(fixed ℝ) :=
 n.pick ((1+L.t/H.t)/(L.a*L.nu))
  ((1+H.t/L.t)/(H.a*H.nu))
theorem depthFactor_lo (L H:Slot) :
 lo.depthFactor L H=(1+L.t/H.t)/(L.a*L.nu):=rfl
theorem depthFactor_hi (L H:Slot) :
 hi.depthFactor L H=(1+H.t/L.t)/(H.a*H.nu):=rfl
theorem legal_depthFactor (n:HitSide):Legal n.depthFactor:=by
 apply legal_fun
 intro I l a
 apply plot_fun
 intro J r h b
 have f {x y:J→Slot} (p:Plot x) (q:Plot y):
    Plot (fun i=>(1+(x i).t/(y i).t)/((x i).a*(x i).nu)):=by
   have t:=Lift.plot_map Stamp.t p
   have i:=Lift.plot_map Stamp.toBand p
   have m:=Lift.plot_map Band.a i
   have u:=Lift.plot_map₂ (·*·) t (Lift.plot_map₂ (·-·)
    (Lift.plot_map (·⁻¹) m) (Lift.plot_map (·⁻¹) (Lift.plot_map Band.b i)))
   exact Lift.plot_map₂ (·/·)
    (Lift.plot_map₂ (·+·) (legal_auto (1:Hy ℝ) J) (Lift.plot_map₂ (·/·) t (Lift.plot_map Stamp.t q)))
    (Lift.plot_map₂ (·*·) m u)
 cases n
 · exact f (a.reindex r) b
 · exact f b (a.reindex r)
theorem depthFactor_pos (n:HitSide) (L H:Slot) :
   0<n.depthFactor L H:=by
 cases n
 · exact div_pos (add_pos zero_lt_one (div_pos L.t_pos H.t_pos)) (mul_pos L.a_pos L.nu_pos)
 · exact div_pos (add_pos zero_lt_one (div_pos H.t_pos L.t_pos)) (mul_pos H.a_pos H.nu_pos)
variable {n:HitSide} {L H:Slot}
private lemma dep53 (s t:Slot) (g:Scale) (a:g.Mod s.t) (b:g.Mod s.t⁻¹)
  (c:g.Mod t.t⁻¹) (d:g.Mod s.ell⁻¹):
  g.Mod ((1+s.t/t.t)/(s.a*s.nu)):=by
 have m:g.Mod s.mu⁻¹:=by rw [Slot.mu,mul_inv];exact b.mul d
 have e:g.Mod (s.a*s.nu)⁻¹:=by
  apply B35.down ((B35.twoMod g).mul m) (inv_pos.mpr (mul_pos s.a_pos s.nu_pos)).le
  rw [← div_eq_mul_inv,inv_eq_one_div,div_le_div_iff₀ (mul_pos s.a_pos s.nu_pos) s.mu_pos,one_mul,←mul_assoc]
  exact ((div_le_iff₀ s.b_pos).mp s.nu_bounds.1).trans (by
   rw [mul_comm s.nu];exact mul_le_mul_of_nonneg_right s.b_le s.nu_pos.le)
 rw [div_eq_mul_inv,div_eq_mul_inv]
 exact (g.mod_one.add (a.mul c)).mul e
theorem Reads.depthFactor_mod {g:Scale} (rd:n.Reads L H g) :
   g.Mod (n.depthFactor L H):=by
 cases n
 · exact dep53 L H g rd.1 rd.2.1 rd.2.2.2.1 rd.2.2.2.2
 · exact dep53 H L g rd.2.2.1 rd.2.2.2.1 rd.2.1 rd.2.2.2.2
theorem Eligible.depth_eq {p:HPrime} (e:n.Eligible L H p) :
   n.depth L H p=n.depthFactor L H*n.dim L H p:=by
 have low:=(n.low_sub L H p).t
 have high:=(n.high_sub L H p).t
 unfold depth hitDepth dim
 cases n
 · rw [e.align.dim_low,e.align.left,depthFactor_lo,lo_low,high]
   field_simp [L.nu_pos.ne',L.a_pos.ne',p.num_pos.ne',H.t_pos.ne']
 · rw [depthFactor_hi,hi_high,hitDim,low]
   field_simp [H.nu_pos.ne',H.a_pos.ne',L.t_pos.ne']
   ring
theorem depthFactor_mu (L H:Slot) :
  gr53 (2) (lo.depthFactor L H*L.mu-1) (lo.error L H):=by
 have i:1 ≤ L.mu/(L.a*L.nu)∧L.mu/(L.a*L.nu)≤1+2*L.ell:=by
  constructor
  · rw [le_div_iff₀ (mul_pos L.a_pos L.nu_pos),one_mul,mul_comm]
    exact (le_div_iff₀ L.a_pos).mp L.nu_bounds.2
  · rw [div_le_iff₀ (mul_pos L.a_pos L.nu_pos),← mul_assoc]
    apply le_trans (b:=L.b*L.nu)
    · rw [mul_comm];exact (div_le_iff₀ L.b_pos).mp L.nu_bounds.1
    · apply mul_le_mul_of_nonneg_right _ L.nu_pos.le
      nlinarith only [L.rel_width.2,mul_le_mul_of_nonneg_right L.b_le L.ell_pos.le]
 rw [depthFactor_lo,div_mul_eq_mul_div,mul_div_assoc]
 simp only [error,lo_nar,lo_wide]
 have l:0<L.t/H.t:=div_pos L.t_pos H.t_pos
 have h:0<H.t/(hitRatio L H*L.t):=div_pos H.t_pos (mul_pos (div_pos H.a_pos L.a_pos) L.t_pos)
 have q:0≤(hsqrt (hsqrt (hitRatio L H)))⁻¹/L.ell:=
  div_nonneg (inv_nonneg.mpr (trop_hsqrt _).1) L.ell_pos.le
 have f:L.ell≤L.ell/H.ell:=(le_div_iff₀ H.ell_pos).mpr (mul_le_of_le_one_right L.ell_pos.le H.ell_lt.le)
 refine ⟨2,?_⟩
 rw [abs_of_nonneg (sub_nonneg.mpr (one_le_mul_of_one_le_of_one_le (by linarith only [l]) i.1))]
 rw [abs_of_pos (show (0:Hy ℝ)<2 from zero_lt_two),max_self]
 have k:L.mu/(L.a*L.nu) ≤ 3:=by linarith only [i.2,L.ell_lt]
 nlinarith only [i.2,l,h,q,f,L.ell_pos,mul_le_mul_of_nonneg_left k l.le,le_abs_self
  (L.ell/H.ell+L.t/H.t+H.t/(hitRatio L H*L.t)+(hsqrt (hsqrt (hitRatio L H)))⁻¹/L.ell)]
end HitSide
namespace Station.LensCross
variable {z:Station} {g:Scale} {n:HitSide} {L H:Slot} {S:HFinset hPrimes}
variable (lc:z.LensCross n L H S)
include lc
theorem depth_eq {p:HPrime} (hp:p∈S) :
  z.G.res (n.depth L H p) =
   z.G.res (n.depthFactor L H)*(z.lensObj n L H p).dim:=by
 have dG:z.d≤z.G:=z.dg35
 rw [(lc.hit hp).depth_eq,lc.dim_lensObj hp]
 exact Scale.res_mul (lc.reads.depthFactor_mod.mono dG) ((lc.dim_mod hp).1.mono dG)
theorem depth_pos {p:HPrime} (hp:p∈S):0<z.G.res (n.depth L H p):=by
 have t:=lc.pairing hp
 let A:=n.low L H p
 let B:=n.high L H p
 have b:B.Good z.d:=(t.good le_rfl (lc.reads.hit (lc.hit hp))).2
 have a:z.d.Mod (B.t+A.t)⁻¹:=
  B35.down b.2.1 (inv_pos.mpr (add_pos B.t_pos A.t_pos)).le (inv_anti₀ B.t_pos (le_add_of_nonneg_right A.t_pos.le))
 have l:z.d.Mod p.log⁻¹:=B35.down (B35.twoMod _) (inv_pos.mpr p.log_pos).le
  (by rw [inv_le_iff_one_le_mul₀ p.log_pos];linarith only [p.log_bounds.1])
 have k:z.d.Mod (n.depth L H p)⁻¹:=by
  change z.d.Mod (hitDepth A B p)⁻¹
  rw [hitDepth,inv_div,div_eq_mul_inv,mul_inv]
  exact b.1.1.mul (a.mul l)
 have m:z.G.Mod (n.depth L H p):=t.depth_mod.mono z.dg35
 have u:0<n.depth L H p:=hitDepth_pos A B p
 have q:=(Scale.res_le_iff z.G.mod_zero m).mpr (AlmostLE.of_le u.le)
 rw [Scale.res_zero] at q
 apply lt_of_le_of_ne q
 intro h
 have e:=Scale.res_mul m (k.mono z.dg35)
 rw [mul_inv_cancel₀ u.ne',Scale.res_one,← h,zero_mul] at e
 exact one_ne_zero e
variable [z.G.Light S]
open Tally
omit lc in
private theorem high53 {g G:Scale} {x:Hy ℝ} (a:0<x) (b:G.Mod x) (c:G.Mod x⁻¹):
  gr53 g.v x (G.res x).val:=by
 have e: G.Tiny (x-(G.res x).val):= Scale.res_approx b
 have m:=(e.mul_mod c)
 have d:=((Grow.trans_much (by
   simpa only [one_mul] using Grow.mul (Grow.weaken B35.twice (g:=G.v))
    (Grow.refl (g:=G.v) ((x-(G.res x).val)*x⁻¹))) m).abs_lt)
 rw [abs_one,←mul_assoc,← div_eq_mul_inv,abs_div,abs_of_pos a] at d
 have l:2*(x-(G.res x).val)<x:= (le_abs_self _).trans_lt (by simpa using (div_lt_iff₀ a).mp d)
 have r:gr53 g.v ((G.res x).val+(G.res x).val) (G.res x).val:=
  (Grow.refl _).add (Grow.refl _)
 exact (Grow.of_abs_le (by
  rw [abs_of_pos a]
  exact (show x≤(G.res x).val+(G.res x).val by linarith only [l]).trans (le_abs_self _))).trans r
set_option maxHeartbeats 520000 in
theorem sum_tiny (gd:g≤z.d) (f:HPrime→z.G.R)
   (h: ∀ p:HPrime,p∈S→OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (g.v) ((f p).val) (n.dim L H p))
   (lf:Legal f:=by solve_by_elim [legal_auto]) :
   OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (g.v) ((Scale.sumOn S f).val) (hitVolume L H):=by
 let y:HPrime→z.G.R:=fun p=>(z.lensObj n L H p).dim
 have l:Legal y:=legal_fun fun I p w=>HX.Obj.legal_dim.map
   ((((z.legal_lensObj n).map (legal_auto L I)).app (legal_auto H I)).app w)
 have w (p:HPrime) (hp:p∈S):TotLittle (z.G.res g.v) (f p) (y p):=by
   refine ⟨Or.inr ?_,HX.Obj.dim_nonneg _⟩
   intro e
   apply h p hp
   have i:=lc.dim_mod hp
   have k:= (C38.changeG (gd.trans z.dg35)).mp e
   dsimp [y] at k
   rw [lc.dim_lensObj hp] at k
   exact Grow.trans (high53 (n.dim_pos L H p) (i.1.mono z.dg35) (i.2.mono z.dg35)) k
 have r:TotLittle (z.G.res g.v) (Scale.sumOn S f) (Scale.sumOn S y):=by
   letI:=z.G.count_slim S
   unfold Scale.sumOn
   rcases reval_cone_pair (G:=z.G) (f:=f) (g:=y) (HMeasure.count S) lf l with ⟨a,b⟩|t
   · rw [a,b];exact (TotLittle.cone _).zero
   obtain ⟨i,u,j,v,a,b,p,q,_,e,d⟩:=t
   rw [HMeasure.supp_count] at u v
   rw [e,d]
   exact (TotLittle.cone _).add ((TotLittle.cone _).scale p (w i u)) ((TotLittle.cone _).scale q (w j v))
 have d:gr53 g.v (Scale.sumOn S y).val (hitVolume L H):=by
   have k:=lc.volume_total
   have c:=Grow.mul (Grow.refl (g:=2) (hitVolume L H)) lc.small.grow
   rw [mul_one] at c
   have b:gr53 2 ((Scale.sumOn S y).val-hitVolume L H) (hitVolume L H):=k.trans c
   simpa only [sub_add_cancel] using (b.add (Grow.refl _)).weaken (g:=g.v)
 rcases r.1 with r|r
 · rw [r,Scale.R.val_zero]
   exact fun e=>(mul_pos L.nu_pos H.mu_pos).ne' (Grow.eq_zero e)
 intro a
 exact r ((C38.changeG (gd.trans z.dg35)).mpr (d.trans a))
theorem sum_tiny_depth (gd:g≤z.d) (rd:n.Reads L H g)
  (f:HPrime→z.G.R)
  (h: ∀ p:HPrime,p∈S→OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (g.v) ((f p).val) ((z.G.res (n.depth L H p)).val))
  (lf:Legal f:=by solve_by_elim [legal_auto]) :
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (g.v) ((Scale.sumOn S f).val) (hitVolume L H):=by
 refine lc.sum_tiny gd f ?_ lf
 intro p hp
 have b:g.Mod ((z.G.res (n.depth L H p)).val/n.dim L H p) :=
  (lc.pairing hp).res_depth_ratio gd (rd.hit (lc.hit hp))
 have u:=Grow.mul b (Grow.refl (g:=g.v) (n.dim L H p))
 rw [div_mul_cancel₀ _ (n.dim_pos L H p).ne',one_mul] at u
 exact (h p hp).trans_grow u
end Station.LensCross
end OAI.NumberTheory.RankCircuits.Square
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Pas
open NSA Growth Square Igneous Freeze HX HX.Obj
lemma Across.push {G:Scale} {κC:HX.Sig G} {C:HX G κC} {X Y:C.Obj} {f:(OAI.NumberTheory.RankCircuits.HX.Hom X Y)}
  {a b} (h:Across f a b) (hf:f.Surjective) (F:X.Flag) :
  hf.push (a • F)=b • hf.push F:=by
 rw [Flag.smul_eq,Flag.smul_eq]
 apply HX.Obj.Flag.ext; intro t
 rw [Hom.Surjective.cut_push,Iso.cut_move,Iso.cut_move,Hom.Surjective.cut_push,
  ← Hom.image_comp,h.eq,Hom.image_comp]
variable {z:Archive}
abbrev SlotDriver (z:Archive):=(s:Slot)→(z.main.X s).Aut
abbrev DeckDriver (z:Archive):=(p:HPrime)→(X:z.main.H.Obj)→Deck z p X→X.Aut
structure Convoy (w:DeckDriver z):Prop where
 regular:Legal w
 across {p X Y} {K:Deck z p X} {L:Deck z p Y} {f} :
  K.Link L f→Across f (w p X K) (w p Y L)
structure Caravan (u:SlotDriver z) (w:DeckDriver z):Prop
  extends Convoy w where
 coldReg:Legal u
 cabin {s t f}:CabinLink z f→Across f (u s) (u t)
 taxi {s p m} (d:Landing z s p m):d.Taxi (u s) (w p _ d.deck)
variable {u v:SlotDriver z} {w w': DeckDriver z}
namespace Convoy
lemma one (z:Archive):Convoy (z:=z) fun _ _ _=>1 :=
 ⟨legal_fun fun _ _ hp=>plot_fun fun _ r _ hx=>plot_fun fun I t _ hk=>
   Iso.legal_one.map (hx.reindex t),fun _=>Across.one _⟩
lemma mul (h:Convoy w) (k:Convoy w') :
   Convoy fun p X K=>w p X K*w' p X K :=
 ⟨legal_fun fun _ _ hp=>plot_fun fun _ r _ hx=>plot_fun fun I t _ hk=>
   ((Iso.legal_mul.map (hx.reindex t)).app
    ((((h.regular.map hp).reindex r).app hx).reindex t |>.app hk)).app
    ((((k.regular.map hp).reindex r).app hx).reindex t |>.app hk),fun i=>(h.across i).mul (k.across i)⟩
lemma inv (h:Convoy w) :
   Convoy fun p X K=>(w p X K)⁻¹ :=
 ⟨legal_fun fun _ _ hp=>plot_fun fun _ r _ hx=>plot_fun fun I t _ hk=>
   (Iso.legal_inv.map (hx.reindex t)).app
    ((((h.regular.map hp).reindex r).app hx).reindex t |>.app hk),fun i=>(h.across i).inv⟩
lemma retag [PlaceAPI] (h:Convoy w) (j) :
   Convoy fun p X K=>w p X (K.retag j) :=
 ⟨legal_fun fun _ _ hp=>plot_fun fun _ r _ hx=>plot_fun fun I t _ hk=>
   ((((h.regular.map hp).reindex r).app hx).reindex t).app
    (((((Deck.legal_retag.map ((hp.reindex r).reindex t)).app (hx.reindex t)).app hk).app
     (legal_auto j I))),fun i=>h.across (i.retag j)⟩
end Convoy
namespace Caravan
variable {s:Slot} {p:HPrime}
lemma neat (h:Caravan u w) (s):Neat (u s) :=
 fun _ i=>h.cabin i
end Caravan
end OAI.NumberTheory.RankCircuits.Pas
namespace OAI.NumberTheory.RankCircuits
open Pas
open NSA Growth Square Igneous Freeze HX HX.Obj
variable {z:Archive} {s:Slot} {p:HPrime}
abbrev Igneous.Freeze.Landing.vaultDeck (d:Landing z s p .canon) (e) :
  Deck z p (z.main.vault s p e) :=
 d.vlDeck e
end OAI.NumberTheory.RankCircuits
namespace OAI.NumberTheory.RankCircuits.Pas
open NSA Growth Square Igneous Freeze HX HX.Obj
variable {z:Archive}
variable {u v:SlotDriver z} {w w': DeckDriver z}
namespace Caravan
variable {s:Slot} {p:HPrime}
lemma engrave (h:Caravan u w)
  (d:Landing z s p .canon) (e) (F:(z.main.X s).Flag) :
  z.main.engrave s p e (u s • F) =
   w p _ (d.vaultDeck e) • z.main.engrave s p e F:=by
 unfold Station.engrave
 rw [(h.taxi d).dy]
 exact (h.across (d.link_vl e)).push _ _
lemma mul (h:Caravan u w) (k:Caravan v w') :
   Caravan (fun s=>u s*v s) (fun p X K=>w p X K*w' p X K) :=
 ⟨h.toConvoy.mul k.toConvoy,
   legal_fun fun _ _ hs=>((Iso.legal_mul.map (z.main.legal_X.map hs)).app
    (h.coldReg.map hs)).app (k.coldReg.map hs),
   fun i=>(h.cabin i).mul (k.cabin i),fun d=>(h.taxi d).mul (k.taxi d)⟩
lemma inv (h:Caravan u w) :
   Caravan (fun s=>(u s)⁻¹) (fun p X K=>(w p X K)⁻¹) :=
 ⟨h.toConvoy.inv,legal_fun fun _ _ hs=>(Iso.legal_inv.map (z.main.legal_X.map hs)).app (h.coldReg.map hs),
   fun i=>(h.cabin i).inv,fun d=>(h.taxi d).inv⟩
lemma one (z:Archive) :
  Caravan (z:=z) (fun _=>1) (fun _ _ _=>1):=by
 refine ⟨.one _,legal_fun fun _ _ hs=>Iso.legal_one.map (z.main.legal_X.map hs),fun _=>Across.one _,fun d=> ?_⟩
 exact (z.main.home _ _).spec_id d.prime
theorem legal_vaultDeck :
 Legal (@Landing.vaultDeck z):=legal_fun fun _ _ hs=>plot_fun fun I r _ hp=>
  ((Landing.legal_vlDeck.map (hs.reindex r)).app hp).app (legal_auto Mode.canon I)
variable (T:Torch z) {k:Steps z}
lemma wind {a} (ha:Safe a) :
   Caravan (fun s=>T.cold s a) (fun _ _ K=>K.wind T a) :=
 ⟨⟨legal_fun fun _ _ hp=>plot_fun fun _ r _ hx=>plot_fun fun I t _ hk=>
   (((((Deck.legal_wind T).map ((hp.reindex r).reindex t)).app (hx.reindex t)).app hk).app (legal_auto a I)),
   fun h=>h.wind T a⟩,legal_fun (fun I _ hs=>(T.legal_cold.map hs).app (legal_auto a I)),fun h=>h.cold T a,fun d=>d.taxi_cold T ha⟩
lemma gun (hk:LoadsRaw k) :
  Caravan (fun s=>T.gun s k) (fun _ _ K=>K.gun T k) :=
 wind T (hk.safe_rock T)
lemma mast (hk:LoadsRaw k) :
  Caravan (fun s=>T.mast s k) (fun _ _ K=>K.mast T k) :=
 wind T (hk.safe_flag T)
variable {n:(fixed ℕ)} {x:HP z.Spect (HFin n)}
lemma roll (hk:Ready x k) :
   Caravan (fun s=>T.roll s x k) (fun _ _ K=>K.roll T x k) :=
 ⟨⟨legal_fun fun _ _ hp=>plot_fun fun _ r _ hx=>plot_fun fun I t _ hk=>
   ((((((Deck.legal_roll T).map ((hp.reindex r).reindex t)).app (hx.reindex t)).app hk).app
     (legal_auto n I)).app (legal_auto x I)).app (legal_auto k I),
    fun h=>h.roll T x k⟩,legal_fun (fun I _ hs=>
     (((T.legal_roll.map hs).app (legal_auto n I)).app (legal_auto x I)).app (legal_auto k I)),fun h=>h.roll T x k,fun d=>d.taxi_roll T hk⟩
lemma swing {w} (hw:Ready x (tickMany w)) :
  Caravan (fun s=>T.swing s x w) (fun _ _ K=>K.swing T x w) :=
 roll T hw
end Caravan
end OAI.NumberTheory.RankCircuits.Pas
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Por
open Growth NSA St MeasureTheory Velo
open Square ScaleSeq Igneous HX
variable {ξ ε:(fixed ℝ)} {s t:Slot}
open NSA.Pin21 hiding im ad ask
open NSA.Pin25 NSA.Transfer NSA.Transfer.Prog
private lemma ratio53 {x d:Hy ℝ} (u:Size x d):d≠0:=by
 rintro rfl
 obtain ⟨n,k⟩:=u.2.1
 rw [abs_zero,mul_zero,abs_of_pos u.1] at k
 exact u.1.not_ge k
private lemma rev53 {x d:Hy ℝ} (u:Size x d) {g:Scale} (p:g.Mod d⁻¹):g.Mod x⁻¹:=by
 have t:=Grow.mul (Grow.weaken u.2.2 (g:=g.v)) (Grow.refl (x⁻¹*d⁻¹))
 have e:=ratio53 u
 rw [← mul_assoc x,mul_inv_cancel₀ u.1.ne',one_mul,mul_left_comm d,mul_inv_cancel₀ e,mul_one] at t
 exact Grow.trans t p
private lemma joint53 {a b c d:Hy ℝ} (u:Size a b) (v:Size c d):Size (a*c) (b*d):=
 ⟨mul_pos u.1 v.1,u.2.1.mul v.2.1,u.2.2.mul v.2.2⟩
private lemma slot53 {s:Slot} (a:Size s.a 1) (b:Size s.t ε) (e:gr53 2 ε 1) (g:Scale):s.Mod g:=
 ⟨a.2.1.weaken,a.2.2.inv_bounded.weaken,(b.2.1.trans e).weaken⟩
private lemma sizeStd53 {v:Hy ℝ} (p:0 < v) (r:ℝ) (e:v=std r):Size v 1:=by
 have h:gr53 2 v⁻¹ 1:=by rw [e,← std_inv];exact grow_std _
 have b:=h.mul (Grow.refl v)
 rw [inv_mul_cancel₀ p.ne',one_mul] at b
 exact ⟨p,e.symm ▸ grow_std r,b⟩
lemma Sector.live (h:Sector ξ ε s) (e:gr53 (2) (ε) (1)) (z:Station) :
 z.Live s:=z.live (slot53 h.1 h.2.2 e _)
lemma Sector.good (h:Sector ξ ε s) (e:gr53 (2) (ε) (1)) {g:Scale}
 (he:g.Mod ε⁻¹) (hx:g.Mod ξ⁻¹):s.Good g:=⟨slot53 h.1 h.2.2 e _,rev53 h.2.2 he,rev53 h.2.1 hx⟩
namespace Grove
def Zone (r:Grove):Prop :=
 Size r.a 1∧r.a<r.b∧r.b≤2*r.a
lemma num_eq (r:Grove):r.p.num=std (r.prime.val:ℝ):=by
 unfold p
 refine (ask start _).use ?_
 rintro _;rfl
lemma log_eq (r:Grove):r.p.log=std (Real.log r.prime.val):=by
 unfold p
 refine (ask start _).use ?_
 rintro _;rfl
lemma num (r:Grove):Size r.p.num 1:=sizeStd53 r.p.num_pos _ r.num_eq
lemma log (r:Grove):Size r.p.log 1:=sizeStd53 r.p.log_pos _ r.log_eq
lemma power (r:Grove) (n:ℤ):Size (r.p.num^n) 1:=by
 have e:r.p.num^n=std ((r.prime.val:ℝ)^n):=by
  rw [r.num_eq,std_zpow]
 exact sizeStd53 (zpow_pos r.p.num_pos n) _ e
lemma has (r:Grove) (z:Archive):z.main.Has r.p :=
 (z.main_primes _).mpr (by
  have h:=(Grow.trans_much r.num.2.1 (Q_large 100000000).2).abs_lt
  simpa only [abs_of_pos r.p.num_pos,abs_of_pos (Q_pos _)] using h.le)
variable {r:Grove}
lemma Well.zone (h:r.Well ξ) (x:OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (ξ) (1)):r.Zone:=by
 refine ⟨h.1,h.2.1,?_⟩
 have l:r.ell ≤ std (Real.log 2):=by
  have l0:0 < std (Real.log 2):=by rw [← std_zero,std_lt];positivity
  have k:gr53 2 1 (std (Real.log 2)):= (sizeStd53 l0 _ rfl).2.2
  have u:=((h.2.2.2.1.trans_much x).trans_grow k).abs_lt.le
  simpa only [abs_of_pos h.2.2.1,abs_of_pos l0] using u
 unfold ell at l
 have p:=h.1.1
 have q:=p.trans h.2.1
 generalize r.a=a,r.b=b at *
 revert p q l
 refine (ask (ad (ad start a) b) _).use ?_
 rintro ⟨⟨_,a⟩,b⟩ l p q
 have va:0 < (a:ℝ):=by assumption
 have vb:0 < (b:ℝ):=by assumption
 apply (div_le_iff₀ va).mp
 exact (Real.log_le_log_iff (by positivity) (by norm_num)).mp (by assumption)
lemma Zone.ok (hz:r.Zone) {w h} (W:Size w ε) (H:Size h ε)
   (e:gr53 (2) (ε) (1)) (z:Archive):(r.pane w h).OK z.main:=by
 unfold Aperture.OK pane
 dsimp only
 refine ⟨r.has _,hz.1.1,hz.2.1.le,hz.2.2.trans ?_,W.1.le,?_,H.1.le,?_⟩
 · rw [mul_comm]
   exact mul_le_mul_of_nonneg_left r.p.num_two_le hz.1.1.le
 · have d:=z.main.d
   have l:= (B35.far (g:=z.main.u) (W.2.1.trans e).weaken (Scale.lt_def.mp z.main.gaps_d.1) z.main.d.v_pos).le
   exact l.trans (le_self_pow₀ (one_le_two.trans z.main.d.two_le) (by decide))
 · have k:=(Grow.trans_much (Grow.weaken (H.2.1.trans e)) z.main.gaps.2.1).abs_lt.le
   simpa only [abs_of_pos H.1,abs_of_pos z.main.gaps.2.2.1] using k
variable {i j:ℤ}
lemma Tag.same (hs:r.Tag ε i s) (ht:r.Tag ε i t):s.I=t.I :=
 HB.ext (hs.1.trans ht.1.symm) (hs.2.1.trans ht.2.1.symm)
lemma Tag.aligned (hs:r.Tag ε i s) (w h):(r.pane w h).Aligned s:=by
 have e:r.p.num^(std i)=r.p.num^i:=by refine (ask (ad start r.p.num) _).use ?_;rintro ⟨_,a⟩;rfl
 exact ⟨std i,e.symm ▸ hs.1,e.symm ▸ hs.2.1⟩
lemma Tag.ell (hs:r.Tag ε i s):s.ell=r.ell:=by
 have:s.ell=hlog (s.b/s.a):=by refine (ask (ad start s) _).use ?_;rintro ⟨_,s⟩;rfl
 rw [this,← (hs.aligned 0 0).ratio]
 rfl
lemma Tag.sector (hs:r.Tag ε i s) (hz:r.Well ξ) :
  Sector ξ ε s:=by
 refine ⟨?_,hs.ell.symm ▸ hz.2.2,hs.2.2⟩
 rw [hs.1];simpa only [one_mul] using joint53 hz.1 (r.power i)
lemma Tag.live (hs:r.Tag ε i s) (hz:r.Zone) (e:gr53 (2) (ε) (1)) (z:Station) :
  z.Live s:=by
 apply z.live (slot53 _ hs.2.2 e _)
 rw [hs.1];simpa only [one_mul] using joint53 hz.1 (r.power i)
lemma Tag.pairing (hs:r.Tag ε i s) (ht:r.Tag ε j t) (ij:i<j)
  (hz:r.Zone) (e:gr53 (2) (ε) (1)) (z:Archive) :
  z.main.Pairing s t r.p (std (j-i).toNat):=by
 have k: ∀ u,u*r.p.num^j=r.p.num^(std (j-i).toNat)*(u*r.p.num^i):=by
  have q:0<r.p.num:=(r.num).1
  intro u
  rw [mul_left_comm _ u]
  congr 1
  have l:r.p.num^(std (j-i).toNat)=r.p.num^(j-i):=by
   refine (ask (ad start r.p.num) _).use ?_
   rintro ⟨_,a⟩;change (a:ℝ)^(j-i).toNat=a^(j-i);rw [← zpow_natCast,Int.toNat_of_nonneg (by omega)]
  rw [l,← zpow_add₀ q.ne',sub_add_cancel]
 exact ⟨hs.live hz e _,ht.live hz e _,r.has _,by rw [← std_zero,std_lt];omega,
  by rw [hs.1,ht.1,← k],by rw [hs.2.1,ht.2.1,← k]⟩
lemma Zone.slot (hz:r.Zone) (i:ℤ) {b} (B:Size b ε) :
  ∃ s,r.Tag ε i s∧s.t=b:=by
 have p:=(r.power i).1
 have f:=mul_pos hz.1.1 p
 have l:=mul_lt_mul_of_pos_right hz.2.1 p
 have u:=mul_le_mul_of_nonneg_right hz.2.2 p.le
 rw [mul_assoc] at u
 let v:=HB.mk _ _ f l
 have k:v.b≤2*v.a:=by simpa [v] using u
 refine ⟨Slot.mk v b B.1 k,?_⟩
 simpa [Tag,Slot.a,Slot.b,v] using B
lemma Tag.lens_depth (hs:r.Tag ε i s) (ht:r.Tag ε j t) (hz:r.Zone) :
  Size ((t.t+s.t)*r.p.log/t.a) ε:=by
 have a:Size t.a 1:=by rw [ht.1];simpa only [one_mul] using joint53 hz.1 (r.power j)
 have b:Size t.a⁻¹ 1:=by
  have h:=a.2.1.mul (Grow.refl t.a⁻¹)
  rw [mul_inv_cancel₀ t.a_pos.ne',one_mul] at h
  exact ⟨inv_pos.mpr t.a_pos,a.2.2.inv_bounded,h⟩
 have c:Size (t.t+s.t) ε:=⟨add_pos t.t_pos s.t_pos,ht.2.2.2.1.add hs.2.2.2.1,
  ht.2.2.2.2.trans (Grow.of_abs_le (by
   rw [abs_of_pos t.t_pos,abs_of_pos (add_pos t.t_pos s.t_pos)]
   exact le_add_of_nonneg_right s.t_pos.le))⟩
 rw [div_eq_mul_inv];simpa only [mul_one] using joint53 (joint53 c r.log) b
end Grove
lemma hi_kill {z:Station} {p k}
  (h:z.Pairing s t p k) :
  (z.Y t p .canon).rollIm (z.G.res ((t.t+s.t)*p.log/t.a))≤(z.hi s t p).ker:=by
 have l:=z.le_lo_ker h
 rw [← Hom.preimage_bot,← Hom.image_le,Hom.image_rollIm,(z.lo_surj h).range] at l
 rw [← Hom.preimage_bot,← Hom.image_le,Hom.image_rollIm,(z.hi_surj h).range]
 exact l
end OAI.NumberTheory.RankCircuits.Por
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth Square Curve Bundle HX HX.Obj
open Tally
namespace Square.Station
variable {z:Station} {s:Slot} {g:Scale} {p:HPrime} {i j:(fixed ℕ)}
def burr (z:Station) (s:Slot) (p:HPrime) (i:(fixed ℕ)):z.G.R :=
 (z.G.res (z.fare p i)+z.G.res (s.t*p.log)) *
 z.G.res s.a⁻¹
def wind (z:Station) (s:Slot) (p:HPrime) (i j:(fixed ℕ)) (X:(z.X s).Flag) :=
 X.lift (fun U=>(z.etch s p j ((z.ver s (z.powMat p i)).image U)).dim)
open NSA.Transfer NSA.Pin21
open NSA.Transfer.Prog
private def term53 (z:Station) (s:Slot) (p:HPrime) (i j:Hy ℕ) (U:(z.X s).Sub):=
 (z.etch s p j ((z.ver s (z.powMat p i)).image U)).dim
set_option maxHeartbeats 600000 in
private lemma lterm53:Legal (term53 z):=by
 refine legal_fun fun _ _ a=>plot_fun fun _ r _ b=>plot_fun fun _ q _ c=>
  plot_fun fun _ u _ d=>plot_fun fun J t _ x=>?_
 have s:=(((a.reindex r).reindex q).reindex u).reindex t
 have p:=((b.reindex q).reindex u).reindex t
 have i:=(c.reindex u).reindex t
 have j:=d.reindex t
 have y:=z.legal_X.map s
 have v:=((z.legal_vault.map s).app p).app j
 refine (Sub.legal_dim.map v).app ?_
 refine (((z.legal_etch.map s).app p).app j).app ?_
 refine (((Hom.legal_image.map y).app y).app ((z.legal_ver.map s).app ?_)).app x
 unfold Params.powMat Params.scalar
 refine Prog.plot_read _ _ _ (Prog.plot_push _ _ (Prog.plot_push _ _ (legal_auto _ J) ?_) (legal_auto _ J))
 exact Prog.plot_read _ _ _ (Prog.plot_push _ _ (Prog.plot_push _ _ (Prog.plot_push _ _ (legal_auto _ J)
  (legal_auto z.k J)) p) (Lift.plot_map (fun i:ℕ=>(i:ℤ)) i))
lemma legal_wind:Legal z.wind:=by
 refine legal_fun fun _ _ a=>plot_fun fun _ r _ b=>plot_fun fun _ q _ c=>
  plot_fun fun _ u _ d=>plot_fun fun J t _ x=>?_
 have s:=(((a.reindex r).reindex q).reindex u).reindex t
 have p:=((b.reindex q).reindex u).reindex t
 have i:=(c.reindex u).reindex t
 exact ((Flag.legal_lift.map (z.legal_X.map s)).app x).app
  ((((lterm53 (z:=z)).map s).app p |>.app i).app (d.reindex t))
namespace Room
variable (X Y Y': (z.X s).Flag)
lemma burr_mod (h:z.Room g s p i):gr53 ((z.G.res g.v)) (z.burr s p i) (1):=by
 have gg:=h.gd.trans z.dg35
 apply (C38.changeG gg).mpr
 rw [burr,Scale.R.val_mul,Scale.R.val_add,Scale.R.val_one]
 exact ((B35.resMod gg h.mf).add (B35.resMod gg (h.sm.2.2.mul h.mp))).mul (B35.resMod gg h.sm.2.1)
lemma burr_over (h:z.Room g s p i) :
  ((z.engrave s p i) X).over ((z.engrave s p i) Y)≤z.burr s p i*X.over Y:=by
 rw [Flag.over_layer,Flag.over_layer,← Piece.integral_smul]
 apply Piece.integral_le;intro t
 simp only [Piece.smul_val,Flag.overDensity_val]
 rw [z.cut_engrave s i h.hp,z.cut_engrave s i h.hp]
 have n:¬ Mode.canon.IsRatio:=by
  refine (ask start _).use ?_;rintro _;change (0:Fin 3)≠2;decide
 simpa only [burr,h.live.inRange.hrate,Mode.flag,if_neg n,mul_one] using h.leak_coarse (X.cut t) (Y.cut t)
private lemma cheap53 (h:z.Room g s p i):z.Cheap (z.powMat p i):=
 B35.down (h.mf.mono h.gd) (z.price_nonneg _) ((z.price_le (z.ok_powMat p i)).trans (z.ht_powMat p i))
def twirl (h:z.Room g s p i):(z.X s).Aut :=
 ⟨(z.ver s (z.powMat p (i:(fixed ℕ)))),h.model.bijective (h.mf.mono h.gd)⟩
lemma wind_eq (h:z.Room g s p i) :
  z.wind s p i j X=((z.engrave s p j) (h.twirl.move X)).tr:=by
 have l:Legal (term53 z s p i j):=(((lterm53.app (legal_auto s)).app (legal_auto p)).app
  (legal_auto i)).app (legal_auto j)
 change X.lift (term53 z s p i j)=_
 rw [z.engrave_eq s j h.hp,Flag.lift_layer _ _ l,Flag.tr_layer]
 apply congrArg Piece.integral;apply Piece.ext;intro t
 rw [Flag.density_val,Flag.density_val]
 conv_rhs=>rw [←(z.etching s j h.hp).map_zero,←h.twirl.move_zero]
 rfl
lemma wind_gap (h:z.Room g s p i) (k:z.Room g s p j) :
  z.wind s p i j X-z.wind s p i j Y≤z.burr s p j*X.over Y:=by
 rw [h.wind_eq,h.wind_eq]
 refine Flag.tr_sub_le_over .. |>.trans ((k.burr_over ..).trans ?_)
 rw [h.twirl.over_move]
lemma wind_step (h:z.Room g s p i) (k:z.Room g s p j) :
  z.wind s p (i+j) (i+j) X=z.wind s p (i+j) i X+z.wind s p j j X:=by
 have e:(z.ver s (z.powMat p ((i+j):(fixed ℕ))))=(z.ver s (z.powMat p (i:(fixed ℕ)))).comp ((z.ver s (z.powMat p (j:(fixed ℕ))))):=by
  rw [show ((i+j:(fixed ℕ)):(fixed ℤ))=(i:(fixed ℤ))+j from hnatCast_add i j,
   z.powMat_add,z.ver_mul h.live h.cheap53 k.cheap53]
 have c:=h.model.cocycle (i:=i) (j:=j) (h.mf.mono h.gd) (k.mf.mono k.gd)
 have l (a b:Hy ℕ):Legal (term53 z s p a b):=(((lterm53.app (legal_auto s)).app (legal_auto p)).app
  (legal_auto a)).app (legal_auto b)
 change X.lift (term53 z s p (i+j) (i+j))=X.lift (term53 z s p (i+j) i)+X.lift (term53 z s p j j)
 rw [← Flag.lift_add _ _ _ (l (i+j) i) (l j j)]
 apply congrArg (fun f=>X.lift f)
 funext U
 simp only [term53,dim_etch_eq,e,Hom.image_comp]
 exact c _
lemma wind_zero (h:z.Room g s p 0) :
  z.wind s p 0 0 X=0:=by
 have e:=h.wind_step X h
 rw [add_zero] at e
 nlinarith
lemma wind_progress (h:z.Room g s p i) (k:z.Room g s p j)
   (x:OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much ((z.G.res g.v)) ((X.leak ((z.ver s (z.powMat p (j:(fixed ℕ))))) X)) (1))
   (y:OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much ((z.G.res g.v)) ((Y.leak ((z.ver s (z.powMat p (j:(fixed ℕ))))) Y')) (1)) :
   OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE ((z.G.res g.v)) (((z.engrave s p i) X).tr-((z.engrave s p i) Y').tr) (z.wind s p j i X-z.wind s p j i Y):=by
 rw [k.wind_eq X,k.wind_eq Y]
 have mf:=h.burr_mod
 have a (A B:(z.X s).Flag) (l:OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much ((z.G.res g.v)) (A.over B) (1)) :
    OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE ((z.G.res g.v)) (((z.engrave s p i) A).tr) (((z.engrave s p i) B).tr):=by
   have k:=((z.engrave s p i) A).tr_sub_le_over ((z.engrave s p i) B)
   have e:=k.trans (h.burr_over A B)
   have u:=Growth.Much.mul_bounded l mf
   rw [mul_comm] at u
   refine Grow.trans_much (Grow.of_abs_le ?_) u
   rw [abs_of_nonneg (le_max_right ..)]
   exact max_le (e.trans (le_abs_self _)) (abs_nonneg _)
 suffices OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE ((z.G.res g.v)) (((z.engrave s p i) X).tr) (((z.engrave s p i) (k.twirl.move X)).tr) ∧
    OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE ((z.G.res g.v)) (((z.engrave s p i) (k.twirl.move Y)).tr) (((z.engrave s p i) Y').tr) by exact Growth.almost_shift this.1 this.2 (by ring)
 constructor
 · refine a _ _ ?_
   change OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much ((z.G.res g.v)) (X.leak k.twirl.hom X) (1) at x
   rw [k.twirl.leak_eq_over,Flag.over_eq,sup_comm] at x
   rwa [Flag.over_eq,k.twirl.tr_move]
 · apply a
   rw [←k.twirl.leak_eq_over]
   exact y
lemma windup {n:(fixed ℕ)}
  (h:z.Room g s p i) (pos:0<n) (m:g.Mod n)
  (e:z.Room g s p (n*i))
  (x: ∀ j:(fixed ℕ),j≤n*i→OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much ((z.G.res g.v)) ((X.leak ((z.ver s (z.powMat p (j:(fixed ℕ))))) X)) (1))
  (y: ∀ j:(fixed ℕ),j≤n*i→OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much ((z.G.res g.v)) ((Y.leak ((z.ver s (z.powMat p (j:(fixed ℕ))))) Y')) (1)) :
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE ((z.G.res g.v)) (z.G.res n*(((z.engrave s p i) X).tr-((z.engrave s p i) Y').tr)) (
     z.burr s p (n*i)*X.over Y):=by
 have l:Legal (fun d:(fixed ℕ) =>
   z.wind s p (d*i) (d*i) X-z.wind s p (d*i) (d*i) Y):=by
  refine legal_fun fun I d u=>?_
  have v:=Lift.plot_map₂ (·*·) u (legal_auto i I)
  have r:=((((legal_wind (z:=z)).map (legal_auto s I)).app (legal_auto p I)).app v).app v
  exact (Scale.legal_sub.map (r.app (legal_auto X I))).app (r.app (legal_auto Y I))
 have gg:=h.gd.trans z.dg35
 obtain ⟨d,sm,le⟩:=l.nat_step pos (m.mono gg)
 have zero:=e.mono (i:=0) (by refine (ask (ad (ad start n) i) _).use ?_;rintro _;exact Nat.zero_le _)
 have s:d*i≤n*i:=by
  revert sm
  refine (ask (ad (ad (ad start d) i) n) _).use ?_
  rintro ⟨⟨⟨_,d⟩,i⟩,n⟩ u;exact Nat.mul_le_mul_right _ u.le
 have t:i+d*i≤n*i:=by
  revert sm
  refine (ask (ad (ad (ad start d) i) n) _).use ?_
  rintro ⟨⟨⟨_,d⟩,i⟩,n⟩ u
  change d<n at u
  change i+d*i≤n*i
  rw [← one_add_mul,add_comm];exact Nat.mul_le_mul_right i u
 have zz:(0:Hy ℕ)*i=0:=by refine (ask (ad start i) _).use ?_;rintro ⟨_,i⟩;exact Nat.zero_mul i
 rw [zz,zero.wind_zero,zero.wind_zero,sub_self,sub_zero,
   show (d+1)*i=i+d*i by
    refine (ask (ad (ad start d) i) _).use ?_
    rintro ⟨⟨_,d⟩,i⟩;exact (add_one_mul d i).trans (add_comm ..),
   h.wind_step X (e.mono s),h.wind_step Y (e.mono s)] at le
 have r:gr53 (z.G.res g.v) (z.G.res n) 1:=(C38.changeG gg).mpr (B35.resMod gg m)
 have k:0 ≤ z.G.res n:=B35.nonneg (m.mono gg) (trop_hnatCast _)
 have v:=h.wind_progress X Y Y' (e.mono t) (x _ t) (y _ t)
 refine AlmostLE.trans (Growth.AlmostLE.mul_left_nonneg v k r) (AlmostLE.of_le ?_)
 apply le_trans _ (le.trans (e.wind_gap X Y e))
 exact le_of_eq (by ring)
end Room
end Square.Station
end OAI.NumberTheory.RankCircuits
end
end
section
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostEq → pec
noncomputable section
namespace OAI.NumberTheory.RankCircuits.VF
open NSA Growth ScaleSeq Square HX HX.Obj Igneous
section
variable {G:Scale} {x:(fixed ℝ)}
lemma frac_res (mx:G.Mod x) (ix:G.Mod x⁻¹) (px:0<x) (r:G.R) :
  (pec G.v (r.val/x) ((r/G.res x).val)):=by
 have h:G.Mod (r.val/x):=by rw [div_eq_mul_inv]; exact r.mod.mul ix
 have e:=Scale.res_approx h
 have q:¬G.Tiny x:=by
  intro k
  have t:=Grow.mul ix (Grow.refl x)
  rw [inv_mul_cancel₀ px.ne',one_mul] at t
  exact k t
 rwa [Scale.res_div r.mod mx q,Scale.res_val] at e
lemma frac_res_at {g:Scale} (le:g≤G) (mx:G.Mod x) (ix:G.Mod x⁻¹) (px:0<x) (r:G.R) :
  (pec g.v (r.val/x) ((r/G.res x).val)):=by
 exact Scale.Tiny.mono (frac_res mx ix px r) le
end
variable {z:Archive} {L T H:Slot} {p:HPrime} {k:(fixed ℕ)}
lemma spread_res (hs:z.main.Live H) (r:T.RadSub H) (U:(z.main.X H).Sub) :
  ((z.main.rad H).spread T U).dim=((z.main.res H T).image U).dim:=by
 have h:=(z.main.res H T).dim_inf_ker_add_image U
 rw [z.main.ker_res hs r.le r.t] at h
 exact add_left_cancel ((((z.main.rad H).slice T.a T.b).dim_inf_ker_add_image U).trans h.symm)
private lemma dimErr53 {x y d a:Hy ℝ} (hd:d≠0) (h:Grow 2 (x-d*y) (d*a))
  (k:gS.Tiny a) : (pec gS.v (x/d) y):=by
 have u:=h.mul (Grow.refl d⁻¹)
 rw [mul_comm d a,mul_assoc a,mul_inv_cancel₀ hd,mul_one,←div_eq_mul_inv] at u
 rw [OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq,div_sub' hd]
 exact Grow.trans_much u.weaken k
namespace Arrival
variable (a:Arrival z L T H p k)
theorem lo_mass (U) :
  (pec gS.v ((a.lo U).dim.val/hitDim L T p) (U.dim.val/L.mu)):=by
 have q:(z.main.rad L).LowQuote pin L T p k U (a.lo U).dim.val:=by
  rw [a.lo_apply]
  exact a.pair.lowProjection.quote
   (z.main.radialModel a.pair.low a.pair.has z.main.valid_canon) (pin_d z) a.reads U
 have s:=z.main.rad_sized a.pair.low
 have h:=q.len_hit a.pair a.pair.low (.refl L) s a.reads (s.locked_full pin U)
 rw [s.lenShare_full] at h
 have d:hitDim L T p≠0:=a.sized.1.ne'
 exact dimErr53 d h a.error_low
theorem hi_mass (U) (h:z.main.Stable H pin U) :
   (pec gS.v ((a.hi U).dim.val/hitDim L T p) (((z.main.res H T).image U).dim.val/T.mu)):=by
 have s:=z.main.rad_sized a.live
 have m:=s.length_sized (Slot.later35 a.good_high.1 (pin_G z)) U
 have q:=(z.main.highProjection a.pair a.live a.sub).quote
   (z.main.vlModel a.live a.pair.has z.main.valid_canon) a.sub (pin_d z)
   a.reads a.log (Grow.trans m.weaken (Slot.mu35 a.good_high.1)) h.scalar
 change (z.main.rad H).HighQuote _ _ _ _ _ U (a.hi U).dim.val at q
 have b:=q.hit a.pair a.live a.sub s a.reads (h.split.locked T)
 refine AlmostEq.trans (y:=(z.main.rad H).lenShare T U) ?_ ?_
 · have d:hitDim L T p≠0:=a.sized.1.ne'
   exact dimErr53 d b a.error_high
 · rw [← spread_res a.live a.sub]
   have e:=(h.split.locked T).lenShare s.toOn (Slot.miMu37 a.good_tile)
   exact Scale.Tiny.mono e (gS_brisk.le.trans brisk_pin.le)
end Arrival
namespace Dawn
variable [PlaceAPI] {o:Output z} (d:Dawn o)
include d
lemma length_val (hL:L.Good pin) (hT:T.Good pin) (u) :
  (pec pin.v (((o.Y L).cut u).dim.val/L.mu) (((o.Y T).cut u).dim.val/T.mu)):=by
 have e (S:Slot) (hS:S.Good pin) :=
  frac_res_at (pin_G z) (x:=S.mu) ((Slot.mu35 hS.1).mono (pin_G z)) ((Slot.miMu37 hS).mono (pin_G z)) S.mu_pos ((o.Y S).cut u).dim
 refine AlmostEq.trans (e L hL) (AlmostEq.trans ?_ (AlmostEq.symm (e T hT)))
 exact (C38.same (pin_G z)).mp (d.length hL hT u)
theorem arrival_mass (a:Arrival z L T H p k) (u) :
  (pec gS.v ((a.lo ((o.Y L).cut u)).dim.val/hitDim L T p) ((a.hi ((o.Y H).cut u)).dim.val/hitDim L T p)):=by
 refine AlmostEq.trans (a.lo_mass _)
  (AlmostEq.trans ?_ (AlmostEq.symm (a.hi_mass _ (d.stable a.good_high _))))
 rw [d.res a.good_high a.good_tile a.sub.le]
 exact Scale.Tiny.mono (d.length_val a.good_low a.good_tile u) (gS_brisk.le.trans brisk_pin.le)
end Dawn
end OAI.NumberTheory.RankCircuits.VF
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Bisque
open Square Igneous NSA Growth ScaleSeq HX HX.Obj Archive Tally
variable {z:Archive}
structure Fire where
 g:Scale
 lo:gS≤g
 hi:g≤topS
namespace Fire
def high:Fire:=⟨topS,QS_strictMono.monotone (by decide:1000000≤1260000),le_rfl⟩
def low:Fire:=⟨gS,le_rfl,QS_strictMono.monotone (by decide:1000000≤1260000)⟩
variable (f:Fire) (z:Archive)
private theorem high53:topS≤Camp.main.G:=(inferInstance:Fact (topS<Camp.main.G)).out.le
abbrev chamber:=z.rawDeck.volView f.g (f.hi.trans high53)
abbrev shed:z.Z.Drop (f.chamber z) :=
 (f.chamber z).drop (h:=topS) ⟨f.hi,high53⟩
theorem shed_high (x:z.Z.Pt):high.shed z x=x:=by
 obtain ⟨X,h⟩:=x.lift_raw
 exact ((high.chamber z).drop_rep (h:=topS) ⟨le_rfl,high53⟩ h h.fits).uniq h
theorem shed_flash (u) :
  f.shed z (z.Z.flashFlag u)=(f.chamber z).flashFlag u :=
 (f.chamber z).drop_project (h:=topS) ⟨f.hi,high53⟩ (Sub.flag_fits ..)
end Fire
open Shim
def logs:=Qbits 980+Qbits 2000000+1
theorem double:width logs=short+short:=by
 obtain ⟨j,A,B,u,v⟩:=pair_rep_hy (Qbits 980) (Qbits 2000000)
 have t:=Lift.rep_map (fun n:ℕ=>(2:ℤ)^n) (pa (pa u v) (po j))
 have d:=Lift.rep_map₂ (fun a b:ℕ=>(a:ℤ)*(b:ℤ)) (ppow (rep_std j (2:ℕ)) u) (ppow (rep_std j (2:ℕ)) v)
 exact (t.eq_iff (pa d d)).mpr (Filter.Eventually.of_forall fun n=>by
  simp only [pow_succ,pow_add,Nat.cast_pow,Nat.cast_ofNat,mul_two])
theorem double_cast:(width logs:(fixed ℝ))=short+(short:(fixed ℝ)):=by
 rw [double,hintCast_add]
private theorem logMod53 (i:ℕ):(QS 0).Mod (Qbits i):=
 B35.down ((B35.twoMod _).mul (VF.N36.logM i)) (trop_hnatCast _) (Qbits_cmp i).2
variable {f:Fire} {p:(f.chamber z).Pt→Prop}
theorem Dust.hot (x:Dust z) (K:Arena.Kiln p)
   (bake: ∀ t,p (f.shed z (z.Z.flashFlag (x.val.cut t))))
   (b:x.Box short):p (f.shed z x.valPt):=by
 have t:((-short:(fixed ℤ)):(fixed ℝ)) = -(short:(fixed ℝ)):=by rw [hintCast_neg]
 have w:x.val.Within ((-short:(fixed ℤ)):(fixed ℝ))
    (((-short:(fixed ℤ)):(fixed ℝ))+width logs):=by
   rw [show (((-short:(fixed ℤ)):(fixed ℝ))+width logs)=short by rw [t,double_cast]; ring]
   exact b.within
 have u:=steps_eq 980
 change (short:(fixed ℝ))=_ at u
 have v:f.g.Mod (Q 980):=Scale.Mod.mono (VF.N36.mq (by decide:980≤1000000)) f.lo
 have m:z.main.G.Mod (short:Hy ℝ):=by
   rw [u]
   exact ((VF.N36.mq (by decide:980≤200000000)).mul
    (VF.N36.mq (by decide:2000000≤200000000))).mono VF.N36.camp
 have e:δ*(short:Hy ℝ)=Q 980:=by
   rw [u,δ,mul_comm (Q 980),inv_mul_cancel_left₀ (Q_pos _).ne']
 refine Arena.Obj.Splinter.kiln K (fun r=>by rw [← f.shed_flash z]; exact bake r) b.integral ?_ ?_ ?_
   (δ:=δ) delta53.le (m:=dmod53 _) ?_ ?_ w
   ((f.chamber z).drop_rep ⟨f.hi,Fire.high53⟩ x.projects ⟨_,v,x.toRaw_box 980 b⟩)
 · rw [logs,hnatCast_add,hnatCast_add,hnatCast_one]
   exact (((logMod53 _).add (logMod53 _)).add (Scale.mod_one _)).mono
    ((QS_strictMono.monotone (by decide:0≤1000000)).trans f.lo)
 · rw [t]; exact m.neg
 · rw [double_cast];exact m.add m
 · rw [t,mul_neg,e];exact v.neg
 · rw [double_cast,mul_add,e];exact v.add v
namespace Pile
variable [z.Ukulele] [z.Paver] [z.PaverOK]
variable (x y:Pile z)
theorem heat (K:Arena.Kiln p)
  (raw:z.RawBaking (fun u=>p (f.shed z u)))
  (pure: ∀ i t,z.PureCut ((x.grain i).val.cut t))
  (b: ∀ i,(x.grain i).Box short)
  (actor: ∀ i j,isnd i=isnd j→x.grain i=x.grain j) :
  p (f.shed z x.plant):=by
 refine x.paved.hot K (fun t=> ?_) (x.box b)
 rw [cut]
 exact raw _ (x.rows t) (fun i=>pure i t)
  (fun i j e=>by rw [actor i j e])
end Pile
end OAI.NumberTheory.RankCircuits.Bisque
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Bisque
open Square Igneous NSA Growth ScaleSeq HX HX.Obj Archive Tally
variable {z:Archive}
namespace Pile
variable [z.Ukulele] [z.Paver] [z.PaverOK]
variable (x y:Pile z)
private theorem lr53:Legal (fun i=>(x.grain i).toRaw):=
 legal_fun fun _ _ t=>Dust.legal_toRaw.map ((legal_grain.app (legal_all x)).map t)
private theorem lv53:Legal (fun i=>(x.grain i).valPt):=
 legal_fun fun _ _ t=>Dust.legal_valPt.map ((legal_grain.app (legal_all x)).map t)
set_option maxHeartbeats 1000000 in
private theorem pair53:Legal (fun i=>(x.grain i).valPt.pair (y.grain i).valPt):=
 legal_fun fun I _ t=>(((z.main.C.views topS).legal_pairing.map (legal_auto z.Z I)).app
  (x.lv53.map t)).app (y.lv53.map t)
private theorem dist53:Legal (fun i=>(x.grain i).valPt.d (y.grain i).valPt ^ 2):=
 legal_fun fun I _ t=>(Scale.legal_pow 2).map (((Arena.Pt.legal_d.map (legal_auto z.Z I)).app
  (x.lv53.map t)).app (y.lv53.map t))
private theorem cuts_leak (t u) :
  (x.paved.toRaw.cut t).leak (y.paved.toRaw.cut u) =
  ravg fun i=>((x.grain i).toRaw.cut t).leak ((y.grain i).toRaw.cut u):=by
 simp only [Dust.cut,cut,leak]
theorem pair_raw :
  x.paved.toRaw.pair y.paved.toRaw =
   ravg (fun i=>(x.grain i).toRaw.pair (y.grain i).toRaw) :=
 (Flag.Rect.through x.paved.on y.paved.on
  (fun i=>(x.grain i).on) (fun i=>(y.grain i).on)
  x.lr53 y.lr53 (x.cuts_leak y)).1
theorem tail_raw (r) :
  x.paved.toRaw.tail y.paved.toRaw r^2 =
   ravg (fun i=>(x.grain i).toRaw.tail (y.grain i).toRaw r^2) :=
 (Flag.Rect.through x.paved.on y.paved.on
  (fun i=>(x.grain i).on) (fun i=>(y.grain i).on)
  x.lr53 y.lr53 (x.cuts_leak y)).2 r
theorem pair :
  x.plant.pair y.plant =
   ravg (fun i=>(x.grain i).valPt.pair (y.grain i).valPt) :=
 (x.paved.projects.pair y.paved.projects).eq
  (Arena.Obj.reads_ravg (fun i=>(x.grain i).projects.pair (y.grain i).projects)
   (legal_fun fun I _ t=>((Flag.legal_pair.map (legal_auto z.rawDeck I)).app
    (x.lr53.map t)).app (y.lr53.map t)))
  (x.pair_raw y)
open Arena.Pt
theorem tail (t) :
  x.plant.tail y.plant t^2 =
   ravg (fun i=>(x.grain i).valPt.tail (y.grain i).valPt t^2) :=
 have e:topS.Tiny ((z.main.G.res t.val).val-t.val):=
  Scale.Tiny.mono (AlmostEq.symm (Scale.res_approx (t.mod.mono ((QS_strictMono.monotone (by decide:1260000≤200000000)).trans z.main.ug35)))) ((QS_strictMono.monotone (by decide:1260000≤200000000)).trans z.main.ug35)
 (x.paved.projects.tail2 y.paved.projects e).eq
  (Arena.Obj.reads_ravg (fun i=>(x.grain i).projects.tail2 (y.grain i).projects e)
   (legal_fun fun I _ u=>(Scale.legal_pow 2).map ((((Flag.legal_tail.map (legal_auto z.rawDeck I)).app
    (x.lr53.map u)).app (y.lr53.map u)).app (legal_auto _ I))))
  (x.tail_raw y _)
theorem d :
  x.plant.d y.plant^2 =
   ravg (fun i=>(x.grain i).valPt.d (y.grain i).valPt^2):=by
 rw [d_sq_pair,pair,pair,pair]
 rw [←ravg_add (pair53 x x) (pair53 y y),←ravg_mul _ (pair53 x y),
  ←ravg_sub (legal_bin Scale.legal_add (pair53 x x) (pair53 y y))
   (legal_bin Scale.legal_mul (legalK _) (pair53 x y))]
 exact congrArg ravg (funext fun i=>(d_sq_pair ..).symm)
variable (w:Pile z)
theorem segment {t:topS.R} (l:0≤t) (u:t≤1)
  (h: ∀ i,(w.grain i).valPt=(x.grain i).valPt.seg (y.grain i).valPt t) :
  w.plant=x.plant.seg y.plant t:=by
 symm
 rw [← d_eq_zero,← sq_eq_zero_iff]
 apply le_antisymm _ (sq_nonneg _)
 apply le_trans (d_seg_sq _ _ _ l u)
 rw [d,d,d]
 rw [←ravg_mul _ (dist53 x w),←ravg_mul _ (dist53 y w),←ravg_mul _ (dist53 x y),
  ←ravg_add (legal_bin Scale.legal_mul (legalK _) (dist53 x w))
   (legal_bin Scale.legal_mul (legalK _) (dist53 y w))]
 rw [←ravg_sub (legal_bin Scale.legal_add (legal_bin Scale.legal_mul (legalK _) (dist53 x w))
   (legal_bin Scale.legal_mul (legalK _) (dist53 y w)))
  (legal_bin Scale.legal_mul (legalK _) (dist53 x y))]
 apply le_of_eq
 refine Eq.trans (congrArg ravg (a₂:=fun _ : Span z.E=>(0:topS.R)) ?_) (ravg_const _)
 funext i
 rw [h,d_comm,d_seg_start _ _ l u,d_comm (y.grain i).valPt,d_seg_end _ _ l u]
 ring
set_option maxHeartbeats 700000 in
theorem plus
  (h: ∀ i,(w.grain i).valPt=(x.grain i).valPt+(y.grain i).valPt) :
  w.plant=x.plant+y.plant:=by
 symm
 rw [← d_eq_zero,← sq_eq_zero_iff]
 apply le_antisymm _ (sq_nonneg _)
 rw [d_sq,norm_add_sq,← pair_self,← pair_self,← pair_self]
 apply le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_left
  (x.plant.pair_superadd y.plant w.plant) zero_le_two) _)
 simp only [pair]
 have A:=legal_bin Scale.legal_add (pair53 x x) (pair53 y y)
 have B:=legal_bin Scale.legal_mul (legalK (2:topS.R)) (pair53 x y)
 have C:=legal_bin Scale.legal_add (pair53 x w) (pair53 y w)
 have D:=legal_bin Scale.legal_mul (legalK (2:topS.R)) C
 have E:=legal_bin Scale.legal_add (legal_bin Scale.legal_add A B) (pair53 w w)
 rw [←ravg_add (pair53 x x) (pair53 y y),←ravg_mul _ (pair53 x y),
  ←ravg_add A B,←ravg_add (legal_bin Scale.legal_add A B) (pair53 w w),
  ←ravg_add (pair53 x w) (pair53 y w),←ravg_mul _ C,←ravg_sub E D]
 refine le_trans (ravg_mono (h:=fun _:Span z.E=>(0:topS.R)) (legal_bin Scale.legal_sub E D)
  (legalK _) ?_) (ravg_const _).le
 intro i
 rw [h]
 have a:=(x.grain i).valPt.pair_superadd_right (x.grain i).valPt (y.grain i).valPt
 have b:=(y.grain i).valPt.pair_superadd_right (x.grain i).valPt (y.grain i).valPt
 rw [pair_comm (y.grain i).valPt (x.grain i).valPt] at b
 rw [pair_self,pair_self,pair_self,norm_add_sq]
 rw [pair_self] at a b
 linarith only [a,b]
end Pile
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
variable {E:EC.Env}
open NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog
open NSA.Pin21 hiding im ad ask
open NSA.Pin25
private lemma sigma53 {j:NSA.ShelfModel.Stage} {n:Hy ℕ} {N:Sample→ℕ}
   {v w:XTR.Temp (HFin n)} {V W:∀i,Fin (N i)→ℝ}
   (d:Rep j n N) (a:Rep j v V) (b:Rep j w W):
   Rep j (XTR.sigma v w) (fun i=>Real.sqrt (Real.log 2 * ∑' k,(V i k-W i k)^2)):=by
 classical
 have h:=rep_hfin d
 have l:=rep_arr h (rep_std j ℝ)
 have c:=Lift.rep_map₂ Prod.mk (rep_ibox l a) (rep_ibox l b)
 let f (A:Type) (z:GermKit.D × GermKit.D):ℝ:=
   if e:z.1.type = (A → ℝ) ∧ z.2.type = (A → ℝ) then
     Real.sqrt (Real.log 2 * ∑' i:A,((cast e.1 z.1.val) i - (cast e.2 z.2.val) i)^2)
   else 0
 have k:=Lift.rep_map₂ f h c
 convert k using 1
 · rfl
 funext t
 simp [f]
private lemma silent53 {j:NSA.ShelfModel.Stage} {n:Hy ℕ} {N:Sample→ℕ} (d:Rep j n N):
  Rep j (XTR.tempZero (HFin n)) (fun i (_:Fin (N i))=>(0:ℝ)):=
 rep_iconst (rep_hfin d) (rep_std _ ℝ) (pz _)
private lemma sigpos53 (v w:Temp E):0 ≤ XTR.sigma v w:=by
 obtain ⟨j,x,⟨⟨⟨_,d⟩,a⟩,b⟩⟩:=(ad (ad (ad start (wordLength E)) v) w).ok
 exact (ple (pz _) (sigma53 d a b)).mpr (.of_forall fun _=>Real.sqrt_nonneg _)
private lemma sqmod53 {g:Scale} {x:Hy ℝ} (m:g.Mod (x^2)):g.Mod x:=by
 apply Grow.trans _ (g.mod_one.add m)
 apply Grow.of_abs_le
 exact (show |x| ≤ 1+x^2 from by nlinarith only [sq_abs x,sq_nonneg (|x|-1)]).trans (le_abs_self _)
private lemma den53:1 ≤ hsqrt (aepBatch:Hy ℝ):=by
 rw [aepBatch_cast]
 have h:=trop_hsqrt (Q 1400000)
 have e:=h.2.trans (max_eq_left (Q_pos _).le)
 nlinarith only [h.1,e,VF.N36.one 1400000]
theorem tone:0<alpha:=div_pos (pow_pos (Q_pos _) _) (zero_lt_one.trans_le den53)
theorem master:XTR.precision.Mod alpha∧XTR.precision.Mod alpha⁻¹:=by
 have l:XTR.precision.Mod (U^512):=(VF.N36.mq (by decide:0≤502900000)).pow 512
 have h:XTR.precision.Mod (hsqrt (aepBatch:Hy ℝ)):=by
  rw [aepBatch_cast]
  apply sqmod53
  rw [(trop_hsqrt _).2,max_eq_left (Q_pos _).le]
  exact VF.N36.mq (by decide:1400000≤502900000)
 have k:1 ≤ U^512:=one_le_pow₀ (VF.N36.one _)
 refine ⟨B35.down l tone.le (div_le_self (zero_le_one.trans k) den53),?_⟩
 rw [alpha,inv_div]
 exact B35.down h (div_nonneg (zero_le_one.trans den53) (zero_le_one.trans k))
  (div_le_self (zero_le_one.trans den53) k)
theorem coord {v:Temp E} (mv:Audible v) (i):XTR.precision.Mod (v i):=by
 have e:hlog 2*(v i)^2≤XTR.sigma v (silence E)^2:=by
  obtain ⟨j,x,⟨⟨⟨_,d⟩,a⟩,b⟩⟩:=(ad (ad (ad start (wordLength E)) v) i).ok
  have l:Rep j (hlog 2) (fun _=>Real.log 2):=Lift.rep_map Real.log (rep_std _ (2:ℝ))
  refine (ple (pm l (pnp 2 (rep_ieval (rep_hfin d) (rep_std _ ℝ) a b)))
   (pnp 2 (sigma53 d a (silent53 d)))).mpr (.of_forall ?_)
  intro k
  simp only [tsum_fintype,sub_zero]
  rw [Real.sq_sqrt (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Finset.single_le_sum (f:=fun t=>( (x k).1.2 t)^2) (fun _ _=>sq_nonneg _) (Finset.mem_univ _)
 have m:=B35.down (VF.N36.mq (by decide:1220000≤502900000))
  (mul_nonneg tone.le (sigpos53 v (silence E))) mv
 have k:=master.2.mul m
 rw [←mul_assoc,inv_mul_cancel₀ tone.ne',one_mul] at k
 apply sqmod53
 apply B35.down ((k.pow 2).add (k.pow 2)) (sq_nonneg _)
 nlinarith only [e,mul_le_mul_of_nonneg_right hlog_two.1 (sq_nonneg (v i))]
theorem hush:loud (silence E)=0:=by
 unfold loud volume
 suffices h:XTR.sigma (silence E) (silence E)=0 by rw [h,mul_zero]
 obtain ⟨j,n,d⟩:=exists_rep_hy (wordLength E)
 exact ((sigma53 d (silent53 d) (silent53 d)).eq_iff (pz j)).mpr (.of_forall fun i=>by simp)
theorem faint (E):Audible (silence E):=by rw [Audible,hush];exact (Q_pos _).le
variable (v w:Temp E)
theorem vol_nn:0≤volume v w :=mul_nonneg tone.le (sigpos53 v w)
theorem vol_comm:volume v w=volume w v:=by
 unfold volume; congr 1
 obtain ⟨j,x,⟨⟨⟨_,d⟩,a⟩,b⟩⟩:=(ad (ad (ad start (wordLength E)) v) w).ok
 refine ((sigma53 d a b).eq_iff (sigma53 d b a)).mpr (.of_forall ?_)
 intro i
 congr 2
 exact tsum_congr fun k=>sub_sq_comm _ _
private lemma button53 (E):Testable (Button E):=by
 rw [testable_iff_card,hcard_hFin]
 have e:Q 1401000 < horizonH:=by
  have a:=((Grow.base_of_le (x:=Q 1401000) le_rfl).trans_much (Q_below 1401000)).abs_lt
  simpa only [abs_of_pos (Q_pos _),abs_of_pos horizon_inf.1] using a
 exact Grow.trans (Much.grow (wordLength_bound E)).weaken (Grow.base_of_le (by
  rw [abs_of_pos (Q_pos _),abs_of_pos horizon_inf.1];exact e.le))
theorem spin_loud (p):loud (XTR.spin p v)=loud v:=by
 haveI:=button53 E
 have a:XTR.spin p v=Pas.hrotate (hsymm p) v:=by
  have l:Legal (fun i=>v (hsymm p i)):=by
   rw [show (fun i=>v (hsymm p i))=(fun i=>Pas.hrotate (hsymm p) v i) from
    funext fun i=>(Pas.hrotate_apply _ _ _).symm]
   exact legal_ieval_const _
  apply arr_ext;intro i
  exact (opack_apply l i).trans (Pas.hrotate_apply _ _ _).symm
 rw [a]
 unfold loud volume; congr 1
 obtain ⟨j,x,⟨⟨⟨_,d⟩,a⟩,b⟩⟩:=(ad (ad (ad start (wordLength E)) v) p).ok
 have l:=rep_hfin d
 have u:Rep j (Pas.hrotate (hsymm p) v) (fun i k=>(x i).1.2 ((x i).2.symm k)):=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
  (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
  (models_push _ _ _ _ _ _ _ models_empty l) (rep_std _ ℝ)) (rep_hsymm l l b)) a)
 refine ((sigma53 d u (silent53 d)).eq_iff (sigma53 d a (silent53 d))).mpr (.of_forall ?_)
 intro i;congr 2
 exact (x i).2.symm.tsum_eq (fun k=>((x i).1.2 k-0)^2)
variable {v w}
theorem vol_mod (mv:Audible v) (mw:Audible w):topS.Mod (volume v w):=by
 have d:XTR.sigma v w^2 ≤
   2*(XTR.sigma v (silence E)^2+XTR.sigma w (silence E)^2):=by
  obtain ⟨j,x,⟨⟨⟨_,d⟩,a⟩,b⟩⟩:=(ad (ad (ad start (wordLength E)) v) w).ok
  have z:=silent53 d
  refine (ple (pnp 2 (sigma53 d a b)) (pm (rep_std j (2:ℝ))
   (pa (pnp 2 (sigma53 d a z)) (pnp 2 (sigma53 d b z))))).mpr (.of_forall ?_)
  intro k
  simp only [tsum_fintype,sub_zero]
  rw [Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),← mul_add]
  rw [mul_left_comm 2]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← Finset.sum_add_distrib,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _=>by nlinarith only [sq_nonneg ((x k).1.2 i+(x k).2 i)]
 have h:topS.Mod (Q 1220000):=VF.N36.mq (by decide:1220000≤1260000)
 have l:topS.Mod (volume v (silence E)):=B35.down h (vol_nn ..) mv
 have r:topS.Mod (volume w (silence E)):=B35.down h (vol_nn ..) mw
 have n:=(l.pow 2).add (r.pow 2)
 apply sqmod53
 apply B35.down (n.add n) (sq_nonneg _)
 unfold volume
 simp only [mul_pow]
 linarith only [mul_le_mul_of_nonneg_left d (sq_nonneg alpha)]
open Classical in
def tooth (v:Temp E):Tooth:=if Soft v then fine else big
theorem crisp (mv:Audible v) :
  topS.Tiny (Normal.htail (loud v) (-(tooth v).radius)):=by
 have h: -(tooth v).radius+loud v^2 ≤ -hlog (Q 2000000):=by
  have d:0≤loud v:=vol_nn ..
  have bound (i j:ℕ) (a:i<j) (p:loud v≤Q i):
     -Q j+loud v^2 ≤ -hlog (Q 2000000):=by
    have l:=Grow.base_of_le (x:=loud v) (y:=Q i) (by
     rw [abs_of_nonneg d,abs_of_pos (Q_pos _)];exact p)
    have m:Grow (Q i) (hlog (Q 2000000)) 1:=
     by
      have y:=((Grow.base_of_le (x:=hlog (Q 2000000)) le_rfl).trans_much (logQ_large 2000000).2.2).abs_lt
      apply Grow.base_of_le
      refine y.le.trans ?_
      rw [abs_of_pos (Q_pos _),abs_of_pos (Q_pos _)]
      exact Q_strictMono.monotone (Nat.zero_le _)
    have u:Grow (Q i) (loud v^2) 1:=by simpa only [sq,one_mul] using l.mul l
    have e:=((u.add m).trans_much (Q_gap a)).abs_lt
    rw [abs_of_pos (Q_pos _)] at e
    linarith only [(le_abs_self _).trans e.le]
  unfold tooth
  split
  · exact bound 977 980 (by decide) (by assumption)
  · exact bound 1220000 1240000 (by decide) mv
 have p:=Q_pos 2000000
 have b:hexp (-(tooth v).radius+loud v^2)≤(Q 2000000)⁻¹:=by
  obtain ⟨j,X,Y,l,r⟩:=pair_rep_hy (-(tooth v).radius+loud v^2) (Q 2000000)
  refine (ple (Lift.rep_map Real.exp l) (pii r)).mpr ?_
  filter_upwards [(ple l (pn (Lift.rep_map Real.log r))).mp h,(plt (pz j) r).mp p] with i a d
  exact (Real.exp_le_exp.mpr a).trans_eq (by rw [Real.exp_neg,Real.exp_log d])
 have k53:Grow topS.v (Normal.htail (loud v) (-(tooth v).radius)) (Q 2000000)⁻¹:=by
  apply Grow.of_abs_le
  rw [abs_of_nonneg (Normal.htail_bounds ..).1]
  exact ((Normal.htail_exp ..).trans b).trans (le_abs_self _)
 refine Grow.trans_much k53 ?_
 intro f
 have k:=Grow.mul f (Grow.refl (Q 2000000))
 rw [one_mul,inv_mul_cancel₀ p.ne'] at k
 exact Q_gap (by decide:1260000<2000000) (Grow.change k (QS_cmp 1260000).1)
end OAI.NumberTheory.RankCircuits.Bisque
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Bisque
open Square Igneous NSA Growth ScaleSeq HX HX.Obj Archive Tally
variable {z:Archive}
namespace Pile
variable [z.Ukulele] [z.Paver] [z.PaverOK]
variable (x y:Pile z)
variable {I:NSA.Obj.{0}}
theorem perm (p:HPerm (Actor z.E))
  (e: ∀ a i,y.grain (ipair a (p i))=x.grain (ipair a i)) :
  z.permActor p x.plant=y.plant:=by
 apply driveActor_of_maps_cut _ x.paved.projects y.paved.projects
 intro t
 simp only [Dust.cut,cut]
 exact PaverOK.perm p fun a i=>by rw [e]
theorem drive (tag:(Arr (Actor z.E) I))
  (e: ∀ i j,tag (isnd i)=tag (isnd j)→x.grain i=x.grain j)
  {A:ActorMat z.E} (a:NF.Audition A) (supp: ∀ i j,A i j≠0→tag i=tag j) :
  z.driveActor A x.plant=x.plant:=by
 apply driveActor_of_maps_cut _ x.paved.projects x.paved.projects
 intro t
 rw [Dust.cut,cut]
 exact PaverOK.drive tag (fun i j eq=>by rw [e i j eq]) a supp
theorem gobo (tag:(Arr (Span z.E) I))
  (e: ∀ i j,tag i=tag j→x.grain i=x.grain j)
  (b: ∀ i,(x.grain i).Box (steps 999)) :
  z.Gobo tag x.plant:=by
 refine ⟨_,x.paved.projects,⟨_,VF.N36.mq (by decide:999≤1000000),x.paved.toRaw_box 999 (x.box b)⟩,?_⟩
 intro t M f supp
 rw [Dust.cut,cut]
 exact PaverOK.project tag (fun i j eq=>by rw [e i j eq]) f supp
end Pile
end OAI.NumberTheory.RankCircuits.Bisque
end
end
section
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming Much → pmc
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Ramp
open NSA Growth ScaleSeq Igneous Leaf Igneous.Radio
open scoped Rack
variable (E:EC.Env)
namespace Kilnbits
open NSA.Pin21 hiding im ad ask
open NSA.Pin25 NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog
scoped instance maskNe:Nonempty (MaskBits E):=by
 refine (ask (ad start (wordLength E)) _).use ?_
 rintro ⟨_,n⟩;exact ⟨∅⟩
scoped instance maskFin:HFinite (MaskBits E):=by
 refine (ask (ad start (wordLength E)) _).use ?_
 rintro ⟨_,n⟩;infer_instance
private lemma sc53 {x g:Hy ℝ} (p:0 ≤ x) (e:x ≤ g):Grow g x 1:=
 ⟨1,by rw [abs_of_nonneg p,pow_one,abs_one,mul_one];exact e.trans ((le_abs_self g).trans (le_max_right _ _))⟩
private lemma mt53 {g x y:Hy ℝ} (a:Grow g x 1) (b:Grow g y 1):Grow g (x*y) 1:=by
 simpa only [one_mul] using a.mul b
private lemma gap53 {g x y:Hy ℝ} (p:Grow g x 1) (h:pmc g 1 y):pmc 2 x y:=
 fun q=>Grow.trans_much p h q.weaken
private lemma log53 {g:Hy ℝ}:Grow g (hlog 2) 1:=
 Grow.of_abs_le (by rw [abs_one,abs_of_nonneg ((by norm_num:(0:Hy ℝ) ≤ 1/2).trans hlog_two.1)];exact hlog_two.2)
private lemma small53 {x:Hy ℝ} {i:ℕ} (e:1 < i) (h:pmc 2 x (Slack i)):x ≤ Slack 1:=by
 have l:=Grow.trans (Much.grow h).weaken (sc53 (Slack_positive i).le le_rfl)
 exact (le_abs_self _).trans ((Much.abs_lt (Grow.trans_much l (Slack_gap e))).le.trans_eq (abs_of_pos (Slack_positive _)))
private lemma bound53 {x:Hy ℝ} {i:ℕ} (e:i ≤ 509999999) (h:pmc 2 x (Q i)):
  Grow (Q 509999999) x 1:=
 Grow.trans (Much.grow h).weaken (sc53 (Q_pos _).le (Q_strictMono.monotone e))
private lemma chipMask53 (n:Hy ℕ):info (HFinset (HFin n))=n*hlog 2:=by
 refine (ask (ad start n) _).use ?_
 rintro ⟨_,n⟩
 simp [Nat.card_eq_fintype_card,Real.log_pow]
theorem chip_info:(pmc 2 (info (Chip E)) (Slack 687000000)):=by
 have a:info (MaskBits E)=wordLength E*hlog 2:=chipMask53 _
 have b:info (fixed Bool)=hlog 2:=by
  have e:hcard (fixed Bool)=2:=
   ((rep_hcard (rep_std .first Bool)).eq_iff (rep_std .first (2:ℕ))).mpr (.of_forall fun _=>by simp)
  rw [info,e,hnatCast_ofNat]
 rw [Chip,DialKey,info_prod,info_prod,a,b]
 have l:=mt53 (bound53 (by decide) (wordLength_bound E)) log53
 have d:Grow (Slack 689000000) (Slack 689000000) 1:=sc53 (Slack_positive _).le le_rfl
 exact Much.add (gap53 (Grow.add l log53) (Q_Slack_gap _))
  (gap53 (Grow.trans (Much.grow (info_reel E)).weaken d) (Slack_gap (by decide)))
theorem coat_info:(pmc 2 (info (Coat E)) (Slack 685000000)):=by
 rw [Coat,info_array,info_array,fin_card,fin_card]
 change (pmc 2 ((breaths:(fixed ℝ))*(((2^full:(fixed ℕ)):(fixed ℝ))*_)) _)
 rw [show (2^full:(fixed ℕ))=QN 1200000 from rfl,breaths,QN_cast,QN_cast]
 have d:Grow (Slack 687000000) (Slack 687000000) 1:=sc53 (Slack_positive _).le le_rfl
 have u (i:ℕ) (e:i ≤ 509999999):Grow (Slack 687000000) (Q i) 1:=
  Grow.trans (Much.grow (gap53 (sc53 (Q_pos _).le (Q_strictMono.monotone e)) (Q_Slack_gap _))).weaken d
 exact gap53 (mt53 (u _ (by decide)) (mt53 (u _ (by decide))
  (Grow.trans (Much.grow (chip_info E)).weaken d))) (Slack_gap (by decide))
scoped instance:Testable (Chip E) :=
 info_testable (small53 (by decide) (chip_info E))
scoped instance:Testable (Coat E) :=
 info_testable (small53 (by decide) (coat_info E))
end Kilnbits
end OAI.NumberTheory.RankCircuits.Ramp
end
end
end
section
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA
open ShelfModel Transfer Transfer.Prog
universe u v
variable {j b:Stage} {p:Prop} {G:Type u} {A:G→Type v} {I:Obj.{v}} {e:Prog.Env G}
variable {s:Sample→G} {y: ∀ i,A (s i)} {x:I} {f: ∀ t,A t}
private abbrev zj:= @Models.reidx j G e s
private abbrev tr67 {P:G→Prop}:= @tr_readProp j G P e s
private abbrev Y {B:Unit→Type v} {w:Sample→B ()}:= @models_push j Unit B I Prog.empty x (fun _=>()) w models_empty
private abbrev Z:= @models_push j G A I e x s y
private abbrev O:= @rep_readType j G A e s
private abbrev zr {h:Fits G A f e I}:= @rep_read j G A f e I h s
private abbrev zf:= @Prog.fits j G A f e I s
private abbrev zd (w:I) (a:Sample→Type v):= @discharge j b p I w a
private abbrev zx (w:I) (a:Type v):= @dischargeFixed j b p I w a
private abbrev zb:=doneBase j p
private abbrev zc:=doneClose b p
private abbrev zs {C:Type u}:= @rep_std j C
private abbrev T {C:Sample→Type v} {w: ∀ i,C i}:= @Rep.reidx j I C x w
private abbrev zu (u:Prog.Env G) (F:G→Type v) {J:Obj.{v}} (w:J):=Prog.push G F J u w
private abbrev za (u:Prog.Env G) (P:G→Prop) {p:Prop} (h:p):=Prog.assumeProof G P p u h
private abbrev zv (u:Prog.Env G) (A:G→Type v) (f: ∀ t,A t) (I:Obj.{v})
 (h:Prog.Fits G A f u I):=Prog.read G A f u I h
private abbrev zn (u:Prog.Env G) (F:G→Type v):=Prog.readType G F u
private abbrev zw (u:Prog.Env G) (P:G→Prop):=Prog.readProp G P u
end
noncomputable section
open OAI.NumberTheory.EllipticRank in
private abbrev zF (z:FQ.Input):=zu OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog.empty (fun _=>FQ.Frame) z.2
end
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
-- Selected terms adapted from Yao Xu,cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostEq → pinEq, AlmostLE → pinLe, Much → pinMuch
open OAI.NumberTheory.RankCircuits.Growth renaming Grow → pinGrow
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA.Transfer
open NSA renaming legal_auto → lA, legal_fun → lF, plot_fun → pF, legal_ieval_const → lI
open NSA.Legal renaming app → lB
open NSA.Plot renaming app → pA
namespace OAI.NumberTheory.EllipticRank
noncomputable section
namespace FQ
open Gems NSA HX Growth
set_option maxHeartbeats 132000 in
set_option synthInstance.maxSize 2048 in
private abbrev upProduct67 {z:Input} (r:Zoom z) (m':Mill r.high) {a b:z.Reg}
 (U:m'.C.Zone (r.up a)) (V:m'.C.Zone (r.up b)):m'.C.Zone (r.up (z.pair a b)):=
 @Zone.prod r.high.G r.high.sig m'.C (r.up a) (r.up b) U V
set_option maxHeartbeats 25000 in
private abbrev family67 {v:Input} (M:Mill v) {I:NSA.Obj.{0}} [h:v.G.Small I] (a:I→v.Reg)
  (U:∀ i,M.C.Zone (a i)):M.C.Zone (@Knobs.pi v.sig.toKnobs I a):=
 @Zone.pi v.G v.sig M.C I h a U
set_option maxHeartbeats 25000 in
private abbrev fam67 {v:Input} (M:Mill v) {I:NSA.Obj.{0}} [h:v.G.Small I] (a:I→v.Reg)
  (U:∀ i,M.C.Zone (a i)):M.C.Zone (v.many a):=
 family67 M a U
set_option maxHeartbeats 25000 in
private abbrev bareImage67 {v:Input} (M:Mill v) (a b:v.Reg) (U:M.C.Zone a) (f:v.Map a b):M.C.Zone b:=
 @Zone.image v.G v.sig M.C a b U f
set_option maxHeartbeats 25000 in
private abbrev upPi67 {z:Input} (r:Zoom z) (M:Mill r.high) {I:NSA.Obj.{0}} [h:z.G.Small I]
  (a:I→z.Reg) (U:∀ i,M.C.Zone (r.up (a i))):M.C.Zone (r.up (z.many a)):=
 @bareImage67 r.high M (r.high.many (r.upFamily a)) (r.up (z.many a))
   (@fam67 r.high M I (h.mono r.le) (r.upFamily a) U) (r.fold a)
section
variable {v:Input}
set_option maxHeartbeats 48000 in
private abbrev bareKer67 (M:Mill v) (a b:v.Reg) (U:M.C.Zone a) (f:v.Map a b):M.C.Zone a:=
 U.ker f
set_option maxHeartbeats 48000 in
private abbrev bareProd67 (M:Mill v) (a b:v.Reg) (U:M.C.Zone a) (V:M.C.Zone b):M.C.Zone (v.pair a b):=
 @Zone.prod v.G v.sig M.C a b U V
set_option maxHeartbeats 48000 in
private abbrev bareIngot67 (M:Mill v) (a:v.Reg) (x:v.Ore a):M.C.Zone a:=M.ingot (a:=a) x
set_option maxHeartbeats 48000 in
private abbrev raisedIngot67 (r:Zoom v) (M:Mill r.high) (a:v.Reg) (x:v.Ore a):M.C.Zone (r.up a):=
 bareIngot67 M (r.up a) x
end
set_option maxHeartbeats 120000 in
set_option synthInstance.maxSize 2048 in
structure Chute {z:Input} (r:Zoom z) (m:Mill z) (m':Mill r.high) where
 drop {a:z.Reg}:m'.C.Zone (r.up a)→m.C.Zone a
 legal_drop:Legal (@drop)
 dim_drop {a} (U:m'.C.Zone (r.up a)):
  (pinEq z.G.v U.dim.val ((@drop a U).dim.val))
 ht_drop {a} (U:m'.C.Zone (r.up a)):
  (pinEq z.G.v ((m'.ht U).val) ((m.ht (@drop a U)).val))
 onto {P:Probe} {a:P→z.Reg} (ha:Legal a)
  {V:∀ i,m.C.Zone (a i)} (h:Legal V):
  ∃ U:∀ i,m'.C.Zone (r.up (a i)),Legal U ∧ ∀ i,@drop (a i) (U i)=V i
 drop_image {a b} (U:m'.C.Zone (r.up a)) (f:z.Map a b):
  @drop b (bareImage67 m' (r.up a) (r.up b) U (r.upMap (a:=a) (b:=b) f))=bareImage67 m a b (@drop a U) f
 drop_ker {a b} (U:m'.C.Zone (r.up a)) (f:z.Map a b):
  @drop a (bareKer67 m' (r.up a) (r.up b) U (r.upMap (a:=a) (b:=b) f))=bareKer67 m a b (@drop a U) f
 drop_prod {a b} (U:m'.C.Zone (r.up a)) (V:m'.C.Zone (r.up b)):
  @drop (z.pair a b) (upProduct67 r m' (a:=a) (b:=b) U V) =
    bareProd67 m a b (@drop a U) (@drop b V)
 drop_ingot {a} {x:z.Ore a} (hx:z.Fine x):
  @drop a (raisedIngot67 r m' a x)=bareIngot67 m a x
 drop_bot {a}:@drop a ⊥ = ⊥
 drop_sup {a} (U V:m'.C.Zone (r.up a)):
  @drop a (U ⊔ V)=@drop a U ⊔ @drop a V
 drop_inf {a} (U V:m'.C.Zone (r.up a)):
  @drop a (U ⊓ V)=@drop a U ⊓ @drop a V
 drop_pi {I:NSA.Obj.{0}} [z.G.Small I] {a:I→z.Reg} (ha:Legal a)
  {U:∀ i,m'.C.Zone (r.up (a i))} (hU:Legal U):
  letI highSmall:r.high.G.Small I:=show r.scale.Small I from (‹z.G.Small I›).mono r.le
  @drop (z.many a) (upPi67 r m' a U)=fam67 m a (fun i=>@drop (a i) (U i))
end FQ
end
end OAI.NumberTheory.EllipticRank
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
-- Selected terms adapted from Yao Xu,cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostEq → pinEq, AlmostLE → pinLe, Much → pinMuch
open OAI.NumberTheory.RankCircuits.Growth renaming Grow → pinGrow
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA.Transfer
open NSA renaming legal_auto → lA, legal_fun → lF, plot_fun → pF, legal_ieval_const → lI
open NSA.Legal renaming app → lB
open NSA.Plot renaming app → pA
namespace OAI.NumberTheory.EllipticRank
noncomputable section
namespace FQ
open Gems NSA HX Growth
namespace Zoom
variable {z:Input} (r:Zoom z) {I:NSA.Obj.{0}}
set_option maxHeartbeats 370000 in
private theorem forwardPlot67 {J:Probe} {a b:J→z.Reg} (u:Plot a) (v:Plot b):
  Plot (fun i=>z.forward67 (a i) (b i)):=by
 unfold Input.forward67
 refine Prog.plot_read _ _ _ ?_
 let T:=Σ _:Unit, Frame
 let U:=Σ q:T, Shape q.2.g
 have ha:=Prog.plot_push T (fun q=>Shape q.2.g)
  (A:=fun _=>z.shapes) (x:=fun i=>(a i).1) (e:=fun _=>zF z) (lA (zF z) J) (plot_val u)
 exact Prog.plot_push U (fun q=>Shape q.1.2.g)
  (A:=fun _=>z.shapes) (x:=fun i=>(b i).1) ha (plot_val v)
set_option maxHeartbeats 475000 in
set_option synthInstance.maxSize 2048 in
theorem legal_fold:
  Legal (fun (I:NSA.Obj.{0}) [z.G.Small I]=> @fold _ r I):=by
 apply legal_fun
 intro Q X h
 apply plot_fun
 intro R f d hd
 apply plot_fun
 intro J t w hw
 have hv:Plot (fun j:J=>r.upFamily (w j)):=by
   apply plot_fun
   intro K l i hi
   exact r.legal_up.map ((hw.reindex l).app hi)
 have hX:Plot (fun j:J=>X (f (t j))):=(h.reindex f).reindex t
 have L:Plot (fun j:J=>show r.high.G.Small (X (f (t j))) from (d (t j)).mono r.le):=plot_proof _
 have U:Plot (fun j:J=>r.high.many (r.upFamily (w j))):=((r.high.legal_many.map hX).app L).app hv
 have V:Plot (fun j:J=>z.many (w j)):=((z.legal_many.map hX).app (hd.reindex t)).app hw
 change Plot (fun j:J=>r.high.forward67 (r.high.many (r.upFamily (w j))) (r.up (z.many (w j))))
 exact forwardPlot67 U (r.legal_up.map V)
set_option maxHeartbeats 370000 in
private theorem backPlot67 {J:Probe} {a b:J→z.Reg} (u:Plot a) (v:Plot b):
  Plot (fun i=>z.back67 (a i) (b i)):=by
 unfold Input.back67
 refine Prog.plot_read _ _ _ ?_
 let T:=Σ _:Unit, Frame
 let U:=Σ q:T, Shape q.2.g
 have ha:=Prog.plot_push T (fun q=>Shape q.2.g)
  (A:=fun _=>z.shapes) (x:=fun i=>(a i).1) (e:=fun _=>zF z) (lA (zF z) J) (plot_val u)
 exact Prog.plot_push U (fun q=>Shape q.1.2.g)
  (A:=fun _=>z.shapes) (x:=fun i=>(b i).1) ha (plot_val v)
set_option maxHeartbeats 475000 in
set_option synthInstance.maxSize 2048 in
theorem legal_spread:
  Legal (fun (I:NSA.Obj.{0}) [z.G.Small I]=> @spread _ r I):=by
 apply legal_fun
 intro Q X h
 apply plot_fun
 intro R f d hd
 apply plot_fun
 intro J t w hw
 have hv:Plot (fun j:J=>r.upFamily (w j)):=by
   apply plot_fun
   intro K l i hi
   exact r.legal_up.map ((hw.reindex l).app hi)
 have hX:Plot (fun j:J=>X (f (t j))):=(h.reindex f).reindex t
 have L:Plot (fun j:J=>show r.high.G.Small (X (f (t j))) from (d (t j)).mono r.le):=plot_proof _
 have U:Plot (fun j:J=>r.high.many (r.upFamily (w j))):=((r.high.legal_many.map hX).app L).app hv
 have V:Plot (fun j:J=>z.many (w j)):=((z.legal_many.map hX).app (hd.reindex t)).app hw
 change Plot (fun j:J=>r.high.back67 (r.up (z.many (w j))) (r.high.many (r.upFamily (w j))))
 exact backPlot67 (r.legal_up.map V) U
private lemma forwardBack67 (w:Input) (x y:w.Reg) (h:x=y):
 @Knobs.Arr.comp w.knobs y x y (w.forward67 x y) (w.back67 y x)=Knobs.id (K:=w.knobs) y:=by
 subst x
 rw [w.forward67_self,w.back67_self]
 exact w.comp67 (a:=y) (b:=y) (Knobs.id (K:=w.knobs) y)
private lemma backForward67 (w:Input) (x y:w.Reg) (h:x=y):
 @Knobs.Arr.comp w.knobs x y x (w.back67 y x) (w.forward67 x y)=Knobs.id (K:=w.knobs) x:=by
 subst y
 rw [w.forward67_self,w.back67_self]
 exact w.comp67 (a:=x) (b:=x) (Knobs.id (K:=w.knobs) x)
private lemma projForward67 (w:Input) (x y:w.Reg) (h:x=y) (a:I→w.Reg) (i:I):
 @Knobs.Arr.comp w.knobs x y (a i) (w.eval67 y a i) (w.forward67 x y)=w.eval67 x a i:=by
 subst y
 rw [w.forward67_self]
 exact w.comp67 (a:=x) (b:=a i) (w.eval67 x a i)
variable [z.G.Small I]
set_option maxHeartbeats 475000 in
set_option synthInstance.maxSize 2048 in
theorem fold_spread {a:I→z.Reg} (ha:Legal a:=by solve_by_elim [legal_auto]):
  @Knobs.Arr.comp r.high.knobs _ _ _ (r.fold a) (r.spread a)=Knobs.id _:=by
 let X:=r.high.many (r.upFamily a)
 let Y:=r.up (z.many a)
 have eq:X=Y:=Subtype.ext (r.many_val ha)
 exact forwardBack67 r.high X Y eq
set_option maxHeartbeats 475000 in
set_option synthInstance.maxSize 2048 in
theorem spread_fold {a:I→z.Reg} (ha:Legal a:=by solve_by_elim [legal_auto]):
  @Knobs.Arr.comp r.high.knobs _ _ _ (r.spread a) (r.fold a)=Knobs.id _:=by
 let X:=r.high.many (r.upFamily a)
 let Y:=r.up (z.many a)
 have eq:X=Y:=Subtype.ext (r.many_val ha)
 exact backForward67 r.high X Y eq
set_option maxHeartbeats 475000 in
set_option synthInstance.maxSize 2048 in
theorem eval_fold {a:I→z.Reg} (i:I) (ha:Legal a:=by solve_by_elim [legal_auto]):
  @Knobs.Arr.comp r.high.knobs _ _ _ (r.upMap (z.eval a i)) (r.fold a) =
  @Knobs.eval r.high.knobs I (r.upFamily a) i:=by
 let X:=r.high.many (r.upFamily a)
 let Y:=r.up (z.many a)
 have eq:X=Y:=Subtype.ext (r.many_val ha)
 exact projForward67 r.high X Y eq (r.upFamily a) i
end Zoom
end FQ
end
end OAI.NumberTheory.EllipticRank
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
-- Selected terms adapted from Yao Xu,cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostEq → pinEq, AlmostLE → pinLe, Much → pinMuch
open OAI.NumberTheory.RankCircuits.Growth renaming Grow → pinGrow
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA.Transfer
open NSA renaming legal_auto → lA, legal_fun → lF, plot_fun → pF, legal_ieval_const → lI
open NSA.Legal renaming app → lB
open NSA.Plot renaming app → pA
namespace OAI.NumberTheory.EllipticRank
noncomputable section
namespace FQ
open OAI.NumberTheory.RankCircuits NSA Growth HX
variable {z:Input} {r:Zoom z} {m:Mill z} {M:Mill r.high}
structure Cable (_:Chute r m M) (A:r.high.sig.Wire) (a:z.sig.Wire) where
 out:r.high.sig.Arr A (r.up a)
 back:r.high.sig.Arr (r.up a) A
 clean (p:M.C.Pin ⊤ A):M.C.act back (M.C.act out p)=p
variable {c:Chute r m M}
variable {X Y Z T:M.C.Obj} {x y v t:m.C.Obj}
variable {I J:NSA.Obj.{0}} [z.G.Small I] [z.G.Small J]
namespace Cable
variable {A B:r.high.sig.Wire} {a b:z.sig.Wire} (p:Cable c A a) (q:Cable c B b)
def zip (U:M.C.Zone A):=@Chute.drop z r m M c a (U.image p.out)
theorem legal_zip:Legal p.zip:=by unfold zip;exact fun I=>pF fun J r_1 x a_1=>pA (pA (c.legal_drop J) (lA a J)) (pA (pA (pA (pA (Zone.legal_image J) (lA A J)) (lA
 (Zoom.up r a) J)) a_1) (lA p.out J))
@[simp] theorem zip_bot:p.zip ⊥ = ⊥:=by simp [zip,c.drop_bot]
@[simp] theorem zip_sup (U V:M.C.Zone A):
  p.zip (U ⊔ V)=p.zip U ⊔ p.zip V:=by
 unfold zip;rw [← c.drop_sup];congr 1
 apply Zone.ext
 intro u
 simp only [Zone.mem_image,Zone.mem_sup]
 constructor
 · rintro ⟨_,⟨x,hx,y,hy,rfl⟩,rfl⟩
   exact ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,by simp⟩
 · rintro ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩
   exact ⟨_,⟨x,hx,y,hy,rfl⟩,by simp⟩
@[simp] theorem zip_inf (U V:M.C.Zone A):
  p.zip (U ⊓ V)=p.zip U ⊓ p.zip V:=by
 unfold zip;rw [← c.drop_inf];congr 1
 apply Zone.ext
 intro u
 simp only [Zone.mem_image,Zone.mem_inf]
 constructor
 · rintro ⟨x,⟨hx,hy⟩,rfl⟩
   exact ⟨⟨x,hx,rfl⟩,x,hy,rfl⟩
 · rintro ⟨⟨x,hx,rfl⟩,y,hy,h⟩
   have:=congrArg (M.C.act p.back) h
   rw [p.clean,p.clean] at this
   subst y;exact ⟨x,⟨hx,hy⟩,rfl⟩
theorem mono:Monotone p.zip:=fun _ _ h=>inf_eq_left.mp (by rw [←zip_inf,inf_eq_left.mpr h])
theorem equal_weight {w:∀ {B},M.C.Zone B→ r.high.G.R} (hw:IsWeight (@w)) (U:M.C.Zone A):
  w (U.image p.out)=w U:=by
 have h:(U.image p.out).image p.back=U:=by
  apply Zone.ext
  intro t
  simp [←Zone.image_comp,Zone.mem_image,p.clean]
 apply le_antisymm (hw.image_le ..)
 simpa only [h] using hw.image_le (U.image p.out) p.back
set_option maxHeartbeats 1250000 in
set_option synthInstance.maxSize 2048 in
theorem dim_zip (U:M.C.Zone A):
  (pinEq (z.G.v) (U.dim.val) ((p.zip U).dim.val)):=by
 rw [←p.equal_weight dim_isWeight U]
 exact c.dim_drop (a:=a) (U.image p.out)
set_option maxHeartbeats 1250000 in
set_option synthInstance.maxSize 2048 in
theorem ht_zip (U:M.C.Zone A):
  (pinEq (z.G.v) ((M.ht U).val) ((m.ht (p.zip U)).val)):=by
 rw [←p.equal_weight M.ht_isWeight U]
 exact c.ht_drop (a:=a) (U.image p.out)
end Cable
end FQ
end
end OAI.NumberTheory.EllipticRank
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
-- Selected terms adapted from Yao Xu,cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostEq → pinEq, AlmostLE → pinLe, Much → pinMuch
open OAI.NumberTheory.RankCircuits.Growth renaming Grow → pinGrow
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA.Transfer
open NSA renaming legal_auto → lA, legal_fun → lF, plot_fun → pF, legal_ieval_const → lI
open NSA.Legal renaming app → lB
open NSA.Plot renaming app → pA
namespace OAI.NumberTheory.EllipticRank
noncomputable section
namespace FQ
open OAI.NumberTheory.RankCircuits NSA Growth HX
variable {z:Input} {r:Zoom z} {m:Mill z} {M:Mill r.high}
structure Shuttle (c:Chute r m M) (X:M.C.Obj) (x:m.C.Obj)
  extends Cable c X.wire x.wire where
 num:toCable.zip X.num=x.num
 den:toCable.zip X.den=x.den
namespace Shuttle
variable {c:Chute r m M}
variable {X Y Z T:M.C.Obj} {x y v t:m.C.Obj}
variable {I J:NSA.Obj.{0}} [z.G.Small I] [z.G.Small J]
variable (p:Shuttle c X x) (q:Shuttle c Y y) (k:Shuttle c Z v)
def send (U:X.Sub):x.Sub where
 zone:=p.zip U.zone
 lo:=p.den ▸ p.mono U.lo
 hi:=p.num ▸ p.mono U.hi
theorem legal_send:Legal p.send:=by
 refine lF fun J U h=>?_
 exact p.legal_zip.map ((Obj.Sub.legal_zone.map (lA X J)).app h)
theorem zone (U:X.Sub):(p.send U).zone=p.zip U.zone:=rfl
@[simp] theorem send_top:p.send ⊤ = ⊤:= Obj.Sub.zone_injective p.num
@[simp] theorem send_bot:p.send ⊥ = ⊥:= Obj.Sub.zone_injective p.den
@[simp] theorem send_inf (U V:X.Sub):
  p.send (U ⊓ V)=p.send U ⊓ p.send V:=
 Obj.Sub.zone_injective (p.zip_inf _ _)
@[simp] theorem send_sup (U V:X.Sub):
  p.send (U ⊔ V)=p.send U ⊔ p.send V:=
 Obj.Sub.zone_injective (p.zip_sup _ _)
theorem send_mono:Monotone p.send:=fun _ _ h =>
 Obj.Sub.zone_le.mp (p.mono (Obj.Sub.zone_le.mpr h))
theorem ht_send (U:X.Sub):
  (pinEq (z.G.v) ((M.ht U.zone).val) ((m.ht (p.send U).zone).val)):=
 p.ht_zip U.zone
set_option maxHeartbeats 1100000 in
set_option synthInstance.maxSize 2048 in
theorem dim_send (U:X.Sub):
  (pinEq (z.G.v) (U.dim.val) ((p.send U).dim.val)):=by
 unfold Obj.Sub.dim;rw [zone,←p.den]
 rw [Scale.R.val_sub,Scale.R.val_sub]
 change (pinMuch (z.G.v) (_-_) (1))
 rw [sub_sub_sub_comm]
 exact Scale.Tiny.sub (p.dim_zip U.zone) (p.dim_zip X.den)
end Shuttle
end FQ
end
end OAI.NumberTheory.EllipticRank
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
-- Selected terms adapted from Yao Xu,cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostEq → pinEq, AlmostLE → pinLe, Much → pinMuch
open OAI.NumberTheory.RankCircuits.Growth renaming Grow → pinGrow
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA.Transfer
open NSA renaming legal_auto → lA, legal_fun → lF, plot_fun → pF, legal_ieval_const → lI
open NSA.Legal renaming app → lB
open NSA.Plot renaming app → pA
namespace OAI.NumberTheory.EllipticRank
noncomputable section
namespace FQ
open OAI.NumberTheory.RankCircuits NSA Growth HX
variable {z:Input} {r:Zoom z} {m:Mill z} {M:Mill r.high}
-- Provided by B067Lead
namespace Shuttle
variable {c:Chute r m M}
variable {X Y Z T:M.C.Obj} {x y v t:m.C.Obj}
variable {I J:NSA.Obj.{0}} [z.G.Small I] [z.G.Small J]
variable (p:Shuttle c X x) (q:Shuttle c Y y) (k:Shuttle c Z v)
def Knot (f:(HX.Hom (X) (Y))) (g:(HX.Hom (x) (y))):Prop:=
 ∃ a:Spell f,∃ b:Spell g,∀ u:M.C.Pin ⊤ X.wire,
  M.C.act q.out (M.C.act a.val u) =
   M.C.act (r.upMap b.val) (M.C.act p.out u)
namespace Knot
theorem id:p.Knot p (Hom.id X) (Hom.id x):=by
 refine ⟨Spell.id X,Spell.id x,λ u=> ?_⟩
 change M.C.act p.out (M.C.act (Knobs.id _) u)=M.C.act (Knobs.id _) (M.C.act p.out u)
 simp
theorem zero:p.Knot q 0 0:=by
 refine ⟨Spell.zero _ _,Spell.zero _ _,λ u=> ?_⟩
 change M.C.act q.out (M.C.act 0 u)=M.C.act 0 (M.C.act p.out u)
 simp
end Knot
end Shuttle
end FQ
end
end OAI.NumberTheory.EllipticRank
end
