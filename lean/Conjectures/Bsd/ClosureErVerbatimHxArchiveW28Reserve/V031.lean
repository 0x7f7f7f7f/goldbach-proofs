import Conjectures.Bsd.ClosureErVerbatimHxArchiveW28Reserve.V030
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostLE → leQ30
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostEq → eq30
/- SPDX-License-Identifier: Apache-2.0
  Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2. -/
open OAI.NumberTheory.RankCircuits.NSA renaming Legal → Lg, legal_fun → lF, plot_fun → pF, legal_all → lA, plot_proof → pP
namespace OAI.NumberTheory.RankCircuits.NSA
private alias Plot.a:=Plot.app
private alias Legal.m:=Legal.map
section
variable {A:Sort*}{B:A->Type*}{C:∀ a,B a->Type*}
 {S T U:Space}[Law A S][∀ a,Law (B a) T][∀ a b,Law (C a b) U]
private lemma a3 {f:∀ i x,C i x}{u:∀ i,B i}(hf:Lg f)(hu:Lg u):
  Lg (fun i=>f i (u i)):=
 lF fun _ _ h=>(hf.m h).a (hu.m h)
end
section
variable {A:Sort*}{B:Type*}{C:B->Type*}
 {S T U:Space}[Law A S][Law B T][∀ b,Law (C b) U]
private lemma c3 {f:∀ x,C x}{u:A->B}(hf:Lg f)(hu:Lg u):
  Lg (fun i=>f (u i)):=
 lF fun _ _ h=>hf.m (hu.m h)
end
end OAI.NumberTheory.RankCircuits.NSA
namespace OAI.NumberTheory.RankCircuits
open HX.Obj renaming legal_prod → oP
section
namespace NSA
open HX HX.Obj
namespace Guide30
variable {G:Scale}{κH:HX.Sig G}{H:HX G κH}{P:NSA.Obj.{3}}
lemma pg [H.Wealth] {X Y:P->H.Obj}{f:∀ i,Hom (X i) (Y i)}
 (x:Petit X)(y:Petit Y)(k:Petit f):Richly (fun i=>(f i).graph):=by
 refine Sub.rich_petit ⟨a3 (c3 (oP (C:=H)) x.legal) y.legal,(x.small.and y.small).mp ?_⟩
  ⟨lF fun _ _ h=>k.legal.m h,(x.small.and (y.small.and k.small)).mp ?_⟩
 ·intro i j e;rw [eq_of_heq e.1,eq_of_heq e.2]
 ·rintro i j ⟨a,b,c⟩
  exact (show ∀ {U V U' V':H.Obj}{u:Hom U V}{v:Hom U' V'},U=U'->V=V'->u≍v->u.graph≍v.graph from
   by rintro _ _ _ _ _ _ rfl rfl e;rw [eq_of_heq e]) (eq_of_heq a) (eq_of_heq b) c
lemma pt3 {A B:Type*}{D:A→B→Type*}{E:∀ x y,D x y→Type*}
 {S T U V:Space}[Law A S][Law B T][∀ x y,Law (D x y) U][∀ x y z,Law (E x y z) V]
 {f:∀ x y z,E x y z}{x:P→A}{y:P→B}{z:∀ i,D (x i) (y i)}
 (h:Lg f)(a:Petit x)(b:Petit y)(c:Petit z):Petit (fun i=>f (x i) (y i) (z i)):=by
 refine ⟨lF fun _ _ j=>((h.m (a.legal.m j)).a (b.legal.m j)).a (c.legal.m j),
  (a.small.and (b.small.and c.small)).mp ?_⟩
 rintro i j ⟨u,v,w⟩
 exact (show ∀ {i j:A}{s t:B}{p:D i s}{q:D j t},i=j→s=t→p≍q→f i s p≍f j t q from
  by rintro _ _ _ _ _ _ rfl rfl e;rw [eq_of_heq e]) (eq_of_heq u) (eq_of_heq v) w
lemma pt2 {A B:Type*}{S T:Space}[Law A S][Law B T]{f:P→A→B}{x:P→A}
 (a:Petit f)(b:Petit x):Petit (fun i=>f i (x i)):=
 ⟨a3 a.legal b.legal,(a.small.and b.small).mp fun i j e=>by rw [eq_of_heq e.1,eq_of_heq e.2]⟩

lemma wayAt {A B:Type*} {D:A→B→Type*}
  {S T U:Space} [Law A S] [Law B T] [∀ x y,Law (D x y) U]
  {x:P→HPrime→A} {y:P→HPrime→B} {f:∀ i p,D (x i p) (y i p)} {p:P→HPrime}
  (a:Petit x) (b:Petit y) (c:Petit f) (k:Petit p) : Petit (fun i=>f i (p i)):=by
 refine ⟨lF fun _ _ j=>(c.legal.m j).a (k.legal.m j),
  (a.small.and (b.small.and (c.small.and k.small))).mp ?_⟩
 rintro i j ⟨u,v,w,e⟩
 rw [eq_of_heq e]
 exact (show ∀ {X Y:HPrime→A}{V W:HPrime→B}{i:∀ p,D (X p) (V p)}{j:∀ p,D (Y p) (W p)},
  X=Y→V=W→i≍j→∀ p,i p≍j p from
   by rintro _ _ _ _ _ _ rfl rfl h;rw [eq_of_heq h];intros;rfl) (eq_of_heq u) (eq_of_heq v) w _
lemma total {s:HFinset hPrimes} [G.Light s] {f:P→HPrime→G.R}
 (hf:∀ (J:NSA.Obj.{3}) (r:J→P),IsInternal r→∀ k:J→HPrime,Petit k→TwoWay (fun j=>f (r j) (k j))):
 TwoWay (fun i=>Scale.sumOn s (f i)):=by
 have : HMeasure.SlimSupport (HMeasure.count s):=Scale.count_slim G s
 exact Mask.reval_twoway (D:=fun _:P=>hPrimes) (μ:=fun _=>HMeasure.count s) (f:=f)
  (Petit.of_knotted (Knotted.const _) (lF fun _ _ _=>(lA _).plot))
  (Petit.of_knotted (Knotted.const _) (lF fun _ _ _=>(lA _).plot)) hf
end Guide30
end NSA
end
end OAI.NumberTheory.RankCircuits
namespace OAI.NumberTheory.RankCircuits
namespace NSA
private lemma Plot.r3 {I:Probe} {α:I→Sort _} {S:Space} [∀ i,Law (α i) S] {x:∀ i,α i}
    (h:Plot x) {J:Probe} (r:Arr J I):Plot (fun j=>x (r j)):=h.reindex r
end NSA
-- Unit OAI.NumberTheory.RankCircuits.HX.RollPi
section
noncomputable section
namespace HX
open NSA
variable {G:Scale} {kx:Sig G} {C:HX G kx} [C.Rolls] {s:Obs G}
variable {A B:kx.Wire} {X Y:C.Obj} {t u:G.R}
variable {I:NSA.Obj.{0}} {F:I→C.Obj}
namespace Obj.El
@[simp] theorem eval_roll [G.Small I] (x:(HX.Obj.pi (fun i=>F i)).El s) (t:G.R) (i:I):
   (x.roll t).eval i=(x.eval i).roll t:=
 Hom.apply_roll _ x t
lemma pi_roll [G.Small I] [s.q.Small I] {x:∀ i,(F i).El s}
   (hF:Legal F:=by first | assumption | exact legal_fun fun _ _ _=>(legal_all _).plot) (hx:Legal x:=by first | assumption | exact legal_fun fun _ _ _=>(legal_all _).plot):
   pi (fun i=>(x i).roll t)=(pi x).roll t:=by
 have h:Legal (fun i=>(x i).roll t):=
   legal_fun fun _ _ a=>((legal_roll t).map (hF.map a)).app (hx.map a)
 apply pi_ext
 intro i
 rw [eval_roll,eval_pi hF h,eval_pi hF hx]
lemma sum_roll [s.q.Small I] {x:I→X.El s} (hx:Legal x:=by first | assumption | exact legal_fun fun _ _ _=>(legal_all _).plot):
   (HX.Obj.El.sum (fun i=>(x i).roll t))=(HX.Obj.El.sum (fun i=>x i)).roll t:=by
 have:=s.small I
 simp only [sum]
 have c:Legal (fun _:I=>X):=legal_fun fun _ _ _=>(legal_all X).plot
 rw [pi_roll c hx,Hom.apply_roll]
end Obj.El
namespace Obj.Sub
variable [G.Small I] {U:I→X.Sub}
lemma roll_join (hU:Legal U:=by first | assumption | exact legal_fun fun _ _ _=>(legal_all _).plot):
   (HX.Obj.Sub.join (fun i=>U i)).roll t=HX.Obj.Sub.join (fun i=>(U i).roll t):=by
 apply eq_of_forall_ge_iff
 have h:Legal (fun i=>(U i).roll t):=
   legal_fun fun _ _ a=>((legal_roll.map (legal_all X).plot).app (hU.map a)).app (legal_all t).plot
 intro W
 rw [roll_le,join_le_iff hU,join_le_iff h]
 simp only [roll_le]
lemma back_meet (hU:Legal U:=by first | assumption | exact legal_fun fun _ _ _=>(legal_all _).plot):
   (HX.Obj.Sub.meet (fun i=>U i)).back t=HX.Obj.Sub.meet (fun i=>(U i).back t):=by
 have h:Legal (fun i=>(U i).back t):=
   legal_fun fun _ _ a=>((legal_back.map (legal_all X).plot).app (hU.map a)).app (legal_all t).plot
 apply ext
 intro x
 rw [mem_back,mem_meet hU,mem_meet h]
 simp only [mem_back]
variable {V:∀ i,(F i).Sub}
lemma roll_pi (hF:Legal F:=by first | assumption | exact legal_fun fun _ _ _=>(legal_all _).plot) (hV:Legal V:=by first | assumption | exact legal_fun fun _ _ _=>(legal_all _).plot):
   (pi V).roll t=pi (fun i=>(V i).roll t):=by
 have h:Legal (fun i=>(V i).roll t):=
   legal_fun fun _ _ a=>((legal_roll.map (hF.map a)).app (hV.map a)).app (legal_all t).plot
 have l:Legal (fun i=>(Hom.single F i).image (V i)):=by
   refine legal_fun fun _ _ a=>?_
   have k:=(((Hom.legal_single.map (legal_all I).plot).app (legal_all (inferInstance:G.Small I)).plot).app hF.plot).app a
   exact (((Hom.legal_image.map (hF.map a)).app (legal_all (HX.Obj.pi F)).plot).app k).app (hV.map a)
 rw [pi_eq_join hF hV,pi_eq_join hF h,roll_join l]
 simp only [Hom.image_roll]
lemma back_pi (hF:Legal F:=by first | assumption | exact legal_fun fun _ _ _=>(legal_all _).plot) (hV:Legal V:=by first | assumption | exact legal_fun fun _ _ _=>(legal_all _).plot):
   (pi V).back t=pi (fun i=>(V i).back t):=by
 have h:Legal (fun i=>(V i).back t):=
   legal_fun fun _ _ a=>((legal_back.map (hF.map a)).app (hV.map a)).app (legal_all t).plot
 apply ext
 intro x
 rw [mem_back,mem_pi hF hV,mem_pi hF h]
 simp only [Obj.El.eval_roll,mem_back]
end Obj.Sub
variable [G.Small I]
namespace Obj
lemma rollIm_pi (hF:Legal F:=by first | assumption | exact legal_fun fun _ _ _=>(legal_all _).plot):
   (HX.Obj.pi (fun i=>F i)).rollIm t=Sub.pi (fun i=>(F i).rollIm t):=by
 have h:Legal (fun i=>(⊤:(F i).Sub)):=
   legal_fun fun _ _ a=>Sub.legal_top.map (hF.map a)
 rw [rollIm,← Sub.pi_top hF,Sub.roll_pi hF h];rfl
lemma rollKer_pi (hF:Legal F:=by first | assumption | exact legal_fun fun _ _ _=>(legal_all _).plot):
   (HX.Obj.pi (fun i=>F i)).rollKer t=Sub.pi (fun i=>(F i).rollKer t):=by
 have h:Legal (fun i=>(⊥:(F i).Sub)):=
   legal_fun fun _ _ a=>Sub.legal_bot.map (hF.map a)
 rw [rollKer,← Sub.pi_bot (A:=F),Sub.back_pi hF h];rfl
end Obj
end HX
end
end
-- Unit OAI.NumberTheory.RankCircuits.Square.WC.Delta
section
noncomputable section
namespace HX
open NSA Obj
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {X Y:C.Obj}
namespace Sizes
end Sizes
open scoped Sizes
namespace Obj.Sub
def delta (U V:X.Sub):G.R:=U.leak V + V.leak U
set_option synthInstance.maxSize 2048 in
lemma legal_delta:Legal (@delta G _ C):=by
 refine legal_fun fun _ _ a=>plot_fun fun _ r _ b=>plot_fun fun _ s _ c=>?_
 have k:=legal_leak.map ((a.r3 r).r3 s)
 have u:=b.r3 s
 exact (Scale.legal_add.map ((k.app u).app c)).app ((k.app c).app u)
variable (U V W:X.Sub)
lemma delta_comm:U.delta V=V.delta U:=add_comm ..
lemma delta_nonneg:0≤U.delta V:=add_nonneg (U.leak_nonneg V) (V.leak_nonneg U)
@[simp] theorem delta_self:U.delta U=0:=by simp [delta]
@[simp] theorem delta_bot:U.delta ⊥=U.dim:=by simp [delta]
@[simp] theorem bot_delta:(⊥:X.Sub).delta U=U.dim:=by simp [delta]
lemma leak_le_delta:U.leak V≤U.delta V:=le_add_of_nonneg_right (V.leak_nonneg U)
lemma delta_eq:U.delta V=(U ⊔ V).dim - (U ⊓ V).dim:=by
 rw [delta,leak_eq,leak,inf_comm V]
 abel
lemma delta_le_dim:U.delta V≤X.dim:=by rw [delta_eq];exact (sub_le_self _ (U ⊓ V).dim_nonneg).trans (U ⊔ V).dim_le
lemma delta_triangle:U.delta W≤U.delta V + V.delta W:=by
 unfold delta
 linarith only [U.leak_triangle V W,W.leak_triangle V U]
@[simp] theorem delta_eq_zero:U.delta V=0↔U=V:=by
 rw [delta,add_eq_zero_iff_of_nonneg (leak_nonneg ..) (leak_nonneg ..),
   leak_eq_zero,leak_eq_zero]
 exact le_antisymm_iff.symm
end Obj.Sub
namespace Sizes
end Sizes
namespace Hom
variable (f:HX.Hom X Y) (U U':X.Sub) (V V':Y.Sub)
def stop (U:X.Sub) (V:Y.Sub):X.Sub:=U ⊓ f.preimage V
def pass (U:X.Sub) (V:Y.Sub):Y.Sub:=f.image U ⊔ V
set_option synthInstance.maxSize 2048 in
lemma legal_stop:Legal (@stop G _ C):=by
 refine legal_fun fun _ _ x=>plot_fun fun _ r _ y=>plot_fun fun _ s _ f=>
   plot_fun fun _ t _ u=>plot_fun fun _ w _ v=>?_
 have a:=(((x.r3 r).r3 s).r3 t).r3 w
 have b:=((y.r3 s).r3 t).r3 w
 have c:=(f.r3 t).r3 w
 have m:=(((legal_preimage.map a).app b).app c).app v
 exact ((Sub.legal_inf.map a).app (u.r3 w)).app m
set_option synthInstance.maxSize 2048 in
lemma legal_pass:Legal (@pass G _ C):=by
 refine legal_fun fun _ _ x=>plot_fun fun _ r _ y=>plot_fun fun _ s _ f=>
   plot_fun fun _ t _ u=>plot_fun fun _ w _ v=>?_
 have a:=(((x.r3 r).r3 s).r3 t).r3 w
 have b:=((y.r3 s).r3 t).r3 w
 have c:=(f.r3 t).r3 w
 have m:=(((legal_image.map a).app b).app c).app (u.r3 w)
 exact ((Sub.legal_sup.map b).app m).app v
lemma dim_stop_pass:(f.stop U V).dim + (f.pass U V).dim=U.dim + V.dim:=by
 have e:=f.leak_image U V
 rw [Sub.leak_eq,Sub.leak] at e
 unfold stop pass
 linarith only [e]
lemma stop_mono {U U':X.Sub} {V V':Y.Sub} (h:U≤U') (k:V≤V'):
   f.stop U V≤f.stop U' V':=
 inf_le_inf h (f.preimage_mono k)
lemma pass_mono {U U':X.Sub} {V V':Y.Sub} (h:U≤U') (k:V≤V'):
   f.pass U V≤f.pass U' V':=
 sup_le_sup (f.image_mono h) k
lemma leak_stop_pass:
   (f.stop U V).leak (f.stop U' V') + (f.pass U V).leak (f.pass U' V')≤
     U.leak U' + V.leak V':=by
 have h:f.stop (U ⊓ U') (V ⊓ V')≤f.stop U V ⊓ f.stop U' V':=
   le_inf (f.stop_mono inf_le_left inf_le_left) (f.stop_mono inf_le_right inf_le_right)
 have k:f.pass (U ⊓ U') (V ⊓ V')≤f.pass U V ⊓ f.pass U' V':=
   le_inf (f.pass_mono inf_le_left inf_le_left) (f.pass_mono inf_le_right inf_le_right)
 unfold Sub.leak
 linarith only [Sub.dim_mono h,Sub.dim_mono k,
   f.dim_stop_pass (U ⊓ U') (V ⊓ V'),f.dim_stop_pass U V]
lemma delta_stop_pass:
   (f.stop U V).delta (f.stop U' V') + (f.pass U V).delta (f.pass U' V')≤
     U.delta U' + V.delta V':=by
 unfold Sub.delta
 linarith only [f.leak_stop_pass U U' V V',f.leak_stop_pass U' U V' V]
lemma stop_le:f.stop U V≤U:=inf_le_left
lemma le_pass:V≤f.pass U V:=le_sup_right
lemma image_stop:f.image (f.stop U V)≤V:=image_le.mpr inf_le_right
lemma image_le_pass:f.image U≤f.pass U V:=le_sup_left
@[simp] theorem mem_stop {U:X.Sub} {V:Y.Sub} {s:Obs G} {x:X.El s}:
   (f.stop U V).contains x↔(U).contains x∧(V).contains (f x):=by simp [stop]
@[simp] theorem stop_bot:f.stop U ⊥=U ⊓ f.ker:=by simp [stop]
@[simp] theorem pass_bot:f.pass U ⊥=f.image U:=by simp [pass]
@[simp] theorem id_stop:(id X).stop U U'=U ⊓ U':=by apply Sub.ext;intro x;simp
@[simp] theorem id_pass:(id X).pass U U'=U ⊔ U':=by
 have h:(id X).image U=U:=by apply Sub.ext;intro x;simp [Hom.mem_image]
 rw [pass,h]
lemma delta_image_le:(f.image U).delta (f.image U')≤U.delta U':=
 (add_le_add) (f.leak_image_le ..) (f.leak_image_le ..)
lemma Injective.delta_image {f:HX.Hom X Y} (h:f.Injective):
   (f.image U).delta (f.image U')=U.delta U':=by simp [Sub.delta,h.leak_image]
end Hom
end HX
end
end
-- Unit OAI.NumberTheory.RankCircuits.Square.Modify.Portal
section
noncomputable section
namespace Square
open NSA Growth HX HX.Obj
variable {G:Scale} {κH:HX.Sig G} {H:HX G κH} {X Y Z X' Y' Z':H.Obj}
 {s:Obs G}
set_option synthInstance.maxSize 2048 in
structure Portal (X X':H.Obj) where
 src:H.Obj
 i:HX.Hom src X
 j:HX.Hom src X'
abbrev lawSpace (α:Type*) {S:Space} [Law α S]:=S
namespace Portal
abbrev space {κH:HX.Sig G} (H:HX G κH):=
 (lawSpace H.Obj).prod (H.zoneSpace.prod H.zoneSpace)
set_option synthInstance.maxSize 2048 in
instance:Law (Portal X X') (space H):=
 Law.pull (β:=Σ S,(HX.Hom S X) × (HX.Hom S X')) (fun p=>⟨p.src,p.i,p.j⟩)
set_option synthInstance.maxSize 2048 in
instance:AllLegal (Portal X X'):=
 ⟨fun p I=>⟨legal_all p.src I,legal_all p.i I,legal_all p.j I⟩⟩
set_option synthInstance.maxSize 2048 in
lemma legal_mk:Legal (@mk G _ H):=by
 refine legal_fun fun SI0 oI0 hI0=>?_
 refine plot_fun fun SI1 rI1 oI1 hI1=>?_
 refine plot_fun fun SI2 rI2 oI2 hI2=>?_
 refine plot_fun fun SI3 rI3 oI3 hI3=>?_
 refine plot_fun fun I rI4 j hj=>?_
 let X:=fun i₀:I=>oI0 (rI1 (rI2 (rI3 (rI4 i₀))))
 have hX:Plot X:=((((hI0.r3 rI1).r3 rI2).r3 rI3).r3 rI4)
 let X':=fun i₀:I=>oI1 (rI2 (rI3 (rI4 i₀)))
 have hX':Plot X':=(((hI1.r3 rI2).r3 rI3).r3 rI4)
 let S:=fun i₀:I=>oI2 (rI3 (rI4 i₀))
 have hS:Plot S:=((hI2.r3 rI3).r3 rI4)
 let i:=fun i₀:I=>oI3 (rI4 i₀)
 have hi:Plot i:=(hI3.r3 rI4)
 exact ⟨hS,hi,hj⟩
set_option synthInstance.maxSize 2048 in
lemma legal_src:Legal (@src G _ H):=by
 refine legal_fun fun SI0 oI0 hI0=>?_
 refine plot_fun fun SI1 rI1 oI1 hI1=>?_
 refine plot_fun fun I rI2 P hP=>?_
 let X:=fun i₀:I=>oI0 (rI1 (rI2 i₀))
 have hX:Plot X:=((hI0.r3 rI1).r3 rI2)
 let X':=fun i₀:I=>oI1 (rI2 i₀)
 have hX':Plot X':=(hI1.r3 rI2)
 exact hP.1
set_option synthInstance.maxSize 2048 in
lemma legal_i:Legal (@i G _ H):=by
 refine legal_fun fun SI0 oI0 hI0=>?_
 refine plot_fun fun SI1 rI1 oI1 hI1=>?_
 refine plot_fun fun I rI2 P hP=>?_
 let X:=fun i₀:I=>oI0 (rI1 (rI2 i₀))
 have hX:Plot X:=((hI0.r3 rI1).r3 rI2)
 let X':=fun i₀:I=>oI1 (rI2 i₀)
 have hX':Plot X':=(hI1.r3 rI2)
 exact hP.2.1
set_option synthInstance.maxSize 2048 in
lemma legal_j:Legal (@j G _ H):=by
 refine legal_fun fun SI0 oI0 hI0=>?_
 refine plot_fun fun SI1 rI1 oI1 hI1=>?_
 refine plot_fun fun I rI2 P hP=>?_
 let X:=fun i₀:I=>oI0 (rI1 (rI2 i₀))
 have hX:Plot X:=((hI0.r3 rI1).r3 rI2)
 let X':=fun i₀:I=>oI1 (rI2 i₀)
 have hX':Plot X':=(hI1.r3 rI2)
 exact hP.2.2
variable (P:Portal X X')
abbrev lattice:=P.i.range
def cross (U:X.Sub):=U ⊓ P.lattice
def send (U:X.Sub):=P.j.image (P.i.preimage U)
set_option synthInstance.maxSize 2048 in
lemma legal_lattice:Legal (@lattice G _ H):=by
 refine legal_fun fun _ _ x=>plot_fun fun _ r _ y=>plot_fun fun _ s _ p=>?_
 have a:=(x.r3 r).r3 s
 have b:=y.r3 s
 exact ((Hom.legal_range.map (((legal_src.map a).app b).app p)).app a).app
   (((legal_i.map a).app b).app p)
set_option synthInstance.maxSize 2048 in
lemma legal_cross:Legal (@cross G _ H):=by
 refine legal_fun fun _ _ x=>plot_fun fun _ r _ y=>plot_fun fun _ s _ p=>
   plot_fun fun _ t _ u=>?_
 have a:=((x.r3 r).r3 s).r3 t
 have b:=(y.r3 s).r3 t
 have c:=p.r3 t
 exact ((Sub.legal_inf.map a).app u).app (((legal_lattice.map a).app b).app c)
set_option synthInstance.maxSize 2048 in
lemma legal_send:Legal (@send G _ H):=by
 refine legal_fun fun _ _ x=>plot_fun fun _ r _ y=>plot_fun fun _ s _ p=>
   plot_fun fun _ t _ u=>?_
 have a:=((x.r3 r).r3 s).r3 t
 have b:=(y.r3 s).r3 t
 have c:=p.r3 t
 have o:=((legal_src.map a).app b).app c
 have m:=(((Hom.legal_preimage.map o).app a).app (((legal_i.map a).app b).app c)).app u
 exact (((Hom.legal_image.map o).app b).app (((legal_j.map a).app b).app c)).app m
def Sees (x:X.El s) (x':X'.El s):=∃ z,P.i z=x∧P.j z=x'
lemma mem_send {U:X.Sub} {x':X'.El s}:
   (P.send U).contains x'↔∃ x,(U).contains x∧P.Sees x x':=by
 simp [send,Sees,Hom.mem_image]
lemma mem_lattice {x:X.El s}:
   (P.lattice).contains x↔∃ x',P.Sees x x':=by
 simp [lattice,Sees,Hom.mem_range]
lemma send_mono:Monotone P.send:=by
 intro U V h
 exact P.j.image_mono (P.i.preimage_mono h)
lemma send_cross (U:X.Sub):P.send (P.cross U)=P.send U:=by
 unfold send
 congr 1
 apply Sub.ext
 intro x
 simp [cross,lattice]
lemma send_top (h:P.j.Surjective):P.send ⊤=⊤:=by
 simp [send,h.range]
lemma zero:P.Sees (0:X.El s) 0:=⟨0,by simp⟩
def Maps (Q:Portal Y Y') (f:HX.Hom X Y) (f':HX.Hom X' Y'):=
 ∀ ⦃x:X.El ⊤⦄ ⦃x':X'.El ⊤⦄,P.Sees x x'→Q.Sees (f x) (f' x')
lemma maps_id:P.Maps P (Hom.id _) (Hom.id _):=by simp [Maps]
lemma maps_zero (Q:Portal Y Y'):P.Maps Q 0 0:=by simp [Maps,Q.zero]
variable {P}
namespace Sees
variable {x y:X.El s} {x' y':X'.El s}
lemma lattice (h:P.Sees x x'):(P.lattice).contains x:=
 P.mem_lattice.mpr ⟨_,h⟩
lemma send (h:P.Sees x x') {U:X.Sub} (hx:(U).contains x):(P.send U).contains x':=
 P.mem_send.mpr ⟨_,hx,h⟩
lemma add (hx:P.Sees x x') (hy:P.Sees y y'):
   P.Sees (x+y) (x'+y'):=by
 obtain ⟨z,rfl,rfl⟩:=hx
 obtain ⟨w,rfl,rfl⟩:=hy
 exact ⟨z+w,by simp⟩
lemma neg (hx:P.Sees x x'):P.Sees (-x) (-x'):=by
 obtain ⟨z,rfl,rfl⟩:=hx
 exact ⟨-z,by simp⟩
lemma unique (hx:P.Sees x x') (hi:P.i.Injective) (hy:P.Sees x y'):x'=y':=by
 obtain ⟨z,rfl,rfl⟩:=hx
 obtain ⟨w,e,rfl⟩:=hy
 rw [hi e]
end Sees
namespace Maps
variable {Q:Portal Y Y'} {R:Portal Z Z'}
 {f:HX.Hom X Y} {f':HX.Hom X' Y'}
lemma add (hf:P.Maps Q f f') {g g'} (hg:P.Maps Q g g'):
   P.Maps Q (f+g) (f'+g'):=by
 intro x x' h
 simpa using (hf h).add (hg h)
lemma neg (hf:P.Maps Q f f'):P.Maps Q (-f) (-f'):=by
 intro x x' h
 simpa using (hf h).neg
lemma comp {g g'} (hg:Q.Maps R g g') (hf:P.Maps Q f f'):
   P.Maps R (g.comp f) (g'.comp f'):=by
 intro x x' h
 simpa using hg (hf h)
lemma image (hf:P.Maps Q f f') {U:X.Sub} {V:Y.Sub}
   (h:f.image U≤V):
   f'.image (P.send U)≤Q.send V:=by
 rw [Hom.image_le_iff]
 intro x' hx
 obtain ⟨x,hx,e⟩:=P.mem_send.mp hx
 exact (hf e).send (Hom.map_mem h hx)
lemma lattice (hf:P.Maps Q f f'):
   f.image P.lattice≤Q.lattice:=by
 rw [Hom.image_le_iff]
 intro x hx
 obtain ⟨x',e⟩:=P.mem_lattice.mp hx
 exact (hf e).lattice
lemma send_image (hf:P.Maps Q f f') (hi:Q.i.Injective)
   (U:X.Sub) (hu:U≤P.lattice):
   Q.send (f.image U)=f'.image (P.send U):=by
 apply le_antisymm _ (hf.image le_rfl)
 rw [Sub.le_iff]
 intro y' hy'
 obtain ⟨y,hy,e⟩:=Q.mem_send.mp hy'
 obtain ⟨x,hx,rfl⟩:=Hom.mem_image.mp hy
 obtain ⟨x',e'⟩:=P.mem_lattice.mp (hu hx)
 exact Hom.mem_image.mpr ⟨x',e'.send hx,(hf e').unique hi e⟩
end Maps
variable (P)
lemma leak_send (U V:X.Sub):(P.send U).leak (P.send V)≤U.leak V:=
 (P.j.leak_image_le ..).trans (P.i.leak_preimage_le ..)
lemma send_sup (U V:X.Sub) (hu:U≤P.lattice):
   P.send (U ⊔ V)=P.send U ⊔ P.send V:=by
 refine le_antisymm ?_ (sup_le (P.send_mono le_sup_left) (P.send_mono le_sup_right))
 intro s x' hx'
 obtain ⟨x,hx,e⟩:=P.mem_send.mp hx'
 obtain ⟨u,hu',v,hv,rfl⟩:=Sub.mem_sup.mp hx
 obtain ⟨u',e'⟩:=P.mem_lattice.mp (hu hu')
 have k:=e'.neg.add e
 rw [neg_add_cancel_left] at k
 exact Sub.mem_sup.mpr ⟨_,e'.send hu',_,k.send hv,by simp⟩
lemma image_preimage (U:X.Sub):
   P.i.image (P.i.preimage U)=P.cross U:=by
 rw [P.i.image_preimage,inf_comm];rfl
lemma dim_send (hi:P.i.Injective) (U:X.Sub):
   (P.send U).dim=(P.cross U).leak (P.i.image P.j.ker):=by
 rw [send,← Sub.leak_bot,P.j.leak_image,
   ← P.image_preimage,P.i.leak_image,hi.preimage_image];rfl
lemma leak_send_eq (U V:X.Sub) (hv:P.i.image P.j.ker≤V):
   (P.send U).leak (P.send V)=(P.cross U).leak V:=by
 rw [send,send,P.j.leak_image,P.j.preimage_image,
   ← P.image_preimage,P.i.leak_image]
 rw [sup_eq_right.mpr (Hom.image_le.mp hv)]
variable {P} {Q:Portal Y Y'} {f:HX.Hom X Y} {f':HX.Hom X' Y'}
lemma Maps.pass (hf:P.Maps Q f f') (hi:Q.i.Injective)
   (U:X.Sub) (V:Y.Sub):
   Q.send (f.pass (P.cross U) (Q.cross V))=f'.pass (P.send U) (Q.send V):=by
 unfold Hom.pass
 rw [Q.send_sup _ _ ((f.image_mono (show P.cross U≤P.lattice from inf_le_right)).trans hf.lattice),
   hf.send_image hi (P.cross U) inf_le_right,send_cross,send_cross]
lemma Maps.cross_stop (hf:P.Maps Q f f')
   (U:X.Sub) (V:Y.Sub):
   P.cross (f.stop U V)=f.stop (P.cross U) (Q.cross V):=by
 apply Sub.ext
 intro x
 simp [cross]
 exact ⟨fun ⟨⟨hx,hv⟩,hp⟩=>⟨⟨hx,hp⟩,hv,Hom.map_mem hf.lattice hp⟩,
   fun ⟨⟨hx,hp⟩,hv,_⟩=>⟨⟨hx,hv⟩,hp⟩⟩
lemma Maps.grade (hf:P.Maps Q f f') (hi:Q.i.Injective)
   (U K:X.Sub) (V Z:Y.Sub) (hz:f.pass U V≤Z):
   (P.cross U).dim + (Q.cross V).dim +
     (Q.send Z).leak (f'.pass (P.send U) (Q.send V))≤
   (P.cross K).dim + (Q.cross Z).dim + (f.stop U V).leak K:=by
 have hpass:f.pass (P.cross U) (Q.cross V)≤Q.cross Z:=by
   refine le_inf ((f.pass_mono inf_le_left inf_le_left).trans hz) ?_
   exact sup_le ((f.image_mono inf_le_right).trans hf.lattice) inf_le_right
 have hp:=Q.leak_send (Q.cross Z) (f.pass (P.cross U) (Q.cross V))
 rw [Q.send_cross,hf.pass hi] at hp
 have e:(Q.cross Z).leak (f.pass (P.cross U) (Q.cross V)) =
     (Q.cross Z).dim - (f.pass (P.cross U) (Q.cross V)).dim:=by
   rw [Sub.leak,inf_of_le_right hpass]
 have hst:(P.cross (f.stop U V)).leak (P.cross K)≤(f.stop U V).leak K:=by
   simpa [cross] using (f.stop U V).leak_inf_le P.lattice K P.lattice
 rw [hf.cross_stop] at hst
 linarith only [hp,e,hst,(f.stop (P.cross U) (Q.cross V)).dim_le_add_leak (P.cross K),
   f.dim_stop_pass (P.cross U) (Q.cross V)]
end Portal
end Square
end
end
-- Unit OAI.NumberTheory.RankCircuits.Square.Modify.Valid
section
noncomputable section
namespace Square
open NSA Growth HX HX.Obj
namespace Portal
variable {G:Scale} {κH:HX.Sig G} {H:HX G κH} {X Y Z X' Y' Z':H.Obj}
 {s:Obs G}
variable [H.Rolls] {B:G.R}
set_option synthInstance.maxSize 2048 in
structure Valid (P:Portal X X') (B:G.R):Prop where
 injective:P.i.Injective
 suffix_le:X.rollIm B≤P.lattice
 surjective:P.j.Surjective
 ker:P.j.ker=P.src.rollIm B
namespace Valid
variable {P:Portal X X'} (h:P.Valid B)
include h
lemma image_ker:P.i.image P.j.ker=P.lattice.roll B:=by
 rw [h.ker,Hom.image_rollIm]
lemma dim_roll_send (U:X.Sub) (t:G.R):
   ((P.send U).roll t).dim=((P.cross U).roll t).leak (P.lattice.roll B):=by
 rw [send,← Hom.image_roll,← Sub.leak_bot,Hom.leak_image,
   ← P.image_preimage,← Hom.image_roll,← h.image_ker,Hom.leak_image,
   h.injective.preimage_image]
 rfl
variable {U:X.Sub} {t m n:G.R}
lemma ker_le (x:X.Free (2 * B) n) (ht:t≤B):
   X.rollKer t≤P.lattice:=by
 rw [x.ker]
 exact (X.rollIm_anti (by linarith only [ht]:B≤2*B - t)).trans h.suffix_le
variable (x:X.Free (2 * B) n) (u:U.Free (2 * B) m)
include x u
lemma roll_cross (ht:t≤B):
   (P.cross U).roll t=U ⊓ P.lattice.roll t:=by
 have e:=U.roll_inf_back (P.lattice.roll t) t
 rw [P.lattice.back_roll,sup_eq_right.mpr (h.ker_le x ht),
   ← u.inf_rollIm x,inf_assoc,inf_of_le_right (P.lattice.roll_le_rollIm t)] at e
 exact e
lemma dim_roll_cross (ht:t≤B):
   ((P.cross U).roll t).dim=(P.cross U).dim - max t 0 * m:=by
 rw [Sub.dim_roll,cross,inf_assoc,inf_of_le_right (h.ker_le x ht),
   ← Sub.depth_ker,u.depth]
 rw [min_eq_left (max_le (by linarith only [ht,x.nonneg]) x.nonneg)]
lemma free_send:(P.send U).Free B m:=by
 have nB:0≤B:=by linarith only [x.nonneg]
 refine ⟨nB,fun t=>?_⟩
 rw [h.dim_roll_send,Sub.leak]
 rcases le_total t B with ht|ht
 · have e:(P.cross U).roll t ⊓ P.lattice.roll B=(P.cross U).roll B:=by
     rw [h.roll_cross x u ht,h.roll_cross x u le_rfl,
       inf_assoc,inf_of_le_right (P.lattice.roll_anti ht)]
   rw [e,h.dim_roll_cross x u ht,h.dim_roll_cross x u le_rfl]
   rw [max_eq_left nB,max_eq_left (sub_nonneg.mpr (max_le ht nB))]
   ring
 · rw [inf_of_le_left
     ((Sub.roll_mono t (show P.cross U≤P.lattice from inf_le_right)).trans
       (P.lattice.roll_anti ht))]
   rw [sub_self,max_eq_right (sub_nonpos.mpr (ht.trans (le_max_left ..))),zero_mul]
end Valid
lemma Maps.leak_range {P:Portal X X'} {Q:Portal X Y'} {g}
   (hg:Q.Maps P (Hom.id X) g)
   (hp:P.Valid B) (hq:Q.Valid B)
   (U:X.Sub):
   (P.send U).leak g.range=(P.cross U).dim - (Q.cross U).dim:=by
 have ident (V:X.Sub):(Hom.id X).image V=V:=by apply Sub.ext;intro x;simp [Hom.mem_image]
 have hqp:Q.lattice≤P.lattice:=by
   simpa [ident] using hg.lattice
 have er:g.range=P.send Q.lattice:=by
   have e:=hg.send_image hp.injective (Q.cross ⊤) inf_le_right
   rw [Q.send_cross,Q.send_top hq.surjective] at e
   simpa [cross,ident] using e.symm
 have hker:P.i.image P.j.ker≤Q.lattice:=by
   rw [hp.image_ker]
   exact (P.lattice.roll_le_rollIm B).trans hq.suffix_le
 rw [er,P.leak_send_eq U _ hker,Sub.leak,cross,inf_assoc,
   inf_of_le_right hqp]
 rfl
end Portal
end Square
end
end
-- Unit OAI.NumberTheory.RankCircuits.Square.WC.Base
section
noncomputable section
namespace Square
open NSA Growth HX
variable {G:Scale}
set_option synthInstance.maxSize 2048 in
structure Curve {κC:HX.Sig G} (C:HX G κC) {κH:HX.Sig G} (H:HX G κH) (t:Roof G) where
 Bundle:C.Obj→(HPrime→H.Obj)→Type 1
 space:Space.{2}
 [law:∀ X X',Law (Bundle X X') space]
 mark' {X X'}:Bundle X X'→X.Sub→G.R
 red' {X X'}:Bundle X X'→(p:HPrime)→X.Sub→(X' p).Sub
 prod' {X Y X' Y'}:Bundle X X'→Bundle Y Y'→
   Bundle (HX.Obj.prod X Y) (fun p=>HX.Obj.prod (X' p) (Y' p))
 Arrow' {X Y X' Y'}:Bundle X X'→Bundle Y Y'→
   (HX.Hom X Y)→(∀ p,HX.Hom (X' p) (Y' p))→Prop
 [allLegal:∀ X X',AllLegal (Bundle X X')]
 legal_hot' {X X'}:Bundle X X'→Legal X'
 legal_mark':Legal @mark'
 legal_red':Legal @red'
 legal_prod':Legal @prod'
 fertile:C.Wealth
 warm:H.Wealth
 reward_mark' {I:NSA.Obj.{3}} {X:I→C.Obj} {X':I→HPrime→H.Obj}
     {a:∀ i,Bundle (X i) (X' i)} {U:∀ i,(X i).Sub}:
   Petit X→Petit X'→Petit a→Richly U→
   Reward (fun i=>mark' (a i) (U i))
 rich_red' {I:NSA.Obj.{3}} {X:I→C.Obj} {X':I→HPrime→H.Obj}
     {a:∀ i,Bundle (X i) (X' i)} {p:I→HPrime} {U:∀ i,(X i).Sub}:
   Petit X→Petit X'→Petit a→Petit p→Richly U→
   Richly (fun i=>red' (a i) (p i) (U i))
set_option synthInstance.maxSize 2048 in
instance {G:Scale} {κC:HX.Sig G} {C:HX G κC} {κH:HX.Sig G} {H:HX G κH} {t:Roof G} (W:Curve C H t) (X:C.Obj) (Y:HPrime→H.Obj):Law (W.Bundle X Y) W.space:=W.law X Y
set_option synthInstance.maxSize 2048 in
instance {G:Scale} {κC:HX.Sig G} {C:HX G κC} {κH:HX.Sig G} {H:HX G κH} {t:Roof G} (W:Curve C H t) (X:C.Obj) (Y:HPrime→H.Obj):AllLegal (W.Bundle X Y):=W.allLegal X Y
variable {κC:HX.Sig G} {C:HX G κC} {κH:HX.Sig G} {H:HX G κH} {t:Roof G}
section
variable {W:Curve C H t}
 {X Y Z:C.Obj} {X' Y' Z':HPrime→H.Obj}
namespace Curve.Bundle
def mark (a:W.Bundle X X'):X.Sub→G.R:=W.mark' a
def red (a:W.Bundle X X'):(p:HPrime)→X.Sub→(X' p).Sub:=W.red' a
def prod (a:W.Bundle X X') (b:W.Bundle Y Y'):
   W.Bundle (HX.Obj.prod X Y) (fun p=>HX.Obj.prod (X' p) (Y' p)):=W.prod' a b
def Arrow (a:W.Bundle X X') (b:W.Bundle Y Y'):
   (HX.Hom X Y)→(∀ p,HX.Hom (X' p) (Y' p))→Prop:=W.Arrow' a b
set_option synthInstance.maxSize 2048 in
lemma legal_hot (a:W.Bundle X X'):Legal X':=W.legal_hot' a
set_option synthInstance.maxSize 2048 in
lemma legal_mark:Legal (@mark G _ C _ H t W):=W.legal_mark'
set_option synthInstance.maxSize 2048 in
lemma legal_red:Legal (@red G _ C _ H t W):=W.legal_red'
set_option synthInstance.maxSize 2048 in
lemma legal_prod:Legal (@prod G _ C _ H t W):=W.legal_prod'
variable {I:NSA.Obj.{3}} {A:I→C.Obj} {B:I→HPrime→H.Obj}
 {a:∀ i,W.Bundle (A i) (B i)} {U:∀ i,(A i).Sub}
lemma reward_mark:Petit A→Petit B→Petit a→Richly U→
   Reward (fun i=>(a i).mark (U i)):=
 W.reward_mark'
lemma rich_red {p:I→HPrime}:
   Petit A→Petit B→Petit a→Petit p→Richly U→
   Richly (fun i=>(a i).red (p i) (U i)):=
 W.rich_red'
end Curve.Bundle
end
namespace Curve
set_option synthInstance.maxSize 2048 in
class Sound (W:Curve C H t):Prop where
 mod_dim {X X'} (a:W.Bundle X X'):t.r.Mod X.dim
 mark_bot {X X'} (a:W.Bundle X X'):a.mark ⊥=0
 mark_top {X X'} (a:W.Bundle X X'):t.r.Mod (a.mark ⊤)
 mark_upper {X X'} (a:W.Bundle X X') (U:X.Sub):
   t.r.Mod (max (a.mark U) 0)
 red_top {X X'} (a:W.Bundle X X') {p}:p ∈ t.primes→a.red p ⊤=⊤
 dim_red {X X'} (a:W.Bundle X X') {p}:p ∈ t.primes→∀ U,
   (a.red p U).dim=G.res t.bar * U.dim
 red_mono {X X'} (a:W.Bundle X X') {p}:p ∈ t.primes→Monotone (a.red p)
 arrow_zero {X Y X' Y'} (a:W.Bundle X X') (b:W.Bundle Y Y'):
   a.Arrow b 0 (fun _=>0)
 arrow_add {X Y X' Y'} {a:W.Bundle X X'} {b:W.Bundle Y Y'} {f g f' g'}:
   a.Arrow b f f'→a.Arrow b g g'→a.Arrow b (f+g) (fun p=>f' p + g' p)
 arrow_neg {X Y X' Y'} {a:W.Bundle X X'} {b:W.Bundle Y Y'} {f f'}:
   a.Arrow b f f'→a.Arrow b (-f) (fun p=>-(f' p))
 arrow_id {X X'} (a:W.Bundle X X'):
   a.Arrow a (Hom.id _) (fun _=>Hom.id _)
 arrow_comp {X Y Z X' Y' Z'} {a:W.Bundle X X'} {b:W.Bundle Y Y'}
     {c:W.Bundle Z Z'} {f g f' g'}:
   b.Arrow c g g'→a.Arrow b f f'→
   a.Arrow c (g.comp f) (fun p=>(g' p).comp (f' p))
 arrow_inl {X Y X' Y'} (a:W.Bundle X X') (b:W.Bundle Y Y'):
   a.Arrow (Curve.Bundle.prod a b) (Hom.inl X Y) (fun _=>Hom.inl _ _)
 arrow_inr {X Y X' Y'} (a:W.Bundle X X') (b:W.Bundle Y Y'):
   b.Arrow (Curve.Bundle.prod a b) (Hom.inr X Y) (fun _=>Hom.inr _ _)
 arrow_fst {X Y X' Y'} (a:W.Bundle X X') (b:W.Bundle Y Y'):
   (Curve.Bundle.prod a b).Arrow a (Hom.fst X Y) (fun _=>Hom.fst _ _)
 arrow_snd {X Y X' Y'} (a:W.Bundle X X') (b:W.Bundle Y Y'):
   (Curve.Bundle.prod a b).Arrow b (Hom.snd X Y) (fun _=>Hom.snd _ _)
 arrow_red {X Y X' Y'} {a:W.Bundle X X'} {b:W.Bundle Y Y'} {f f'}:
   a.Arrow b f f'→∀ {p},p ∈ t.primes→∀ U,
   (f' p).image (a.red p U)≤b.red p (f.image U)
namespace Bundle
export Sound (mod_dim mark_bot mark_top mark_upper red_top dim_red red_mono
 arrow_zero arrow_id arrow_inl arrow_inr arrow_fst arrow_snd)
namespace Arrow
alias add:=Sound.arrow_add
alias neg:=Sound.arrow_neg
alias comp:=Sound.arrow_comp
alias red:=Sound.arrow_red
end Arrow
@[simp] alias mark_bot_simp:=Sound.mark_bot
end Bundle
end Curve
end Square
end
end
-- Unit OAI.NumberTheory.RankCircuits.Square.WC.Red
section
noncomputable section
namespace Square
open NSA Growth HX HX.Obj
variable {G g h:Scale} {x y:G.R}
private lemma mod_le30 (p:0≤x) (b:x≤y) (m:g.Mod y):g.Mod x:=by
 apply Grow.trans _ m
 apply Grow.of_abs_le
 rw [abs_of_nonneg (Scale.R.val_le.mpr p)]
 exact (Scale.R.val_le.mpr b).trans (le_abs_self _)
private lemma mod_between30 (p:x≤y) (u:g.Mod x) (v:g.Mod (max y.val 0)):g.Mod y:=by
 rcases le_total 0 y with l|l
 · rw [max_eq_left (show (0:Hy ℝ)≤y.val from l)] at v
   exact v
 · have e:g.Mod (-y).val:=mod_le30 (neg_nonneg.mpr l) (neg_le_neg p) u.neg
   simpa only [neg_neg] using (show g.Mod (- -y).val from e.neg)
private lemma mod_res30 {a:Hy ℝ} (m:g.Mod a) (u:g≤G):g.Mod (G.res a):=by
 have p:G.Tiny (a-(G.res a).val):=Scale.res_approx (m.mono u)
 simpa only [sub_sub_cancel] using m.sub (p.mono u).mod
private lemma nn_res30 (G:Scale) {a:Hy ℝ} (e:0≤a):0≤G.res a:=by
 by_cases m:G.Mod a
 · rw [← G.res_zero,Scale.res_le_iff G.mod_zero m]
   exact AlmostLE.of_le e
 · rw [Scale.res_of_not_mod m]
private lemma mod_rate30 {x y k:G.R} (p:0≤k) (b:k≤G.res h.v)
   (m:g.Mod y) (t:|x|≤k*y) (d:g≤h) (u:h≤G):h.Mod x:=by
 have a:=mod_le30 p b (mod_res30 (Scale.le_def.mp (le_refl h)) u)
 apply Grow.trans _ (a.mul (m.mono d))
 exact Grow.of_abs_le ((Scale.R.val_le.mpr t).trans (le_abs_self _))
private lemma ae_sub30 {a b:G.R} (r:AlmostEq h.v a.val b.val):
   AlmostEq h.v (b-a).val (0:G.R).val:=by
 simpa only [AlmostEq,Scale.R.val_sub,Scale.R.val_zero,sub_zero] using r.symm
private lemma al_after30 {a b c:G.R} (p:AlmostLE h.v a.val (b+c).val)
   (q:AlmostEq h.v b.val (0:G.R).val):AlmostLE h.v a.val c.val:=by
 have u:=q.le.add (AlmostLE.refl (g:=h.v) c.val)
 rw [Scale.R.val_zero,zero_add] at u
 exact p.trans u
private lemma al_before30 {a b c:G.R} (p:AlmostLE h.v a.val (b+c).val)
   (q:AlmostEq h.v c.val (0:G.R).val):AlmostLE h.v a.val b.val:=by
 have u:=(AlmostLE.refl (g:=h.v) b.val).add q.le
 rw [Scale.R.val_zero,add_zero] at u
 exact p.trans u
private lemma ae_weak30 {a b:G.R} (e:g≤h) (p:AlmostEq h.v a.val b.val):
   AlmostEq g.v a.val b.val:=Scale.Tiny.mono p e
namespace Curve.Bundle
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {κH:HX.Sig G} {H:HX G κH} {t:Roof G} {W:Curve C H t}
 {X Y Z R:C.Obj} {X' Y' Z' R':HPrime→H.Obj} {p:HPrime}
 {a:W.Bundle X X'} {b:W.Bundle Y Y'} {c:W.Bundle Z Z'} {d:W.Bundle R R'}
variable [W.Sound]
lemma mod_sub_dim (a:W.Bundle X X') (U:X.Sub):t.r.Mod U.dim:=by
 exact mod_le30 U.dim_nonneg U.dim_le a.mod_dim
lemma dim_hot (a:W.Bundle X X') (hp:p ∈ t.primes):
   (X' p).dim=G.res t.bar * X.dim:=by
 simpa [a.red_top hp] using a.dim_red hp ⊤
lemma red_bot (a:W.Bundle X X') (hp:p ∈ t.primes):a.red p ⊥=⊥:=
 Sub.dim_eq_zero.mp (by simp [a.dim_red hp])
lemma mod_dim_hot (a:W.Bundle X X') (hp:p ∈ t.primes):
   t.r.Mod (X' p).dim:=by
 rw [a.dim_hot hp]
 exact (mod_res30 t.bar_bounds.2 (t.gaps.2.1.le.trans t.gaps.2.2.le)).mul a.mod_dim
lemma red_leak (a:W.Bundle X X') (hp:p ∈ t.primes) (U V:X.Sub):
   (a.red p U).leak (a.red p V)≤G.res t.bar * U.leak V:=by
 have h:=Sub.dim_mono (le_inf (a.red_mono hp (inf_le_left (a:=U) (b:=V)))
   (a.red_mono hp inf_le_right))
 rw [a.dim_red hp] at h
 rw [Sub.leak,Sub.leak,a.dim_red hp]
 linarith only [h]
namespace Arrow
omit [W.Sound] in
lemma congr {f g f' g'} (hf:a.Arrow b f f')
   (h:f=g) (h':∀ p,f' p=g' p):a.Arrow b g g':=by
 rwa [← h,← funext h']
lemma sub {f g f' g'} (hf:a.Arrow b f f') (hg:a.Arrow b g g'):
   a.Arrow b (f-g) (fun p=>f' p - g' p):=by
 simpa only [sub_eq_add_neg] using hf.add hg.neg
lemma pair {f g f' g'} (hf:a.Arrow b f f') (hg:a.Arrow c g g'):
   a.Arrow (Curve.Bundle.prod b c) (f.pair g) (fun p=>(f' p).pair (g' p)):=by
 refine (((b.arrow_inl c).comp hf).add ((b.arrow_inr c).comp hg)).congr ?_ ?_
 · apply Hom.ext;intro x;simp [El.ext_iff]
 · intro;apply Hom.ext;intro x;simp [El.ext_iff]
lemma prod {f g f' g'} (hf:a.Arrow b f f') (hg:c.Arrow d g g'):
   (Curve.Bundle.prod a c).Arrow (Curve.Bundle.prod b d) (f.prod g) (fun p=>(f' p).prod (g' p)):=
 (hf.comp (arrow_fst a c)).pair (hg.comp (arrow_snd a c))
lemma copair {f g f' g'} (hf:a.Arrow c f f') (hg:b.Arrow c g g'):
   (Curve.Bundle.prod a b).Arrow c (f.copair g) (fun p=>(f' p).copair (g' p)):=
 (hf.comp (arrow_fst a b)).add (hg.comp (arrow_snd a b))
lemma red_maps {f f'} (hf:a.Arrow b f f') (hp:p ∈ t.primes)
   {U:X.Sub} {V:Y.Sub} (h:f.image U≤V):
   (f' p).image (a.red p U)≤b.red p V:=
 (hf.red hp U).trans (b.red_mono hp h)
end Arrow
variable (a b)
lemma arrow_swap:
   (Curve.Bundle.prod a b).Arrow (Curve.Bundle.prod b a) (Hom.swap X Y) (fun _=>Hom.swap _ _):=
 (a.arrow_snd b).pair (a.arrow_fst b)
lemma arrow_plus:
   (Curve.Bundle.prod a a).Arrow a (Hom.plus X) (fun _=>Hom.plus _):=
 ((a.arrow_fst a).add (a.arrow_snd a)).congr (by apply Hom.ext;intro x;simp) (by intro;apply Hom.ext;intro x;simp)
lemma red_prod (hp:p ∈ t.primes) (U:X.Sub) (V:Y.Sub):
   (Curve.Bundle.prod a b).red p (U.prod V)=(a.red p U).prod (b.red p V):=by
 apply Sub.eq_of_le_of_dim_ge
 · intro s x hx
   have h₁:(Hom.fst ..).image (U.prod V)≤U:=by
     simp [Hom.image_le_iff];exact fun _ h _=>h
   have h₂:(Hom.snd ..).image (U.prod V)≤V:=by simp [Hom.image_le_iff]
   simpa using And.intro
     (Hom.map_mem ((a.arrow_fst b).red_maps hp h₁) hx)
     (Hom.map_mem ((a.arrow_snd b).red_maps hp h₂) hx)
 · simp [dim_red _ hp,Sub.dim_prod,mul_add]
end Curve.Bundle
end Square
end
end
-- Unit OAI.NumberTheory.RankCircuits.Square.WC.Clip
section
noncomputable section
namespace Square
open NSA Growth HX HX.Obj
open scoped HX.Sizes
namespace Roof
variable {G:Scale}
set_option synthInstance.maxSize 2048 in
structure Speed (t:Roof G) where
 rate:G.R
 nonneg:0≤rate
 le:rate≤G.res t.h.v
def fast (t:Roof G):t.Speed:=⟨G.res t.h.v,nn_res30 G (zero_lt_two.trans_le t.h.two_le).le,le_rfl⟩
variable {t:Roof G}
@[simp] theorem rate_fast:t.fast.rate=G.res t.h.v:=rfl
namespace Speed
set_option synthInstance.maxSize 2048 in
instance:Law t.Speed (Space.witness (internalSpace Dyn.{0})):=Law.pull rate
set_option synthInstance.maxSize 2048 in
instance:AllLegal t.Speed:=⟨fun k=>legal_all k.rate⟩
set_option synthInstance.maxSize 2048 in
lemma legal_rate:Legal (@rate G t):=legal_fun (fun _ _ h=>h)
set_option synthInstance.maxSize 2048 in
lemma legal_mk:Legal (@mk G t):=by
 refine legal_fun fun SI0 oI0 hI0=>?_
 refine plot_fun fun SI1 rI1 oI1 hI1=>?_
 refine plot_fun fun I rI2 b hb=>?_
 exact (hI0.r3 rI1).r3 rI2
end Speed
end Roof
namespace Curve.Bundle
section
variable {G:Scale} {k:HX.Sig G} {H:HX G k}
private lemma prodObj30 {I:NSA.Obj.{0}} {A B:I→H.Obj} (a:Legal A) (b:Legal B):
   Legal (fun i=>HX.Obj.prod (A i) (B i)):=
 legal_fun fun _ _ u=>(Obj.legal_prod.map (a.map u)).app (b.map u)
private lemma prodHom30 {I:NSA.Obj.{0}} {A B C D:I→H.Obj} {f:∀ i,HX.Hom (A i) (B i)}
   {g:∀ i,HX.Hom (C i) (D i)} (a:Legal A) (b:Legal B) (c:Legal C) (d:Legal D)
   (p:Legal f) (q:Legal g):Legal (fun i=>(f i).prod (g i)):=
 legal_fun fun _ _ u=>(((((Hom.legal_prod.map (a.map u)).app (b.map u)).app
   (c.map u)).app (d.map u)).app (p.map u)).app (q.map u)
private lemma sumPlot30 {I:Probe} {s:HFinset hPrimes} [G.Light s]
   {f:I→HPrime→G.R} (l:Plot f):Plot (fun i=>Scale.sumOn s (f i)):=
 (((Scale.legal_sumOn.map (legal_all hPrimes).plot).app (legal_all s).plot).app (plot_proof _)).app l
private lemma prodPlot30 {I:Probe} {A B:I→HPrime→H.Obj} (a:Plot A) (b:Plot B):
   Plot (fun i p=>HX.Obj.prod (A i p) (B i p)):=
 plot_fun fun _ r _ c=>(Obj.legal_prod.map ((a.r3 r).app c)).app ((b.r3 r).app c)
end
section
variable {g h:Scale} {a b c d e f u v w:Hy ℝ}
private lemma shift30 (k:AlmostLE g.v a b) (s:c-d≤a-b):AlmostLE g.v c d:=by
 apply Grow.trans_much _ k
 apply Grow.of_abs_le
 rw [abs_of_nonneg (le_max_right _ _),abs_of_nonneg (le_max_right _ _)]
 exact max_le_max s le_rfl
private lemma shiftEq30 (k:AlmostEq g.v a b) (s:c-d=a-b):AlmostEq g.v c d:=by
 unfold AlmostEq
 rw [s]
 exact k
private lemma bounds30 (k:AlmostLE h.v a b) (l:g≤h):AlmostLE g.v a b:=
 Scale.Tiny.mono k l
private lemma squeeze30 (k:AlmostLE g.v a b) (l:AlmostLE g.v b c)
   (ha:g.Mod a) (hc:g.Mod c):g.Mod b:=by
 have r:=ha.sub (Scale.Tiny.mod k)
 have s:=hc.add (Scale.Tiny.mod l)
 apply (Grow.of_abs_le _).trans (r.abs.add s.abs)
 rw [abs_of_nonneg (add_nonneg (abs_nonneg (a-max (a-b) 0)) (abs_nonneg (c+max (b-c) 0)))]
 apply abs_le.mpr
 have u:=le_abs_self (c + max (b-c) 0)
 have v:=neg_le_abs (a - max (a-b) 0)
 constructor <;> linarith [le_max_left (a-b) 0,le_max_left (b-c) 0,
   abs_nonneg (a-max (a-b) 0),abs_nonneg (c+max (b-c) 0)]
private lemma splice30 (x:AlmostLE g.v (a-u) c)
   (y:AlmostLE g.v (c+b) (d+e)) (z:AlmostLE g.v d f):
   AlmostLE g.v (a+b) (f+e+u):=by
 apply shift30 ((x.add y).add z)
 exact le_of_eq (by ring)
private lemma spliceFee30 (x:AlmostLE g.v (a-u) c)
   (y:AlmostLE g.v (c+b+w) (d+e)) (z:AlmostLE g.v d f):
   AlmostLE g.v (a+b+w) (f+e+u):=by
 apply shift30 ((x.add y).add z)
 exact le_of_eq (by ring)
private lemma fuse30 (x:AlmostLE g.v a (0+b+c)) (y:AlmostEq g.v c (d+e)) (z:AlmostEq g.v d 0):
   AlmostLE g.v (u-b) (u-a+e):=by
 apply shift30 ((x.add y.le).add z.le)
 exact le_of_eq (by ring)
private lemma zeroMod30 (h0:AlmostEq g.v a 0) (s:g≤h):h.Mod a:=by
 rw [AlmostEq,sub_zero] at h0
 exact (Scale.Tiny.mod h0).mono s
private lemma downEq30 (k:AlmostEq h.v a b) (l:g≤h):AlmostEq g.v a b:=
 Scale.Tiny.mono k l
private lemma upMod30 (x:AlmostLE g.v a b) (n:0≤a) (m:g.Mod b):g.Mod a:=
 squeeze30 (.of_le n) x g.mod_zero m
private lemma inv30 (x:AlmostEq g.v (a-b) (c-d)):AlmostEq g.v c (a+d-b):=by
 apply shiftEq30 x.symm
 ring
private lemma combine30 (x:AlmostEq g.v a (b+c)) (y:AlmostEq g.v d (e+f)):
   AlmostEq g.v (a-d) (b-e+(c-f)):=by
 rw [show b-e+(c-f)=b+c-(e+f) by ring]
 exact x.sub y
end
section
variable {s r h G:Scale} {x y a b c d f u v w p q:Hy ℝ}
private lemma degreeMod30 (m:r≤h) (t:r.Mod p) (j:r.Mod a) (k:r.Mod b)
   (low:AlmostLE h.v (a+y) (x+b+p)) (hi:AlmostLE h.v (x+0) (0+y+p)):
   r.Mod x↔r.Mod y:=by
 have l:=bounds30 low m
 have u:=bounds30 hi m
 constructor
 · intro e
   exact squeeze30 (shift30 u (le_of_eq (by ring))) (shift30 l (le_of_eq (by ring)))
     (e.sub t) (((e.add k).add t).sub j)
 · intro e
   exact squeeze30 (shift30 l (le_of_eq (by ring))) (shift30 u (le_of_eq (by ring)))
     (((j.add e).sub k).sub t) (e.add t)
private lemma degree30 (m:s≤r) (hp:AlmostEq s.v p 0) (hv:AlmostEq s.v a (b-f))
   (l:AlmostLE r.v (a+y+c) (x+b+p)) (k:AlmostLE r.v (x+0+d) (0+y+p))
   (hc:f-u=c) (hd:u≤d):AlmostEq s.v x (y-u):=by
 apply AlmostLE.antisymm
 · apply shift30 ((bounds30 k m).add hp.le)
   linarith only [hd]
 · apply shift30 (((bounds30 l m).add hp.le).add hv.symm.le)
   linarith only [hc]
private lemma vol30 (m:s≤r) (hp:AlmostEq s.v p 0)
   (l:AlmostLE r.v (a+0+f) (0+b+p)) (u:AlmostLE s.v b (a+f)):
   AlmostEq s.v a (b-f):=by
 exact AlmostLE.antisymm (shift30 ((bounds30 l m).add hp.le) (le_of_eq (by ring)))
   (shift30 u (le_of_eq (by ring)))
private lemma rebate30 (k:r≤h) (m:r.Mod c) (n:r.Mod d) (u1:r.Tiny u) (u2:r.Tiny v)
   (l:AlmostLE h.v (x+y+b) w) (z:a-b≤c*(d*(u+v))):AlmostLE r.v (x+y+a) w:=by
 have j:r.Tiny (c*(d*(u+v))):=by
   rw [mul_comm c,mul_comm d]
   exact ((u1.add u2).mul_mod n).mul_mod m
 have j':AlmostEq r.v (c*(d*(u+v))) 0:=by rw [AlmostEq,sub_zero];exact j
 apply shift30 ((bounds30 l k).add j'.le)
 linarith only [z]
private lemma mark30 (m:r.Mod (max x 0)) (k:r.Mod y):r.Mod (max (x+y) 0):=by
 apply (Grow.of_abs_le _).trans (m.add k.abs)
 rw [abs_of_nonneg (le_max_right _ _)]
 apply le_trans _ (le_abs_self _)
 exact max_le (add_le_add (le_max_left _ _) (le_abs_self _))
   (add_nonneg (le_max_right _ _) (abs_nonneg _))
private lemma close30 (m:r < h) (k:h≤G) (p:0≤x)
   (u:r.Mod a) (v:r.Mod b) (j:r.Mod (max c 0))
   (e:a=c-(G.res h.v).val*x-b):r.Tiny x:=by
 have t:G.Mod h.v:=k
 have n:0≤G.res h.v:=by
   rw [← G.res_zero,Scale.res_le_iff G.mod_zero t]
   exact .of_le (zero_le_two.trans h.two_le)
 have z:r.Mod ((G.res h.v).val*x):=by
   refine (Grow.of_abs_le ?_).trans ((j.sub u).sub v)
   rw [abs_of_nonneg (mul_nonneg (Scale.R.val_le.mpr n) p)]
   exact le_trans (by linarith only [e,le_max_left c 0]) (le_abs_self _)
 intro l
 have b':=(Grow.mul (Grow.refl (G.res h.v).val) l).trans z
 rw [mul_one] at b'
 apply Scale.lt_def.mp m
 have o:=(show G.Tiny _ from Scale.res_approx t).mono (m.le.trans k)
 simpa only [Scale.Mod,sub_add_cancel] using o.mod.add (show r.Mod _ from b')
end
section
variable {G g:Scale} {a b c d e f x y r s m n:G.R}
private lemma gap30 (u:AlmostLE g.v (a+b+r).val (c+d).val)
   (l:AlmostLE g.v (e+0+s).val (0+f).val) (p:0≤r) (q:0≤s)
   (i:c-x≤m) (j:f-y≤n):
   AlmostLE g.v ((b-x-n)-(m-(e-y))).val (d-a).val:=by
 apply shift30 (u.add l)
 have h:((b-x-n)-(m-(e-y)))-(d-a)≤(a+b+r+(e+0+s))-(c+d+(0+f)):=by
   linarith only [p,q,i,j]
 simpa only [Scale.R.val_sub,Scale.R.val_add] using Scale.R.val_le.mpr h
end
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {κH:HX.Sig G} {H:HX G κH} {t:Roof G} {W:Curve C H t}
 {X Y Z R:C.Obj} {X' Y' Z' R':HPrime→H.Obj} {p:HPrime}
 {a:W.Bundle X X'} {b:W.Bundle Y Y'} {c:W.Bundle Z Z'} {e:W.Bundle R R'}
variable (a b)
def score (U V:X.Sub) (k:t.Speed):G.R:=
 a.mark V - k.rate * U.delta V
set_option synthInstance.maxSize 2048 in
lemma legal_score:Legal (@score G _ C _ H t W):=by
 refine legal_fun fun _ _ p0=>plot_fun fun _ r1 _ p1=>plot_fun fun _ r2 _ p2=>plot_fun fun _ r3 _ p3=>plot_fun fun _ r4 _ p4=>plot_fun fun _ r5 _ p5=>?_
 have x:=(((((p0.r3 r1).r3 r2).r3 r3).r3 r4).r3 r5)
 have y:=((((p1.r3 r2).r3 r3).r3 r4).r3 r5)
 have a:=(((p2.r3 r3).r3 r4).r3 r5)
 have u:=((p3.r3 r4).r3 r5)
 have v:=(p4.r3 r5)
 have k:=p5
 have m:=(((legal_mark.map x).app y).app a).app v
 have n:=((Sub.legal_delta.map x).app u).app v
 exact (Scale.legal_sub.map m).app ((Scale.legal_mul.map (Roof.Speed.legal_rate.map k)).app n)
open Classical in
def clip (U:X.Sub) (k:t.Speed):G.R:=
 if h:∃ V,∀ V',a.score U V' k≤a.score U V k
 then a.score U h.choose k else 0
def d (U:X.Sub) (k:t.Speed:=t.fast):G.R:=
 a.clip U k - a.clip ⊥ k
def vol (k:t.Speed:=t.fast):G.R:=a.d ⊤ k
def pole (f:HX.Hom X Y) (k:t.Speed:=t.fast):G.R:=
 a.vol k - (Curve.Bundle.prod a b).d f.graph k
@[simp] theorem d_bot (k:t.Speed:=t.fast):a.d ⊥ k=0:=sub_self _
@[simp] theorem d_top (k:t.Speed:=t.fast):a.d ⊤ k=a.vol k:=rfl
def Best (U V:X.Sub) (k:t.Speed):Prop:=
 ∀ V',a.score U V' k≤a.score U V k
lemma Best.clip {a:W.Bundle X X'} {k:t.Speed} {U V:X.Sub} (h:a.Best U V k):
   a.clip U k=a.mark V - k.rate * U.delta V:=by
 have e:∃ V,∀ V',a.score U V' k≤a.score U V k:=⟨V,h⟩
 rw [Bundle.clip,dite_eq_left e]
 exact le_antisymm (h _) (e.choose_spec V)
section
variable {I:NSA.Obj.{3}} {A:I→C.Obj} {B:I→HPrime→H.Obj}
 {x:∀ i,W.Bundle (A i) (B i)} {U V:∀ i,(A i).Sub}
 {k:I→t.Speed}
lemma reward_score (h:Petit A) (b:Petit B) (l:Petit x)
   (u:Richly U) (v:Richly V) (s:Petit k):
   Reward (fun i=>(x i).score (U i) (V i) (k i)):=by
 have:=W.fertile
 unfold score
 have p:Petit (fun i=>(k i).rate):=by
   refine ⟨legal_fun fun _ _ w=>Roof.Speed.legal_rate.map (s.legal.map w),s.small.mp ?_⟩
   exact fun _ _ e=>heq_of_eq (congrArg Roof.Speed.rate (eq_of_heq e))
 exact (reward_mark h b l v).sub_penalty
   ((((Sub.twoway_leak h u v).add (Sub.twoway_leak h v u)).mul_left p.global).penalty)
end
variable [C.Compact]
lemma exists_best_family {I:NSA.Obj} [Testable I]
   {X:I→C.Obj} {X':I→HPrime→H.Obj} (a:∀ i,W.Bundle (X i) (X' i))
   (U:∀ i,(X i).Sub) (k:I→t.Speed)
   (hx:Legal X:=by first | assumption | exact legal_fun fun _ _ _=>(legal_all _).plot) (hx':Legal X':=by first | assumption | exact legal_fun fun _ _ _=>Legal.plot (by assumption))
   (ha:Legal a:=by first | assumption | exact legal_fun fun _ _ _=>(legal_all _).plot) (hu:Legal U:=by first | assumption | exact legal_fun fun _ _ _=>(legal_all _).plot) (hk:Legal k:=by first | assumption | exact legal_fun fun _ _ _=>(legal_all _).plot):
   ∃ V:∀ i,(X i).Sub,Legal V∧∀ i,(a i).Best (U i) (V i) (k i):=
 (stocked_sub X hx).max (fun i V=>(a i).score (U i) V (k i))
   (fun _ r hr _ v=>reward_score (hx.petit.pull r hr) (hx'.petit.pull r hr)
     (ha.petit.pull r hr) (Sub.rich_petit (hx.petit.pull r hr) (hu.petit.pull r hr)) v (hk.petit.pull r hr))
lemma best (U:X.Sub) (k:t.Speed):∃ V,a.Best U V k:=by
 have:=a.legal_hot
 obtain ⟨V,_,h⟩:=exists_best_family (fun _:fixed Unit=>a) (fun _=>U) (fun _=>k)
 exact ⟨_,h (std ())⟩
set_option synthInstance.maxSize 2048 in
lemma legal_clip:Legal (@clip G _ C _ H t W):=by
 refine legal_fun fun SI0 oI0 hI0=>?_
 refine plot_fun fun SI1 rI1 oI1 hI1=>?_
 refine plot_fun fun SI2 rI2 oI2 hI2=>?_
 refine plot_fun fun SI3 rI3 oI3 hI3=>?_
 refine plot_fun fun I rI4 k hk=>?_
 let X:=fun i₀:I=>oI0 (rI1 (rI2 (rI3 (rI4 i₀))))
 have hx:Plot X:=((((hI0.r3 rI1).r3 rI2).r3 rI3).r3 rI4)
 let X':=fun i₀:I=>oI1 (rI2 (rI3 (rI4 i₀)))
 have hx':Plot X':=(((hI1.r3 rI2).r3 rI3).r3 rI4)
 let a:=fun i₀:I=>oI2 (rI3 (rI4 i₀))
 have ha:Plot a:=((hI2.r3 rI3).r3 rI4)
 let U:=fun i₀:I=>oI3 (rI4 i₀)
 have hu:Plot U:=(hI3.r3 rI4)
 obtain ⟨V,hv,h⟩:=exists_best_family a U k hx.asLegal hx'.asLegal ha.asLegal hu.asLegal hk.asLegal
 rw [show (fun i=>(a i).clip (U i) (k i)) =
   (fun i=>(a i).score (U i) (V i) (k i)) from funext (fun i=>(h i).clip)]
 exact (((((legal_score.map hx).app hx').app ha).app hu).app
   (hv.map (plot_id _))).app hk
set_option synthInstance.maxSize 2048 in
lemma legal_d:Legal (@d G _ C _ H t W):=by
 refine legal_fun fun _ _ p0=>plot_fun fun _ r1 _ p1=>plot_fun fun _ r2 _ p2=>plot_fun fun _ r3 _ p3=>plot_fun fun _ r4 _ p4=>?_
 have x:=((((p0.r3 r1).r3 r2).r3 r3).r3 r4)
 have y:=(((p1.r3 r2).r3 r3).r3 r4)
 have a:=((p2.r3 r3).r3 r4)
 have u:=(p3.r3 r4)
 have k:=p4
 have b:=((legal_clip.map x).app y).app a
 exact (Scale.legal_sub.map ((b.app u).app k)).app ((b.app (Sub.legal_bot.map x)).app k)
set_option synthInstance.maxSize 2048 in
lemma legal_vol:Legal (@vol G _ C _ H t W):=by
 refine legal_fun fun _ _ p0=>plot_fun fun _ r1 _ p1=>plot_fun fun _ r2 _ p2=>plot_fun fun _ r3 _ p3=>?_
 have x:=(((p0.r3 r1).r3 r2).r3 r3)
 have y:=((p1.r3 r2).r3 r3)
 have a:=(p2.r3 r3)
 have k:=p3
 exact ((((legal_d.map x).app y).app a).app (Sub.legal_top.map x)).app k
set_option synthInstance.maxSize 2048 in
lemma legal_pole:Legal (@pole G _ C _ H t W):=by
 refine legal_fun fun _ _ p0=>plot_fun fun _ r1 _ p1=>plot_fun fun _ r2 _ p2=>plot_fun fun _ r3 _ p3=>plot_fun fun _ r4 _ p4=>plot_fun fun _ r5 _ p5=>plot_fun fun _ r6 _ p6=>plot_fun fun _ r7 _ p7=>?_
 have x:=(((((((p0.r3 r1).r3 r2).r3 r3).r3 r4).r3 r5).r3 r6).r3 r7)
 have y:=((((((p1.r3 r2).r3 r3).r3 r4).r3 r5).r3 r6).r3 r7)
 have u:=(((((p2.r3 r3).r3 r4).r3 r5).r3 r6).r3 r7)
 have v:=((((p3.r3 r4).r3 r5).r3 r6).r3 r7)
 have a:=(((p4.r3 r5).r3 r6).r3 r7)
 have b:=((p5.r3 r6).r3 r7)
 have f:=(p6.r3 r7)
 have k:=p7
 have p:=(((((legal_prod.map x).app y).app u).app v).app a).app b
 have j:=((Hom.legal_graph.map x).app y).app f
 have z:=(((legal_vol.map x).app u).app a).app k
 exact (Scale.legal_sub.map z).app (((((legal_d.map ((Obj.legal_prod.map x).app y)).app (prodPlot30 u v)).app p).app j).app k)
lemma le_clip (U V:X.Sub) (k:t.Speed):
   a.mark V - k.rate * U.delta V≤a.clip U k:=by
 obtain ⟨U',h⟩:=a.best U k
 rw [h.clip]
 exact h V
section
variable {I:NSA.Obj.{3}} {A:I→C.Obj} {B:I→HPrime→H.Obj}
 {x:∀ i,W.Bundle (A i) (B i)} {U:∀ i,(A i).Sub} {k:I→t.Speed}
lemma minted_sub_petit (h:Petit A):
   Minted (fun i=>(A i).Sub):=by
 obtain ⟨P,r,Y,l,rfl⟩:=h.factor
 exact (minted_sub Y l).pull r (isInternal_arr r)
lemma reward_clip (h:Petit A) (b:Petit B) (l:Petit x)
   (u:Richly U) (s:Petit k):
   Reward (fun i=>(x i).clip (U i) (k i)):=by
 refine (minted_sub_petit h).stocked.reward
   (fun i V=>(x i).score (U i) V (k i)) (fun i V=>(x i).le_clip ..) ?_ (fun _ r hr _ v=>
     reward_score (h.pull r hr) (b.pull r hr) (l.pull r hr) (u.pull r hr) v (s.pull r hr))
 intro i
 obtain ⟨V,v⟩:=(x i).best (U i) (k i)
 exact ⟨_,v.clip.symm⟩
lemma reward_d (h:Petit A) (b:Petit B) (l:Petit x)
   (u:Richly U) (s:Petit k):
   Reward (fun i=>(x i).d (U i) (k i)):=by
 have w:Petit (fun i=>(x i).clip ⊥ (k i)):=by
   refine ⟨legal_fun fun _ _ p=>?_,(h.small.and (b.small.and (l.small.and s.small))).mp ?_⟩
   · have t:=h.legal.map p
     exact ((((legal_clip.map t).app (b.legal.map p)).app (l.legal.map p)).app (Sub.legal_bot.map t)).app (s.legal.map p)
   · rintro i j ⟨a,c,d,e⟩
     have n:(⊥:(A i).Sub) ≍ (⊥:(A j).Sub):=by rw [eq_of_heq a]
     apply heq_of_eq
     congr 1 <;> first | assumption | exact eq_of_heq (by assumption)
 exact (reward_clip h b l u s).sub_penalty w.global.penalty
end
lemma mark_le_clip (U:X.Sub) (k:t.Speed):a.mark U≤a.clip U k:=by
 simpa using a.le_clip U U k
lemma clip_lip (U V:X.Sub) (k:t.Speed):
   |a.clip U k - a.clip V k|≤k.rate * U.delta V:=by
 have aux (U V:X.Sub):a.clip U k - a.clip V k≤k.rate * U.delta V:=by
   obtain ⟨U',h⟩:=a.best U k
   have e:=V.delta_triangle U U'
   rw [V.delta_comm U] at e
   linarith only [a.le_clip V U' k,h.clip,mul_le_mul_of_nonneg_left e k.nonneg]
 have:=aux V U
 rw [V.delta_comm] at this
 exact abs_sub_le_iff.mpr ⟨aux U V,this⟩
lemma d_lip (U V:X.Sub) (k:t.Speed:=t.fast):
   |a.d U k - a.d V k|≤k.rate * U.delta V:=by
 simpa [d] using a.clip_lip U V k
lemma abs_d_le (U:X.Sub) (k:t.Speed:=t.fast):
   |a.d U k|≤k.rate * U.dim:=by simpa using a.d_lip U ⊥ k
variable [W.Sound]
lemma clip_bot_nonneg (k:t.Speed):0≤a.clip ⊥ k:=by simpa using a.mark_le_clip ⊥ k
lemma clip_upper (U:X.Sub) (k:t.Speed):t.r.Mod (max (a.clip U k) 0):=by
 obtain ⟨V,h⟩:=a.best U k
 rw [h.clip]
 have s:=sub_le_self (a.mark V) (mul_nonneg k.nonneg (U.delta_nonneg V))
 apply (Grow.of_abs_le _).trans (a.mark_upper V)
 rw [abs_of_nonneg (le_max_right _ _),abs_of_nonneg (le_max_right _ _)]
 exact max_le_max (Scale.R.val_le.mpr s) le_rfl
lemma clip_bot_mod (k:t.Speed):t.r.Mod (a.clip ⊥ k):=by
 have u:=a.clip_upper ⊥ k
 have v:(0:Hy ℝ)≤(a.clip ⊥ k).val:=a.clip_bot_nonneg k
 rw [max_eq_left v] at u
 exact u
lemma d_upper (U:X.Sub) (k:t.Speed:=t.fast):t.r.Mod (max (a.d U k) 0):=by
 unfold d
 have s:=sub_le_self (a.clip U k) (a.clip_bot_nonneg k)
 apply (Grow.of_abs_le _).trans (a.clip_upper U k)
 rw [abs_of_nonneg (le_max_right _ _),abs_of_nonneg (le_max_right _ _)]
 exact max_le_max (Scale.R.val_le.mpr s) le_rfl
lemma mod_d (U:X.Sub) (k:t.Speed:=t.fast):t.h.Mod (a.d U k):=by
 exact mod_rate30 k.nonneg k.le (a.mod_sub_dim U) (a.abs_d_le U k) t.gaps.2.1.le t.gaps.2.2.le
lemma mod_vol (k:t.Speed:=t.fast):t.r.Mod (a.vol k):=by
 unfold vol d
 exact (mod_between30 (a.mark_le_clip ⊤ k) a.mark_top (a.clip_upper ⊤ k)).sub (a.clip_bot_mod k)
lemma mod_clip (U:X.Sub) (k:t.Speed):t.h.Mod (a.clip U k):=by
 have h:=a.mod_d U k
 unfold d at h
 have m:t.h.Mod (a.clip U k - a.clip ⊥ k).val:=h
 have v:t.h.Mod ((a.clip U k - a.clip ⊥ k) + a.clip ⊥ k).val:=
   m.add ((a.clip_bot_mod k).mono t.gaps.2.1.le)
 rwa [sub_add_cancel] at v
lemma mod_pole (f:HX.Hom X Y) (k:t.Speed:=t.fast):t.h.Mod (a.pole b f k):=by
 unfold pole
 exact ((a.mod_vol k).mono t.gaps.2.1.le).sub ((Curve.Bundle.prod a b).mod_d f.graph k)
omit [C.Compact] [W.Sound] in
def cap:G.R:=a.clip ⊥ ⟨0,le_rfl,nn_res30 G (zero_lt_two.trans_le t.h.two_le).le⟩
lemma mod_cap:t.r.Mod a.cap:=a.clip_bot_mod _
omit [W.Sound] in
lemma mark_le_cap (U:X.Sub):a.mark U≤a.cap:=by
 unfold cap
 simpa using a.le_clip ⊥ U ⟨0,le_rfl,nn_res30 G (zero_lt_two.trans_le t.h.two_le).le⟩
omit [W.Sound] in
lemma clip_le_cap (U:X.Sub) (k:t.Speed):a.clip U k≤a.cap:=by
 obtain ⟨V,h⟩:=a.best U k
 rw [h.clip]
 exact (sub_le_self _ (mul_nonneg k.nonneg (U.delta_nonneg V))).trans (a.mark_le_cap V)
lemma d_le_cap (U:X.Sub) (k:t.Speed:=t.fast):a.d U k≤a.cap:=
 (sub_le_self _ (a.clip_bot_nonneg k)).trans (a.clip_le_cap U k)
omit [W.Sound] in
lemma legal_cap:Legal (@cap G _ C _ H t W):=by
 refine legal_fun fun _ _ p0=>plot_fun fun _ r1 _ p1=>plot_fun fun _ r2 _ p2=>?_
 have x:=((p0.r3 r1).r3 r2)
 have y:=(p1.r3 r2)
 have a:=p2
 exact ((((legal_clip.map x).app y).app a).app (Sub.legal_bot.map x)).app (legal_all _).plot
namespace Best
variable {a} {U V:X.Sub} {k:t.Speed}
lemma affordable (h:a.Best U V k):t.h.Mod (a.mark V):=by
 have p:a.clip U k≤a.mark V:=by
   rw [h.clip]
   exact sub_le_self _ (mul_nonneg k.nonneg (U.delta_nonneg V))
 exact mod_between30 p (a.mod_clip U k) ((a.mark_upper V).mono t.gaps.2.1.le)
set_option maxHeartbeats 850000 in
lemma close (h:a.Best U V t.fast) (hm:t.r.Mod (a.d U)):
   t.r.Tiny (U.delta V):=by
 unfold d at hm
 have p:0≤(U.delta V).val:=U.delta_nonneg V
 exact close30 t.gaps.2.1 t.gaps.2.2.le p hm (a.clip_bot_mod t.fast) (a.mark_upper V)
   (congrArg (fun x:G.R=>(x-a.clip ⊥ t.fast).val) h.clip)
end Best
end Curve.Bundle
end Square
namespace HX.Sizes
open Square.Curve.Bundle
end HX.Sizes
end
end
-- Unit OAI.NumberTheory.RankCircuits.Square.WC.GraphOver
section
noncomputable section
namespace HX.Hom
open NSA Obj
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {X Y Z:C.Obj} {s:Obs G}
def graphOver (f:HX.Hom X Y) (U:X.Sub):(HX.Obj.prod X Y).Sub:=f.graph ⊓ U.prod ⊤
set_option synthInstance.maxSize 2048 in
lemma legal_graphOver:Legal (@graphOver G _ C):=by
 unfold graphOver
 refine legal_fun fun SI0 oI0 hI0=>?_
 refine plot_fun fun SI1 rI1 oI1 hI1=>?_
 refine plot_fun fun SI2 rI2 oI2 hI2=>?_
 refine plot_fun fun I rI3 U hu=>?_
 let A:=fun i₀:I=>oI0 (rI1 (rI2 (rI3 i₀)))
 have ha:Plot A:=(((hI0.r3 rI1).r3 rI2).r3 rI3)
 let B:=fun i₀:I=>oI1 (rI2 (rI3 i₀))
 have hb:Plot B:=((hI1.r3 rI2).r3 rI3)
 let g:=fun i₀:I=>oI2 (rI3 i₀)
 have hg:Plot g:=(hI2.r3 rI3)
 have hp:=(Obj.legal_prod.map ha).app hb
 have hq:=((legal_graph.map ha).app hb).app hg
 have ht:=Sub.legal_top.map hb
 have hv:=(((Sub.legal_prod.map ha).app hb).app hu).app ht
 exact ((Sub.legal_inf.map hp).app hq).app hv
@[simp] theorem mem_graphOver {f:HX.Hom X Y} {U:X.Sub} {z:(HX.Obj.prod X Y).El s}:
   (f.graphOver U).contains z↔(U).contains z.fst∧f z.fst=z.snd:=by
 simp [graphOver];exact and_comm
variable (f:HX.Hom X Y) (U:X.Sub)
lemma graphOver_le:f.graphOver U≤f.graph:=inf_le_left
@[simp] theorem graphOver_top:f.graphOver ⊤=f.graph:=by apply Sub.ext;intro x;simp
lemma graphOver_eq_image:
   f.graphOver U=((id X).pair f).image U:=by
 apply Sub.ext
 intro x
 simp [Hom.mem_image,El.ext_iff]
@[simp] theorem fst_image_graphOver:
   (fst X Y).image (f.graphOver U)=U:=by apply Sub.ext;intro x;simp [Hom.mem_image,El.exists_pair]
@[simp] theorem snd_image_graphOver:
   (snd X Y).image (f.graphOver U)=f.image U:=by apply Sub.ext;intro x;simp [Hom.mem_image,El.exists_pair]
@[simp] theorem dim_graphOver:(f.graphOver U).dim=U.dim:=by
 refine le_antisymm ?_ ?_
 · rw [graphOver_eq_image];exact dim_image_le _ _
 · simpa using dim_image_le (fst X Y) (f.graphOver U)
lemma graphOver_comp (g:HX.Hom Y Z):
   (g.comp f).graphOver U=((id X).prod g).image (f.graphOver U):=by
 apply Sub.ext;intro x;simp [Hom.mem_image,El.exists_pair,El.ext_iff]
lemma graph_comp_eq_image (g:HX.Hom Y Z):
   (g.comp f).graph=((id X).prod g).image f.graph:=by
 simpa using f.graphOver_comp ⊤ g
end HX.Hom
end
end
-- Unit OAI.NumberTheory.RankCircuits.Square.WC.Spec
section
noncomputable section
namespace Square
open NSA Growth HX HX.Obj
namespace Curve.Bundle
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {κH:HX.Sig G} {H:HX G κH} {t:Roof G} {W:Curve C H t}
 {X Y Z R:C.Obj} {X' Y' Z' R':HPrime→H.Obj} {p:HPrime}
 {a:W.Bundle X X'} {b:W.Bundle Y Y'} {c:W.Bundle Z Z'} {d:W.Bundle R R'}
set_option synthInstance.maxSize 2048 in
structure Spec (a:W.Bundle X X') (b:W.Bundle Y Y') (p:HPrime)
   (f:HX.Hom X Y) (f':HX.Hom (X' p) (Y' p)):Prop where
 mem:p ∈ t.primes
 graph:(Curve.Bundle.prod a b).red p f.graph=f'.graph
lemma Spec.unique {f f' g'} (hf:a.Spec b p f f') (hg:a.Spec b p f g'):f'=g':=
 Hom.graph_injective (hf.graph.symm.trans hg.graph)
lemma Spec.congr {f g f' g'} (hf:a.Spec b p f f')
   (h:f=g) (h':f'=g'):a.Spec b p g g':=by rwa [← h,← h']
variable [W.Sound]
namespace Spec
lemma of_le {f f'} (hp:p ∈ t.primes)
   (h:(Curve.Bundle.prod a b).red p f.graph≤f'.graph):a.Spec b p f f':=
 ⟨hp,Sub.eq_of_le_of_dim_ge h (by rw [dim_red _ hp,Hom.dim_graph,Hom.dim_graph,a.dim_hot hp])⟩
lemma of_ge {f f'} (hp:p ∈ t.primes)
   (h:f'.graph≤(Curve.Bundle.prod a b).red p f.graph):a.Spec b p f f':=
 ⟨hp,(Sub.eq_of_le_of_dim_ge h (by rw [dim_red _ hp,Hom.dim_graph,Hom.dim_graph,
   a.dim_hot hp])).symm⟩
lemma pull {f f'} (hf:b.Spec c p f f') {g g' h h'}
   (hg:a.Arrow b g g') (hh:a.Arrow c h h')
   {U:X.Sub} (e:∀ x:X.El ⊤,(U).contains x→f (g x)=h x)
   {s:Obs G} (x:(X' p).El s) (hx:(a.red p U).contains x):
   f' (g' p x)=h' p x:=by
 have e₀:(g.pair h).image U≤f.graph:=Hom.image_le_iff.mpr (by simpa)
 simpa [hf.graph] using Hom.map_mem ((hg.pair hh).red_maps hf.mem e₀) hx
lemma pair {f f' g g'} (hf:a.Spec b p f f') (hg:a.Spec c p g g'):
   a.Spec (Curve.Bundle.prod b c) p (f.pair g) (f'.pair g'):=by
 apply of_le hf.mem
 intro s x hx
 simp [El.ext_iff]
 constructor
 · simpa using hf.pull (a.arrow_fst (Curve.Bundle.prod b c))
     ((b.arrow_fst c).comp (a.arrow_snd (Curve.Bundle.prod b c))) (by simp +contextual [El.ext_iff]) x hx
 · simpa using hg.pull (a.arrow_fst (Curve.Bundle.prod b c))
     ((b.arrow_snd c).comp (a.arrow_snd (Curve.Bundle.prod b c))) (by simp +contextual [El.ext_iff]) x hx
lemma comp_arrow {f f' g g'} (hg:b.Spec c p g g') (hf:a.Arrow b f f'):
   a.Spec c p (g.comp f) (g'.comp (f' p)):=by
 apply of_le hg.mem
 intro s x hx
 simpa using hg.pull (hf.comp (a.arrow_fst c)) (a.arrow_snd c) (by simp) x hx
set_option maxHeartbeats 1200000 in
lemma prod {f f' g g'} (hf:a.Spec b p f f') (hg:c.Spec d p g g'):
   (Curve.Bundle.prod a c).Spec (Curve.Bundle.prod b d) p (f.prod g) (f'.prod g'):=
 (hf.comp_arrow (a.arrow_fst c)).pair (hg.comp_arrow (a.arrow_snd c))
lemma graphOver {f f'} (hf:a.Spec b p f f') (U:X.Sub):
   (Curve.Bundle.prod a b).red p (f.graphOver U)=f'.graphOver (a.red p U):=by
 apply Sub.eq_of_le_of_dim_ge
 · unfold Hom.graphOver
   rw [← hf.graph,← b.red_top hf.mem,← red_prod _ _ hf.mem]
   exact le_inf (red_mono _ hf.mem inf_le_left) (red_mono _ hf.mem inf_le_right)
 · simp [dim_red _ hf.mem]
lemma red_image {f f'} (hf:a.Spec b p f f') (U:X.Sub):
   f'.image (a.red p U)≤b.red p (f.image U):=by
 simpa [hf.graphOver U] using (a.arrow_snd b).red hf.mem (f.graphOver U)
lemma red_maps {f f'} (hf:a.Spec b p f f')
   {U:X.Sub} {V:Y.Sub} (h:f.image U≤V):
   f'.image (a.red p U)≤b.red p V:=
 (hf.red_image U).trans (b.red_mono hf.mem h)
end Spec
lemma Arrow.spec {f f'} (hf:a.Arrow b f f') (hp:p ∈ t.primes):
   a.Spec b p f (f' p):=by
 apply Spec.of_ge hp
 have:=(a.arrow_id.pair hf).red hp ⊤
 rwa [a.red_top hp,← Hom.graphOver_eq_image,← Hom.graphOver_eq_image,
   Hom.graphOver_top,Hom.graphOver_top] at this
lemma spec_id (a:W.Bundle X X') (hp:p ∈ t.primes):
   a.Spec a p (Hom.id X) (Hom.id _):=a.arrow_id.spec hp
lemma Spec.comp {f f' g g'} (hg:b.Spec c p g g') (hf:a.Spec b p f f'):
   a.Spec c p (g.comp f) (g'.comp f'):=by
 apply Spec.of_ge hf.mem
 rw [Hom.graph_comp_eq_image,Hom.graph_comp_eq_image,← hf.graph]
 exact ((a.spec_id hf.mem).prod hg).red_image f.graph
section
variable (a b)
lemma spec_zero (hp:p ∈ t.primes):
   a.Spec b p 0 0:=
 (a.arrow_zero b).spec hp
lemma spec_fst (hp:p ∈ t.primes):
   (Curve.Bundle.prod a b).Spec a p (Hom.fst ..) (Hom.fst ..):=
 (a.arrow_fst b).spec hp
lemma spec_snd (hp:p ∈ t.primes):
   (Curve.Bundle.prod a b).Spec b p (Hom.snd ..) (Hom.snd ..):=
 (a.arrow_snd b).spec hp
lemma spec_inl (hp:p ∈ t.primes):
   a.Spec (Curve.Bundle.prod a b) p (Hom.inl ..) (Hom.inl ..):=
 (a.arrow_inl b).spec hp
lemma spec_inr (hp:p ∈ t.primes):
   b.Spec (Curve.Bundle.prod a b) p (Hom.inr ..) (Hom.inr ..):=
 (a.arrow_inr b).spec hp
lemma spec_swap (hp:p ∈ t.primes):
   (Curve.Bundle.prod a b).Spec (Curve.Bundle.prod b a) p (Hom.swap ..) (Hom.swap ..):=
 (a.arrow_swap b).spec hp
end
namespace Spec
lemma add {f f' g g'} (hf:a.Spec b p f f') (hg:a.Spec b p g g'):
   a.Spec b p (f+g) (f'+g'):=
 (b.arrow_plus.spec hf.mem).comp (hf.pair hg)
lemma neg {f f'} (hf:a.Spec b p f f'):a.Spec b p (-f) (-f'):=by
 exact ((b.arrow_id.neg.spec hf.mem).comp hf).congr (by apply Hom.ext;intro ξ;simp) (by apply Hom.ext;intro ξ;simp)
lemma sub {f f' g g'} (hf:a.Spec b p f f') (hg:a.Spec b p g g'):
   a.Spec b p (f-g) (f'-g'):=by
 simpa only [sub_eq_add_neg] using hf.add hg.neg
lemma copair {f f' g g'} (hf:a.Spec c p f f') (hg:b.Spec c p g g'):
   (Curve.Bundle.prod a b).Spec c p (f.copair g) (f'.copair g'):=
 (hf.comp (a.spec_fst b hf.mem)).add (hg.comp (a.spec_snd b hf.mem))
lemma via_epi {g g' f f'} (hg:a.Spec b p g g')
   (hs:g'.Surjective)
   (h:a.Spec c p (f.comp g) (f'.comp g')):
   b.Spec c p f f':=by
 apply of_ge h.mem
 intro s x hx
 obtain ⟨y,hy⟩:=hs x.fst
 have hh:=(hg.pair h).red_maps
   (U:=⊤) (V:=f.graph) (by rw [Hom.image_le_iff];simp)
 rw [a.red_top h.mem] at hh
 simpa [hy,Hom.mem_graph.mp hx] using Hom.map_mem hh (x:=y) Sub.mem_top
lemma via_mono {g g' f f'} (hg:b.Spec c p g g')
   (hi:g'.Injective)
   (h:a.Spec c p (g.comp f) (g'.comp f')):
   a.Spec b p f f':=by
 apply of_le h.mem
 intro s x hx
 have hh:=Hom.map_mem (((a.spec_id h.mem).prod hg).red_image f.graph) hx
 rw [← Hom.graph_comp_eq_image,h.graph] at hh
 exact Hom.mem_graph.mpr (hi (by simpa using hh))
lemma inv {f f'} (hf:a.Spec b p f f') (h:f.Bijective) (h':f'.Bijective):
   b.Spec a p (f.inv h) (f'.inv h'):=by
 apply hf.via_epi h'.2
 exact (a.spec_id hf.mem).congr (by apply Hom.ext;intro ξ;simp) (by apply Hom.ext;intro ξ;simp)
lemma red_eq {f f'} (hf:a.Spec b p f f') (hi:f'.Injective) (U:X.Sub):
   b.red p (f.image U)=f'.image (a.red p U):=by
 symm
 refine Sub.eq_of_le_of_dim_ge (hf.red_image U) ?_
 rw [b.dim_red hf.mem,hi.dim_image,a.dim_red hf.mem]
 exact mul_le_mul_of_nonneg_left (f.dim_image_le U) (nn_res30 G t.bar_bounds.1.le)
end Spec
end Curve.Bundle
end Square
end
end
-- Unit OAI.NumberTheory.RankCircuits.Square.WC.Rebate
section
noncomputable section
namespace Square
open NSA Growth HX HX.Obj
open scoped HX.Sizes
section
variable {G:Scale} {k:HX.Sig G} {H:HX G k}
private lemma subPlot30 {I:Probe} {X Y:I→H.Obj} {U:∀ i,(Y i).Sub}
   {V:∀ i,(HX.Obj.prod (X i) (Y i)).Sub} {R:∀ i,(Y i).Sub}
   (x:Plot X) (y:Plot Y) (u:Plot U) (v:Plot V) (r:Plot R):
   Plot (fun i=>(U i).leak ((Hom.snd ..).pass (V i) (R i))):=by
 have j:=(Obj.legal_prod.map x).app y
 have n:=(Hom.legal_snd.map x).app y
 exact ((Sub.legal_leak.map y).app u).app ((((Hom.legal_pass.map j).app y).app n).app v |>.app r)
end
section
variable {G:Scale} {I:NSA.Obj.{0}} {x y a b c d:I→G.R}
private lemma add30 (p:Legal x) (q:Legal y):Legal (fun i=>x i+y i):=
 legal_fun fun _ _ h=>(Scale.legal_add.map (p.map h)).app (q.map h)
private lemma sub30 (p:Legal x) (q:Legal y):Legal (fun i=>x i-y i):=
 legal_fun fun _ _ h=>(Scale.legal_sub.map (p.map h)).app (q.map h)
private lemma mul30 (a:G.R) (q:Legal y):Legal (fun i=>a*y i):=
 legal_fun fun _ _ h=>(Scale.legal_mul.map (legal_all a).plot).app (q.map h)
private lemma sum30 (s:HFinset I) [G.Light s] (p:Legal x) (q:Legal y)
   (r:Legal a) (t:Legal b) (u:Legal c) (v:Legal d)
   (e:∀ i ∈ s,x i+y i+a i≤b i+c i+d i):
   Scale.sumOn s x+Scale.sumOn s y+Scale.sumOn s a≤
     Scale.sumOn s b+Scale.sumOn s c+Scale.sumOn s d:=by
 rw [←Scale.sumOn_add s p q,←Scale.sumOn_add s (add30 p q) r,
     ←Scale.sumOn_add s t u,←Scale.sumOn_add s (add30 t u) v]
 exact Scale.sumOn_mono s (add30 (add30 p q) r) (add30 (add30 t u) v) e
private lemma diff30 (s:HFinset I) [G.Light s] (p:Legal x) (q:Legal y)
   (r:Legal a) (e:∀ i ∈ s,x i-y i=a i):
   Scale.sumOn s x-Scale.sumOn s y=Scale.sumOn s a:=by
 rw [←Scale.sumOn_sub s p q]
 exact Scale.sumOn_congr s (sub30 p q) r e
private lemma mod30 {r:Scale} {a b d:G.R} (p:r.Mod a) (q:r.Mod b) (s:r.Mod d):
   r.Mod (a-(3*b/2)*d).val:=by
 have u:r.Mod 3:=(HasSt.ofNat (K:=Hy ℝ) 3).bdd.weaken
 have v:r.Mod (2:Hy ℝ)⁻¹:=
   (HasSt.inv (HasSt.ofNat (K:=Hy ℝ) 2) (by norm_num)).bdd.weaken
 rw [div_eq_mul_inv]
 exact p.sub (((u.mul q).mul v).mul s)
end
namespace Curve.Bundle
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {κH:HX.Sig G} {H:HX G κH} {t:Roof G} {W:Curve C H t}
 {X Y Z R:C.Obj} {X' Y' Z' R':HPrime→H.Obj} {p:HPrime}
 {a:W.Bundle X X'} {b:W.Bundle Y Y'} {c:W.Bundle Z Z'} {e:W.Bundle R R'}
variable (a b) (f:HX.Hom X Y)
def refund (U:X.Sub) (V:Y.Sub) (p:HPrime):G.R:=
 (b.red p (f.pass U V)).leak
   ((Hom.snd ..).pass ((Curve.Bundle.prod a b).red p (f.graphOver U)) (b.red p V))
def rebate (U:X.Sub) (V:Y.Sub):G.R:=
 Scale.sumOn t.pays (a.refund b f U V)
set_option synthInstance.maxSize 2048 in
lemma legal_refund:Legal (@refund G _ C _ H t W):=by
 refine legal_fun fun _ _ p0=>plot_fun fun _ r1 _ p1=>plot_fun fun _ r2 _ p2=>plot_fun fun _ r3 _ p3=>plot_fun fun _ r4 _ p4=>plot_fun fun _ r5 _ p5=>plot_fun fun _ r6 _ p6=>plot_fun fun _ r7 _ p7=>plot_fun fun _ r8 _ p8=>plot_fun fun _ r9 _ p9=>?_
 have x:=(((((((((p0.r3 r1).r3 r2).r3 r3).r3 r4).r3 r5).r3 r6).r3 r7).r3 r8).r3 r9)
 have y:=((((((((p1.r3 r2).r3 r3).r3 r4).r3 r5).r3 r6).r3 r7).r3 r8).r3 r9)
 have u:=(((((((p2.r3 r3).r3 r4).r3 r5).r3 r6).r3 r7).r3 r8).r3 r9)
 have v:=((((((p3.r3 r4).r3 r5).r3 r6).r3 r7).r3 r8).r3 r9)
 have a:=(((((p4.r3 r5).r3 r6).r3 r7).r3 r8).r3 r9)
 have b:=((((p5.r3 r6).r3 r7).r3 r8).r3 r9)
 have f:=(((p6.r3 r7).r3 r8).r3 r9)
 have i:=((p7.r3 r8).r3 r9)
 have j:=(p8.r3 r9)
 have p:=p9
 have z:=(((((legal_prod.map x).app y).app u).app v).app a).app b
 have w:=(((legal_red.map y).app v).app b).app p
 have m:=((((Hom.legal_pass.map x).app y).app f).app i).app j
 have n:=(((Hom.legal_graphOver.map x).app y).app f).app i
 have k:=((((legal_red.map ((Obj.legal_prod.map x).app y)).app (prodPlot30 u v)).app z).app p).app n
 exact subPlot30 (u.app p) (v.app p) (w.app m) k (w.app j)
set_option synthInstance.maxSize 2048 in
lemma legal_rebate:Legal (@rebate G _ C _ H t W):=by
 refine legal_fun fun _ _ p0=>plot_fun fun _ r1 _ p1=>plot_fun fun _ r2 _ p2=>plot_fun fun _ r3 _ p3=>plot_fun fun _ r4 _ p4=>plot_fun fun _ r5 _ p5=>plot_fun fun _ r6 _ p6=>plot_fun fun _ r7 _ p7=>plot_fun fun _ r8 _ p8=>?_
 have x:=((((((((p0.r3 r1).r3 r2).r3 r3).r3 r4).r3 r5).r3 r6).r3 r7).r3 r8)
 have y:=(((((((p1.r3 r2).r3 r3).r3 r4).r3 r5).r3 r6).r3 r7).r3 r8)
 have u:=((((((p2.r3 r3).r3 r4).r3 r5).r3 r6).r3 r7).r3 r8)
 have v:=(((((p3.r3 r4).r3 r5).r3 r6).r3 r7).r3 r8)
 have a:=((((p4.r3 r5).r3 r6).r3 r7).r3 r8)
 have b:=(((p5.r3 r6).r3 r7).r3 r8)
 have f:=((p6.r3 r7).r3 r8)
 have i:=(p7.r3 r8)
 have j:=p8
 exact sumPlot30 (s:=t.pays) (((((((((legal_refund.map x).app y).app u).app v).app a).app b).app f).app i).app j)
set_option synthInstance.maxSize 2048 in
lemma legal_refund_p (U:X.Sub) (V:Y.Sub):Legal (a.refund b f U V):=by
 have ha:Legal X':=a.legal_hot
 have hb:Legal Y':=b.legal_hot
 exact (((((((((legal_refund.app (legal_all X)).app (legal_all Y)).app ha).app hb).app
   (legal_all a)).app (legal_all b)).app (legal_all f)).app (legal_all U)).app (legal_all V))
lemma refund_nonneg (U:X.Sub) (V:Y.Sub) (p:HPrime):
   0≤a.refund b f U V p:=Sub.leak_nonneg ..
lemma rebate_nonneg (U:X.Sub) (V:Y.Sub):0≤a.rebate b f U V:=
 Scale.sumOn_nonneg t.pays (f:=a.refund b f U V) (a.legal_refund_p b f U V) (fun p _=>a.refund_nonneg b f U V p)
lemma refund_le (U:X.Sub) (V:Y.Sub) (hp:p ∈ t.pays):
   a.refund b f U V p≤a.rebate b f U V:=
 Scale.single_le_sumOn _ (a.legal_refund_p b f U V) (fun _ _=>refund_nonneg ..) hp
variable {a b f} [W.Sound]
namespace Spec
variable {f':HX.Hom (X' p) (Y' p)} (hf:a.Spec b p f f')
include hf
lemma pass_le (U:X.Sub) (V:Y.Sub):
   f'.pass (a.red p U) (b.red p V)≤b.red p (f.pass U V):=
 sup_le (hf.red_maps le_sup_left) (red_mono _ hf.mem le_sup_right)
lemma le_stop (U:X.Sub) (V:Y.Sub):
   a.red p (f.stop U V)≤f'.stop (a.red p U) (b.red p V):=
 le_inf (red_mono _ hf.mem inf_le_left)
   (Hom.image_le.mp (hf.red_maps (f.image_stop U V)))
lemma refund_eq (U:X.Sub) (V:Y.Sub):
   a.refund b f U V p =
     (b.red p (f.pass U V)).leak (f'.pass (a.red p U) (b.red p V)):=by
 simp [refund,hf.graphOver,Hom.pass]
lemma refund_eq_pass (U:X.Sub) (V:Y.Sub):
   a.refund b f U V p=(b.red p (f.pass U V)).dim -
     (f'.pass (a.red p U) (b.red p V)).dim:=by
 rw [hf.refund_eq,Sub.leak,inf_of_le_right (hf.pass_le U V)]
lemma refund_eq_stop (U:X.Sub) (V:Y.Sub):
   a.refund b f U V p=(f'.stop (a.red p U) (b.red p V)).dim -
     (a.red p (f.stop U V)).dim:=by
 have e:=f'.dim_stop_pass (a.red p U) (b.red p V)
 rw [a.dim_red hf.mem,b.dim_red hf.mem] at e
 rw [hf.refund_eq_pass,a.dim_red hf.mem,b.dim_red hf.mem]
 linear_combination (G.res t.bar) * f.dim_stop_pass U V - e
lemma refund_eq_bar (U:X.Sub) (V:Y.Sub):
   a.refund b f U V p=G.res t.bar * (f.image U).leak V -
     (f'.image (a.red p U)).leak (b.red p V):=by
 rw [hf.refund_eq_pass,b.dim_red hf.mem,Sub.leak_eq,Sub.leak_eq,b.dim_red hf.mem]
 unfold Hom.pass
 ring
lemma refund_lip (U U':X.Sub) (V V':Y.Sub):
   a.refund b f U V p - a.refund b f U' V' p≤
     G.res t.bar * (U.delta U' + V.delta V'):=by
 rw [hf.refund_eq_pass,hf.refund_eq_pass,b.dim_red hf.mem,b.dim_red hf.mem]
 have e:(f.pass U V).dim - (f.pass U' V').dim≤U.leak U' + V.leak V':=by
   linarith only [(f.pass U V).dim_le_add_leak (f.pass U' V'),f.leak_stop_pass U U' V V',
     (f.stop U V).leak_nonneg (f.stop U' V')]
 have e':(f'.pass (a.red p U') (b.red p V')).dim - (f'.pass (a.red p U) (b.red p V)).dim≤
     G.res t.bar * (U'.leak U + V'.leak V):=by
   linarith only [(f'.pass (a.red p U') (b.red p V')).dim_le_add_leak (f'.pass (a.red p U) (b.red p V)),
     f'.leak_stop_pass (a.red p U') (a.red p U) (b.red p V') (b.red p V),
     a.red_leak hf.mem U' U,b.red_leak hf.mem V' V,
     (f'.stop (a.red p U') (b.red p V')).leak_nonneg (f'.stop (a.red p U) (b.red p V))]
 have h:0≤G.res t.bar:=nn_res30 G t.bar_bounds.1.le
 unfold Sub.delta
 linarith only [mul_le_mul_of_nonneg_left e h,e']
end Spec
lemma Arrow.rebate_lip {f'} (hf:a.Arrow b f f')
   (U U':X.Sub) (V V':Y.Sub):
   a.rebate b f U V - a.rebate b f U' V'≤
     G.res (HFinset.card t.pays) * (G.res t.bar * (U.delta U' + V.delta V')):=by
 rw [← Scale.sumOn_const (G:=G) t.pays,rebate,rebate,
   ← Scale.sumOn_sub _ (a.legal_refund_p b f U V) (a.legal_refund_p b f U' V')]
 have ha:Legal X':=a.legal_hot
 have hb:Legal Y':=b.legal_hot
 refine Scale.sumOn_mono t.pays ?_ ?_ ?_
 · exact sub30 (a.legal_refund_p b f U V) (a.legal_refund_p b f U' V')
 · exact legal_fun fun _ _ _=>(legal_all _).plot
 · exact (fun _ hp=>(hf.spec (t.only hp)).refund_lip U U' V V')
lemma rebate_graphOver (a:W.Bundle X X') (b:W.Bundle Y Y') (f:HX.Hom X Y)
   (U:X.Sub) (V:Y.Sub):
   (Curve.Bundle.prod a b).rebate b (Hom.snd ..) (f.graphOver U) V=a.rebate b f U V:=by
 unfold rebate
 refine Scale.sumOn_congr t.pays ((Curve.Bundle.prod a b).legal_refund_p b _ _ _) (a.legal_refund_p b _ _ _) ?_
 intro p hp
 rw [(a.spec_snd b (t.only hp)).refund_eq,refund]
 simp [Hom.pass]
lemma mod_rebate (a:W.Bundle X X') (b:W.Bundle Y Y') (f:HX.Hom X Y)
   (U:X.Sub) (V:Y.Sub):t.r.Mod (a.rebate b f U V):=by
 have h:a.rebate b f U V≤G.res (HFinset.card t.pays) * (G.res t.bar * Y.dim):=by
   rw [← Scale.sumOn_const (G:=G) t.pays,rebate]
   refine Scale.sumOn_mono t.pays (a.legal_refund_p b _ _ _) ?_ ?_
   · exact legal_fun fun _ _ _=>(legal_all _).plot
   · intro p hp
     rw [← b.dim_hot (t.only hp),refund]
     exact (Sub.leak_le_dim ..).trans (Sub.dim_le _)
 have p:=t.gaps.2.1.le.trans t.gaps.2.2.le
 exact mod_le30 (a.rebate_nonneg b f U V) h
   ((mod_res30 (t.r.light_mod t.pays) p).mul ((mod_res30 t.bar_bounds.2 p).mul b.mod_dim))
end Curve.Bundle
end Square
end
end
-- Unit OAI.NumberTheory.RankCircuits.Square.WC.Grade
section
noncomputable section
namespace Square
open NSA Growth HX HX.Obj
open scoped HX.Sizes
namespace Curve
set_option synthInstance.maxSize 2048 in
class Graded {G:Scale} {κC:HX.Sig G} {C:HX G κC} {κH:HX.Sig G} {H:HX G κH} {t:Roof G} (W:Curve C H t):Prop extends W.Sound where
 grade_mark {X Y X' Y'} {a:W.Bundle X X'} {b:W.Bundle Y Y'} {f f'}:
   a.Arrow b f f'→∀ U V,t.h.Mod (a.mark U)→t.h.Mod (b.mark V)→
   leQ30 (t.h.v) (a.mark U + b.mark V + a.rebate b f U V) (a.mark (f.stop U V) + b.mark (f.pass U V))
end Curve
namespace Curve.Bundle
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {κH:HX.Sig G} {H:HX G κH} {t:Roof G} {W:Curve C H t}
 {X Y Z R:C.Obj} {X' Y' Z' R':HPrime→H.Obj} {p:HPrime}
 {a:W.Bundle X X'} {b:W.Bundle Y Y'} {c:W.Bundle Z Z'} {e:W.Bundle R R'}
variable [C.Compact] [W.Graded] {f:HX.Hom X Y}
namespace Arrow
variable {f':∀ p,HX.Hom (X' p) (Y' p)}
set_option maxHeartbeats 950000 in
lemma grade_best (hf:a.Arrow b f f') {U U':X.Sub} {V V':Y.Sub} {k:t.Speed}
   (hu:a.Best U U' k) (hv:b.Best V V' k):
   leQ30 (t.h.v) (a.d U k + b.d V k + a.rebate b f U' V') (a.d (f.stop U V) k + b.d (f.pass U V) k):=by
 have h:(a.d U k + b.d V k) - (a.d (f.stop U V) k + b.d (f.pass U V) k)≤
     (a.mark U' + b.mark V') - (a.mark (f.stop U' V') + b.mark (f.pass U' V')):=by
   unfold d
   linarith only [hu.clip,hv.clip,mul_le_mul_of_nonneg_left (f.delta_stop_pass U U' V V') k.nonneg,
     a.le_clip (f.stop U V) (f.stop U' V') k,
     b.le_clip (f.pass U V) (f.pass U' V') k]
 apply shift30 (Graded.grade_mark hf U' V' hu.affordable hv.affordable)
 have k:=Scale.R.val_le.mpr h
 simp only [Scale.R.val_add,Scale.R.val_sub] at k
 linarith only [k]
lemma grade (hf:a.Arrow b f f') (U:X.Sub) (V:Y.Sub)
   (k:t.Speed:=t.fast):
   leQ30 (t.h.v) (a.d U k + b.d V k) (a.d (f.stop U V) k + b.d (f.pass U V) k):=by
 obtain ⟨U',hu⟩:=a.best U k
 obtain ⟨V',hv⟩:=b.best V k
 have e:0≤(a.rebate b f U' V').val:=a.rebate_nonneg b f U' V'
 exact AlmostLE.trans (.of_le (le_add_of_nonneg_right e)) (hf.grade_best hu hv)
set_option maxHeartbeats 950000 in
lemma grade_rebate (hf:a.Arrow b f f') (U:X.Sub) (V:Y.Sub)
   (uu:t.r.Mod (a.d U)) (vv:t.r.Mod (b.d V)):
   leQ30 (t.r.v) (a.d U + b.d V + a.rebate b f U V) (a.d (f.stop U V) + b.d (f.pass U V)):=by
 obtain ⟨U',hu⟩:=a.best U t.fast
 obtain ⟨V',hv⟩:=b.best V t.fast
 have p:=t.gaps.2.1.le.trans t.gaps.2.2.le
 have l:=Scale.R.val_le.mpr (hf.rebate_lip U U' V V')
 simp only [Scale.R.val_add,Scale.R.val_sub,Scale.R.val_mul] at l
 exact rebate30 t.gaps.2.1.le (mod_res30 (t.r.light_mod t.pays) p)
   (mod_res30 t.bar_bounds.2 p) (hu.close uu) (hv.close vv) (hf.grade_best hu hv)
   l
end Arrow
lemma super (a:W.Bundle X X') (U V:X.Sub) (k:t.Speed:=t.fast):
   leQ30 (t.h.v) (a.d U k + a.d V k) (a.d (U ⊓ V) k + a.d (U ⊔ V) k):=by
 simpa using a.arrow_id.grade U V k
namespace Arrow
variable {f':∀ p,HX.Hom (X' p) (Y' p)}
lemma push_d (hf:a.Arrow b f f') (U:X.Sub) (k:t.Speed:=t.fast):
   leQ30 (t.h.v) (a.d U k) (a.d (U ⊓ f.ker) k + b.d (f.image U) k):=by
 simpa using hf.grade U ⊥ k
lemma d_split (hf:a.Arrow b f f') {g g'} (hg:b.Arrow a g g')
   (h:g.comp f=Hom.id X) (U:X.Sub) (V:Y.Sub) (hv:V≤g.ker)
   (k:t.Speed:=t.fast):
   eq30 (t.h.v) (b.d (f.image U ⊔ V) k) (a.d U k + b.d V k):=by
 have hh {s} (x:X.El s):g (f x)=x:=by simpa using Hom.congr h x
 have e₁:f.stop U V=⊥:=by
   refine le_bot_iff.mp ?_
   intro s x hx
   simpa [hh] using hv ((Hom.mem_stop _).mp hx).2
 have e₂:g.image (f.image U ⊔ V)=U:=by
   have e:g.image V=⊥:=le_bot_iff.mp (Hom.image_le.mpr hv)
   rw [Hom.image_sup,e,sup_bot_eq,← Hom.image_comp,h]
   apply Sub.ext;intro;simp [Hom.mem_image]
 have e₃:V=(f.image U ⊔ V) ⊓ g.ker:=by
   apply Sub.eq_of_le_of_dim_ge (le_inf le_sup_right hv)
   have d₁:=f.dim_stop_pass U V
   rw [e₁,Sub.dim_bot,Hom.pass] at d₁
   have d₂:=g.dim_inf_ker_add_image (f.image U ⊔ V)
   rw [e₂] at d₂
   linarith only [d₁,d₂]
 have up:=hg.push_d (f.image U ⊔ V) k
 rw [← e₃,e₂] at up
 have low:=hf.grade U V k
 rw [e₁,d_bot _ k,Hom.pass] at low
 rw [add_comm] at up
 rw [Scale.R.val_zero,zero_add] at low
 exact AlmostLE.antisymm up low
lemma d_image (hf:a.Arrow b f f') {g g'} (hg:b.Arrow a g g')
   (h:g.comp f=Hom.id X) (U:X.Sub) (k:t.Speed:=t.fast):
   eq30 (t.h.v) (b.d (f.image U) k) (a.d U k):=by
 simpa using hf.d_split hg h U ⊥ bot_le k
end Arrow
set_option maxHeartbeats 950000 in
lemma d_prod (a:W.Bundle X X') (b:W.Bundle Y Y') (U:X.Sub) (V:Y.Sub)
   (k:t.Speed:=t.fast):
   eq30 (t.h.v) ((Curve.Bundle.prod a b).d (U.prod V) k) (a.d U k + b.d V k):=by
 have h₁:=(a.arrow_inr b).d_image (a.arrow_snd b) (by apply Hom.ext;intro;simp) V k
 have h₂:=(a.arrow_inl b).d_split (a.arrow_fst b) (by apply Hom.ext;intro;simp)
   U ((Hom.inr ..).image V) (by simp [Hom.image_le_iff]) k
 have e:U.prod V=(Hom.inl ..).image U ⊔ (Hom.inr ..).image V:=by
   apply Sub.ext;intro;simp [Sub.mem_sup,Hom.mem_image,El.ext_iff,El.exists_pair]
 rw [e]
 exact AlmostEq.trans h₂ ((AlmostEq.refl _).add h₁)
lemma vol_prod (a:W.Bundle X X') (b:W.Bundle Y Y')
   (k:t.Speed:=t.fast):
   eq30 (t.h.v) ((Curve.Bundle.prod a b).vol k) (a.vol k + b.vol k):=by
 have e:(⊤:X.Sub).prod (⊤:Y.Sub)=⊤:=by apply Sub.ext;intro;simp
 simpa [e] using a.d_prod b ⊤ ⊤ k
section
variable (a b f)
lemma d_graphOver_lower (U:X.Sub) (k:t.Speed:=t.fast):
   leQ30 (t.h.v) (a.d U k - a.pole b f k) ((Curve.Bundle.prod a b).d (f.graphOver U) k):=by
 have h:=(a.arrow_fst b).grade (f.graphOver ⊤) U k
 have e:(Hom.fst X Y).stop f.graph U=f.graphOver U:=by
   apply Sub.ext;intro;simp;exact and_comm
 rw [Hom.pass,Hom.fst_image_graphOver,top_sup_eq,d_top _ k,
   Hom.graphOver_top,e] at h
 unfold pole
 apply shift30 h
 simp only [Scale.R.val_add,Scale.R.val_sub]
 exact le_of_eq (by ring)
lemma d_graphOver_upper (U:X.Sub) (k:t.Speed:=t.fast):
   leQ30 (t.h.v) ((Curve.Bundle.prod a b).d (f.graphOver U) k) (a.d U k):=by
 have h:=(a.arrow_fst b).push_d (f.graphOver U) k
 have e:f.graphOver U ⊓ (Hom.fst ..).ker=⊥:=by
   apply Sub.ext;intro x
   by_cases hx:x.fst=0
   · simp [El.ext_iff,hx,eq_comm]
   · simp [El.ext_iff,hx]
 simpa [e] using h
lemma pole_nonneg (k:t.Speed:=t.fast):
   leQ30 (t.h.v) (0) (a.pole b f k):=by
 have h:=a.d_graphOver_upper b f ⊤ k
 rw [Hom.graphOver_top,d_top _ k] at h
 unfold pole
 apply shift30 h
 simp only [Scale.R.val_sub]
 exact le_of_eq (by ring)
omit [C.Compact] [W.Graded] in
private lemma graph_cuts (U:X.Sub) (V:Y.Sub):
   (Hom.snd X Y).stop (f.graphOver U) V=f.graphOver (f.stop U V)∧
   (Hom.snd X Y).pass (f.graphOver U) V=f.pass U V:=by
 constructor
 · apply Sub.ext;intro x
   by_cases h:f x.fst=x.snd <;> simp [h]
 · simp [Hom.pass]
lemma grade (U:X.Sub) (V:Y.Sub) (k:t.Speed:=t.fast):
   leQ30 (t.h.v) (a.d U k + b.d V k) (a.d (f.stop U V) k + b.d (f.pass U V) k + a.pole b f k):=by
 have h:=(a.arrow_snd b).grade (f.graphOver U) V k
 rw [(graph_cuts f U V).1,(graph_cuts f U V).2] at h
 exact splice30 (a.d_graphOver_lower b f U k) h (a.d_graphOver_upper b f (f.stop U V) k)
lemma grade_rebate (U:X.Sub) (V:Y.Sub)
   (uu:t.r.Mod (a.d U)) (vv:t.r.Mod (b.d V)) (pp:t.r.Mod (a.pole b f)):
   leQ30 (t.r.v) (a.d U + b.d V + a.rebate b f U V) (a.d (f.stop U V) + b.d (f.pass U V) + a.pole b f):=by
 have low:=a.d_graphOver_lower b f U
 have u:=squeeze30 (bounds30 low t.gaps.2.1.le)
   (bounds30 (a.d_graphOver_upper b f U) t.gaps.2.1.le) (uu.sub pp) uu
 have h:=(a.arrow_snd b).grade_rebate (f.graphOver U) V u vv
 rw [(graph_cuts f U V).1,(graph_cuts f U V).2,rebate_graphOver] at h
 exact spliceFee30 (bounds30 low t.gaps.2.1.le) h
   (bounds30 (a.d_graphOver_upper b f (f.stop U V)) t.gaps.2.1.le)
lemma push_d (U:X.Sub) (k:t.Speed:=t.fast):
   leQ30 (t.h.v) (a.d U k) (a.d (U ⊓ f.ker) k + b.d (f.image U) k + a.pole b f k):=by
 simpa using a.grade b f U ⊥ k
lemma push_inj (hi:f.Injective) (U:X.Sub) (k:t.Speed:=t.fast):
   leQ30 (t.h.v) (a.d U k) (b.d (f.image U) k + a.pole b f k):=by
 simpa [hi.ker] using a.push_d b f U k
end
end Curve.Bundle
end Square
end
end
-- Unit OAI.NumberTheory.RankCircuits.Square.WC.Pole
section
noncomputable section
namespace Square
open NSA Growth HX HX.Obj
open scoped HX.Sizes
namespace Curve.Bundle
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {κH:HX.Sig G} {H:HX G κH} {t:Roof G} {W:Curve C H t}
 {X Y Z R:C.Obj} {X' Y' Z' R':HPrime→H.Obj} {p:HPrime}
 {a:W.Bundle X X'} {b:W.Bundle Y Y'} {c:W.Bundle Z Z'} {e:W.Bundle R R'}
variable [C.Compact] [W.Graded]
lemma Arrow.pole {f f'} (hf:a.Arrow b f f') (k:t.Speed:=t.fast):
   eq30 (t.h.v) (a.pole b f k) (0):=by
 have h:=(a.arrow_id.pair hf).d_image (a.arrow_fst b) (by apply Hom.ext;intro;simp) ⊤ k
 rw [← Hom.graphOver_eq_image,Hom.graphOver_top,d_top _ k] at h
 unfold Bundle.pole
 exact ae_sub30 h
variable (a b c e)
lemma pole_id (k:t.Speed:=t.fast):eq30 (t.h.v) (a.pole a (Hom.id X) k) (0):=
 a.arrow_id.pole k
lemma pole_zero (k:t.Speed:=t.fast):eq30 (t.h.v) (a.pole b 0 k) (0):=
 (a.arrow_zero b).pole k
lemma pole_inverse (f:HX.Hom X Y) (g:HX.Hom Y X)
   (hfg:f.comp g=Hom.id _) (hgf:g.comp f=Hom.id _)
   (k:t.Speed:=t.fast):
   eq30 (t.h.v) (a.pole b f k - a.vol k) (b.pole a g k - b.vol k):=by
 have h:=(a.arrow_swap b).d_image (b.arrow_swap a) (by apply Hom.ext;intro;simp [El.ext_iff]) f.graph k
 have e:(Hom.swap ..).image f.graph=g.graph:=by
   apply Sub.ext;intro x
   simp [Hom.mem_image,El.exists_pair,El.ext_iff]
   constructor
   · intro u
     rw [← u]
     simpa using Hom.congr hgf x.snd
   · intro u
     rw [← u]
     simpa using Hom.congr hfg x.fst
 rw [e] at h
 unfold pole
 apply shiftEq30 h
 simp only [Scale.R.val_sub]
 ring
lemma pole_inv (f:HX.Hom X Y) (hi:f.Bijective) (k:t.Speed:=t.fast):
   eq30 (t.h.v) (b.pole a (f.inv hi) k) (a.pole b f k + b.vol k - a.vol k):=by
 exact inv30 (a.pole_inverse b f (f.inv hi) (by apply Hom.ext;intro;simp) (by apply Hom.ext;intro;simp) k)
private def switch (X Y Z R:C.Obj):
   HX.Hom (HX.Obj.prod (HX.Obj.prod X Y) (HX.Obj.prod Z R)) (HX.Obj.prod (HX.Obj.prod X Z) (HX.Obj.prod Y R)):=
 ((Hom.fst ..).prod (Hom.fst ..)).pair ((Hom.snd ..).prod (Hom.snd ..))
omit [C.Compact] in
private lemma arrow_switch:
   (Curve.Bundle.prod (Curve.Bundle.prod a b) (Curve.Bundle.prod c e)).Arrow (Curve.Bundle.prod (Curve.Bundle.prod a c) (Curve.Bundle.prod b e))
     (switch X Y Z R) (fun _=>switch ..):=
 ((a.arrow_fst b).prod (c.arrow_fst e)).pair ((a.arrow_snd b).prod (c.arrow_snd e))
set_option maxHeartbeats 950000 in
lemma pole_prod (f:HX.Hom X Y) (g:HX.Hom Z R) (k:t.Speed:=t.fast):
   eq30 (t.h.v) ((Curve.Bundle.prod a c).pole (Curve.Bundle.prod b e) (f.prod g) k) (a.pole b f k + c.pole e g k):=by
 have h:=(arrow_switch a b c e).d_image (arrow_switch a c b e)
   (by apply Hom.ext;intro;simp [switch,El.ext_iff]) (f.graph.prod g.graph) k
 have eh:(switch ..).image (f.graph.prod g.graph)=(f.prod g).graph:=by
   apply Sub.ext;intro
   simp [switch,Hom.mem_image,El.exists_pair,El.ext_iff]
 rw [eh] at h
 unfold pole
 exact combine30 (a.vol_prod c k) (AlmostEq.trans h
   ((Curve.Bundle.prod a b).d_prod (Curve.Bundle.prod c e) f.graph g.graph k))
lemma pole_comp (f:HX.Hom X Y) (g:HX.Hom Y Z) (k:t.Speed:=t.fast):
   leQ30 (t.h.v) (a.pole c (g.comp f) k) (a.pole b f k + b.pole c g k):=by
 have h:=(Curve.Bundle.prod a b).push_d (Curve.Bundle.prod a c) ((Hom.id X).prod g) f.graph k
 have he:f.graph ⊓ ((Hom.id X).prod g).ker=⊥:=by
   apply Sub.ext;intro x
   by_cases hx:x.fst=0
   · by_cases hy:x.snd=0
     · simp [El.ext_iff,hx,hy]
     · simp [El.ext_iff,hx,hy,Ne.symm hy]
   · simp [El.ext_iff,hx]
 rw [← Hom.graph_comp_eq_image,he,d_bot _ k] at h
 have eq:=a.pole_prod a b c (Hom.id X) g k
 have zero:=a.pole_id k
 unfold pole at h eq zero ⊢
 exact fuse30 h eq zero
lemma pole_after_arrow {a:W.Bundle X X'} {b:W.Bundle Y Y'} {f f'}
   (hf:a.Arrow b f f') (g:HX.Hom Y Z) (k:t.Speed:=t.fast):
   leQ30 (t.h.v) (a.pole c (g.comp f) k) (b.pole c g k):=by
 exact al_after30 (a.pole_comp b c f g k) (hf.pole k)
lemma pole_before_arrow {b:W.Bundle Y Y'} {c:W.Bundle Z Z'} {g g'}
   (hg:b.Arrow c g g') (f:HX.Hom X Y) (k:t.Speed:=t.fast):
   leQ30 (t.h.v) (a.pole c (g.comp f) k) (a.pole b f k):=by
 exact al_before30 (a.pole_comp b c f g k) (hg.pole k)
lemma pole_pair (f:HX.Hom X Y) (g:HX.Hom X Z) (k:t.Speed:=t.fast):
   leQ30 (t.h.v) (a.pole (Curve.Bundle.prod b c) (f.pair g) k) (a.pole b f k + a.pole c g k):=by
 have e:f.pair g=(f.prod g).comp ((Hom.id X).pair (Hom.id X)):=by apply Hom.ext;intro;simp [El.ext_iff]
 rw [e]
 exact AlmostLE.trans ((Curve.Bundle.prod b c).pole_after_arrow (a.arrow_id.pair a.arrow_id) (f.prod g) k)
   (AlmostEq.le (a.pole_prod b a c f g k))
lemma pole_copair (f:HX.Hom X Z) (g:HX.Hom Y Z) (k:t.Speed:=t.fast):
   leQ30 (t.h.v) ((Curve.Bundle.prod a b).pole c (f.copair g) k) (a.pole c f k + b.pole c g k):=by
 have e:f.copair g=(Hom.plus _).comp (f.prod g):=by apply Hom.ext;intro;simp
 rw [e]
 exact AlmostLE.trans ((Curve.Bundle.prod a b).pole_before_arrow c.arrow_plus (f.prod g) k)
   (AlmostEq.le (a.pole_prod c b c f g k))
lemma pole_add (f g:HX.Hom X Y) (k:t.Speed:=t.fast):
   leQ30 (t.h.v) (a.pole b (f+g) k) (a.pole b f k + a.pole b g k):=by
 change leQ30 (t.h.v) (a.pole b ((Hom.plus Y).comp (f.pair g)) k) (_)
 exact AlmostLE.trans (a.pole_before_arrow b.arrow_plus (f.pair g) k) (a.pole_pair b b f g k)
lemma pole_neg (f:HX.Hom X Y) (k:t.Speed:=t.fast):
   eq30 (t.h.v) (a.pole b (-f) k) (a.pole b f k):=by
 have aux (f:HX.Hom X Y):leQ30 (t.h.v) (a.pole b (-f) k) (a.pole b f k):=by
   rw [show -f=(-Hom.id Y).comp f by apply Hom.ext;intro;simp]
   exact a.pole_before_arrow b.arrow_id.neg f k
 have h:=aux (-f)
 rw [neg_neg] at h
 exact AlmostLE.antisymm (aux f) h
lemma pole_sub (f g:HX.Hom X Y) (k:t.Speed:=t.fast):
   leQ30 (t.h.v) (a.pole b (f-g) k) (a.pole b f k + a.pole b g k):=by
 rw [sub_eq_add_neg]
 exact AlmostLE.trans (a.pole_add b f (-g) k) ((AlmostLE.refl (a.pole b f k).val).add (AlmostEq.le (a.pole_neg b g k)))
end Curve.Bundle
end Square
namespace HX.Sizes
open Square.Curve.Bundle
end HX.Sizes
end
end
-- Unit OAI.NumberTheory.RankCircuits.Square.WC.Shrink
section
noncomputable section
namespace Square
open NSA Growth HX HX.Obj
open scoped HX.Sizes
namespace Curve.Bundle
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {κH:HX.Sig G} {H:HX G κH} {t:Roof G} {W:Curve C H t}
 {X Y Z R:C.Obj} {X' Y' Z' R':HPrime→H.Obj} {p:HPrime}
 {a:W.Bundle X X'} {b:W.Bundle Y Y'} {c:W.Bundle Z Z'} {e:W.Bundle R R'}
variable {X₀ Y₀:HPrime→H.Obj}
 {a₀:W.Bundle X X₀} {b₀:W.Bundle Y Y₀}
 {i:∀ p,HX.Hom (X₀ p) (X' p)} {j:∀ p,HX.Hom (Y₀ p) (Y' p)}
 {s:Scale}
def wear (a:W.Bundle X X') (i:∀ p,HX.Hom (X₀ p) (X' p)) (U:X.Sub) (p:HPrime):G.R:=
 (a.red p U).leak (i p).range
def fee (a:W.Bundle X X') (i:∀ p,HX.Hom (X₀ p) (X' p)) (U:X.Sub):G.R:=
 Scale.sumOn t.pays (a.wear i U)
set_option synthInstance.maxSize 2048 in
lemma legal_wear:Legal (@wear G _ C _ H t W):=by
 refine legal_fun fun _ _ p0=>plot_fun fun _ r1 _ p1=>plot_fun fun _ r2 _ p2=>plot_fun fun _ r3 _ p3=>plot_fun fun _ r4 _ p4=>plot_fun fun _ r5 _ p5=>plot_fun fun _ r6 _ p6=>?_
 have x:=((((((p0.r3 r1).r3 r2).r3 r3).r3 r4).r3 r5).r3 r6)
 have y:=(((((p1.r3 r2).r3 r3).r3 r4).r3 r5).r3 r6)
 have z:=((((p2.r3 r3).r3 r4).r3 r5).r3 r6)
 have a:=(((p3.r3 r4).r3 r5).r3 r6)
 have i:=((p4.r3 r5).r3 r6)
 have j:=(p5.r3 r6)
 have p:=p6
 have r:=((((legal_red.map x).app y).app a).app p).app j
 have v:=((Hom.legal_range.map (z.app p)).app (y.app p)).app (i.app p)
 exact ((Sub.legal_leak.map (y.app p)).app r).app v
set_option synthInstance.maxSize 2048 in
lemma legal_fee:Legal (@fee G _ C _ H t W):=by
 refine legal_fun fun _ _ p0=>plot_fun fun _ r1 _ p1=>plot_fun fun _ r2 _ p2=>plot_fun fun _ r3 _ p3=>plot_fun fun _ r4 _ p4=>plot_fun fun _ r5 _ p5=>?_
 have x:=(((((p0.r3 r1).r3 r2).r3 r3).r3 r4).r3 r5)
 have y:=((((p1.r3 r2).r3 r3).r3 r4).r3 r5)
 have z:=(((p2.r3 r3).r3 r4).r3 r5)
 have a:=((p3.r3 r4).r3 r5)
 have i:=(p4.r3 r5)
 have j:=p5
 exact sumPlot30 (s:=t.pays) (((((legal_wear.map x).app y).app z).app a).app i |>.app j)
set_option synthInstance.maxSize 2048 in
structure Shrink (a:W.Bundle X X') (a₀:W.Bundle X X₀) (i:∀ p,HX.Hom (X₀ p) (X' p))
   (s:Scale:=t.r):Prop where
 le:@LE.le Scale _ s t.r
 legal_i:Legal i
 spec {p:HPrime}:p ∈ t.pays→a₀.Spec a p (Hom.id X) (i p)
 pole_zero:eq30 (s.v) (a₀.pole a (Hom.id X)) (0)
 volume:eq30 (s.v) (a₀.vol) (a.vol - a.fee i ⊤)
set_option synthInstance.maxSize 2048 in
lemma legal_wear_p (a:W.Bundle X X') (hx:Legal X₀) (hi:Legal i) (U:X.Sub):
   Legal (a.wear i U):=by
 have hx':Legal X':=a.legal_hot
 exact (((((legal_wear.app (legal_all X)).app hx').app hx).app (legal_all a)).app hi).app (legal_all U)
lemma wear_nonneg (a:W.Bundle X X') (i:∀ p,HX.Hom (X₀ p) (X' p)) (U:X.Sub) (p:HPrime):
   0≤a.wear i U p:=Sub.leak_nonneg ..
lemma fee_nonneg (a:W.Bundle X X') (hx:Legal X₀) (hi:Legal i) (U:X.Sub):
   0≤a.fee i U:=
 Scale.sumOn_nonneg t.pays (a.legal_wear_p hx hi U) (fun _ _=>wear_nonneg ..)
lemma wear_top [W.Sound] (a:W.Bundle X X') (i:∀ p,HX.Hom (X₀ p) (X' p)) (hp:p ∈ t.primes):
   a.wear i ⊤ p=(X' p).dim - (i p).range.dim:=by
 simp [wear,a.red_top hp]
lemma fee_vanish (a:W.Bundle X X') (hx:Legal X₀) (hi:Legal i) (U:X.Sub)
   (h:∀ p ∈ t.pays,a.red p U≤(i p).range):a.fee i U=0:=by
 symm
 have := Scale.count_slim G t.pays
 rw [← reval_zero (HMeasure.count t.pays)]
 refine Scale.sumOn_congr t.pays ?_ (a.legal_wear_p hx hi U) ?_
 · exact legal_fun fun _ _ _=>(legal_all _).plot
 · exact fun p hp=>(Sub.leak_eq_zero.mpr (h p hp)).symm
lemma fee_id (a:W.Bundle X X') (U:X.Sub):a.fee (fun p=>Hom.id (X' p)) U=0:=by
 have h:Legal X':=a.legal_hot
 refine a.fee_vanish h ?_ U ?_
 · exact legal_fun fun _ _ u=>Hom.legal_id.map (h.map u)
 · intro p hp s x _
   simp [Hom.mem_range]
lemma range_prod_eq (f:HX.Hom X Y) (g:HX.Hom Z R):
   (f.prod g).range=f.range.prod g.range:=by
 apply Sub.ext
 intro x
 simp [Hom.mem_range,El.exists_pair,El.ext_iff]
lemma wear_prod [W.Sound] (a:W.Bundle X X') (b:W.Bundle Y Y')
   (i:∀ p,HX.Hom (X₀ p) (X' p)) (j:∀ p,HX.Hom (Y₀ p) (Y' p))
   (U:X.Sub) (V:Y.Sub) (hp:p ∈ t.primes):
   (Curve.Bundle.prod a b).wear (fun p=>(i p).prod (j p)) (U.prod V) p =
     a.wear i U p + b.wear j V p:=by
 simp [wear,range_prod_eq,a.red_prod b hp,Sub.leak_prod]
lemma fee_prod [W.Sound] (a:W.Bundle X X') (b:W.Bundle Y Y')
   (hx:Legal X₀) (hy:Legal Y₀) (hi:Legal i) (hj:Legal j)
   (U:X.Sub) (V:Y.Sub):
   (Curve.Bundle.prod a b).fee (fun p=>(i p).prod (j p)) (U.prod V) =
     a.fee i U + b.fee j V:=by
 have ha:Legal X':=a.legal_hot
 have hb:Legal Y':=b.legal_hot
 unfold fee
 rw [← Scale.sumOn_add t.pays (a.legal_wear_p hx hi U) (b.legal_wear_p hy hj V)]
 refine Scale.sumOn_congr t.pays ?_ (add30 (a.legal_wear_p hx hi U) (b.legal_wear_p hy hj V))
   (fun p hp=>a.wear_prod b i j U V (t.only hp))
 exact (Curve.Bundle.prod a b).legal_wear_p (prodObj30 hx hy) (prodHom30 hx ha hy hb hi hj) (U.prod V)
namespace Shrink
set_option maxHeartbeats 1100000 in
lemma mono (h:a.Shrink a₀ i s) {s':Scale} (hs:s'≤s):
   a.Shrink a₀ i s':=
 ⟨hs.trans h.le,h.legal_i,h.spec,downEq30 h.pole_zero hs,downEq30 h.volume hs⟩
set_option synthInstance.maxSize 2048 in
lemma legal_wear_p (h:a.Shrink a₀ i s) (U:X.Sub):Legal (a.wear i U):=
 a.legal_wear_p a₀.legal_hot h.legal_i U
variable [C.Compact] [W.Graded]
set_option maxHeartbeats 1100000 in
lemma refl (a:W.Bundle X X'):
   a.Shrink a (fun _=>Hom.id _) where
 le:=le_rfl
 legal_i:=by
   have:Legal X':=a.legal_hot
   exact legal_fun fun _ _ u=>Hom.legal_id.map (this.map u)
 spec hp:=a.spec_id (t.only hp)
 pole_zero:=downEq30 (a.pole_id t.fast) t.gaps.2.1.le
 volume:=by rw [fee_id,Scale.R.val_zero,sub_zero];exact AlmostEq.refl _
set_option maxHeartbeats 1100000 in
lemma prod (h:a.Shrink a₀ i s) (k:b.Shrink b₀ j s):
   (Curve.Bundle.prod a b).Shrink (Curve.Bundle.prod a₀ b₀) (fun p=>(i p).prod (j p)) s:=by
 have eid:(Hom.id X).prod (Hom.id Y)=Hom.id _:=by apply Hom.ext;intro ξ;apply El.ext <;> simp
 refine ⟨h.le,?_,fun hp=>by rw [← eid];exact (h.spec hp).prod (k.spec hp),?_,?_⟩
 · have hx:Legal X₀:=a₀.legal_hot
   have hy:Legal Y₀:=b₀.legal_hot
   have ha:Legal X':=a.legal_hot
   have hb:Legal Y':=b.legal_hot
   have hi:Legal i:=h.legal_i
   have hj:Legal j:=k.legal_i
   exact prodHom30 hx ha hy hb hi hj
 · rw [← eid]
   have p:=downEq30 (a₀.pole_prod a b₀ b (Hom.id X) (Hom.id Y)) (h.le.trans t.gaps.2.1.le)
   simpa only [add_zero] using! p.trans (AlmostEq.add h.pole_zero k.pole_zero)
 · have etop:(⊤:X.Sub).prod (⊤:Y.Sub)=⊤:=by apply Sub.ext;intro;simp
   rw [← etop,a.fee_prod b a₀.legal_hot b₀.legal_hot h.legal_i k.legal_i]
   have l:=h.le.trans t.gaps.2.1.le
   have v:=(downEq30 (a₀.vol_prod b₀) l).trans (AlmostEq.add h.volume k.volume)
   rw [sub_add_sub_comm] at v
   exact v.trans ((downEq30 (a.vol_prod b) l).symm.sub (.refl _))
variable (h:a.Shrink a₀ i s)
include h
omit [C.Compact] in
lemma fee_le_rebate (U:X.Sub):
   a.fee i U≤a₀.rebate a (Hom.id X) U ⊥:=by
 unfold fee rebate
 refine Scale.sumOn_mono t.pays (h.legal_wear_p U) (a₀.legal_refund_p a (Hom.id X) U ⊥) ?_
 intro p hp
 rw [(h.spec hp).refund_eq,Hom.id_pass,sup_bot_eq,a.red_bot (t.only hp),Hom.pass_bot]
 exact Sub.leak_anti_right _ ((i p).image_le_range _)
omit [C.Compact] in
lemma fee_top_sub (U:X.Sub):
   a.fee i ⊤ - a.fee i U=a₀.rebate a (Hom.id X) ⊤ U:=by
 unfold fee rebate
 rw [← Scale.sumOn_sub t.pays (h.legal_wear_p ⊤) (h.legal_wear_p U)]
 refine Scale.sumOn_congr t.pays ?_ (a₀.legal_refund_p a (Hom.id X) ⊤ U) ?_
 · have h₁:Legal (a.wear i ⊤):=h.legal_wear_p ⊤
   have h₂:Legal (a.wear i U):=h.legal_wear_p U
   exact sub30 h₁ h₂
 · intro p hp
   rw [a.wear_top _ (t.only hp),wear,Sub.leak_eq,
     (h.spec hp).refund_eq_pass,Hom.id_pass,top_sup_eq,a.red_top (t.only hp),
     a₀.red_top (t.only hp),Hom.pass,Hom.image_top,sup_comm,Sub.dim_top]
   abel
lemma mod_degree (U:X.Sub):
   t.r.Mod (a₀.d U)↔t.r.Mod (a.d U):=by
 have low:=a₀.grade a (Hom.id X) ⊤ U
 have high:=a₀.grade a (Hom.id X) U ⊥
 rw [Hom.id_stop,top_inf_eq,Hom.id_pass,top_sup_eq,d_top _ _,d_top _ _] at low
 rw [Hom.id_stop,inf_bot_eq,Hom.id_pass,sup_bot_eq,d_bot _ _,d_bot _ _] at high
 exact degreeMod30 t.gaps.2.1.le (zeroMod30 h.pole_zero h.le) (a₀.mod_vol t.fast) (a.mod_vol t.fast) low high
set_option maxHeartbeats 1100000 in
lemma degree {U:X.Sub} (u:t.r.Mod (a.d U)):
   eq30 (s.v) (a₀.d U) (a.d U - a.fee i U):=by
 have pp:t.r.Mod (a₀.pole a (Hom.id X)):=zeroMod30 h.pole_zero h.le
 have low:=a₀.grade_rebate a (Hom.id X) ⊤ U (a₀.mod_vol t.fast) u pp
 have high:=a₀.grade_rebate a (Hom.id X) U ⊥ ((h.mod_degree _).mpr u)
   (by rw [a.d_bot,Scale.R.val_zero];exact t.r.mod_zero) pp
 rw [Hom.id_stop,top_inf_eq,Hom.id_pass,top_sup_eq,d_top _ _,d_top _ _] at low
 rw [Hom.id_stop,inf_bot_eq,Hom.id_pass,sup_bot_eq,d_bot _ _,d_bot _ _] at high
 exact degree30 h.le h.pole_zero h.volume low high (congrArg Scale.R.val (h.fee_top_sub U))
   (Scale.R.val_le.mpr (h.fee_le_rebate U))
end Shrink
section
variable [C.Compact] [W.Graded]
omit [C.Compact] in
lemma rebate_top (hi:Legal i) (hs:∀ {p},p ∈ t.pays→a₀.Spec a p (Hom.id X) (i p)):
   a₀.rebate a (Hom.id X) ⊤ ⊥=a.fee i ⊤:=by
 unfold rebate fee
 refine Scale.sumOn_congr t.pays (a₀.legal_refund_p a _ _ _) (a.legal_wear_p a₀.legal_hot hi ⊤) ?_
 intro p hp
 rw [(hs hp).refund_eq,wear,Hom.id_pass,sup_bot_eq,
   a.red_bot (t.only hp),Hom.pass_bot,a₀.red_top (t.only hp),Hom.image_top]
set_option maxHeartbeats 1100000 in
lemma Shrink.of_le (he:s≤t.r) (hi:Legal i)
   (hs:∀ {p},p ∈ t.pays→a₀.Spec a p (Hom.id X) (i p))
   (pole:eq30 (s.v) (a₀.pole a (Hom.id X)) (0))
   (vol:leQ30 (s.v) (a.vol) (a₀.vol + a.fee i ⊤)):
   a.Shrink a₀ i s:=by
 refine ⟨he,hi,hs,pole,?_⟩
 have v:=a₀.grade_rebate a (Hom.id X) ⊤ ⊥ (a₀.mod_vol t.fast) (by rw [a.d_bot,Scale.R.val_zero];exact t.r.mod_zero) (zeroMod30 pole he)
 rw [Hom.id_stop,inf_bot_eq,Hom.id_pass,sup_bot_eq,d_top _ _,d_top _ _,
   d_bot _ _,d_bot _ _,rebate_top hi hs] at v
 exact vol30 he pole v vol
lemma Arrow.volume_gap (h:a₀.Arrow a (Hom.id X) i) (k:t.Speed:=t.fast):
   leQ30 (t.h.v) (a.vol k - a₀.vol k) (a.mark ⊤ - a₀.mark ⊤):=by
 obtain ⟨U,hu⟩:=a.best ⊤ k
 obtain ⟨V,hv⟩:=a₀.best ⊥ k
 have up:=Graded.grade_mark h ⊤ U (a₀.mark_top.mono t.gaps.2.1.le) hu.affordable
 have lo:=Graded.grade_mark h V ⊥ hv.affordable (by rw [mark_bot];exact t.h.mod_zero)
 rw [Hom.id_stop,top_inf_eq,Hom.id_pass,top_sup_eq] at up
 rw [Hom.id_stop,inf_bot_eq,Hom.id_pass,sup_bot_eq,mark_bot,mark_bot] at lo
 unfold vol d
 rw [hu.clip,hv.clip]
 exact gap30 up lo (a₀.rebate_nonneg a (Hom.id X) ⊤ U)
   (a₀.rebate_nonneg a (Hom.id X) V ⊥) (a₀.le_clip ⊤ U k) (a.le_clip ⊥ V k)
lemma Arrow.shrink (h:a₀.Arrow a (Hom.id X) i) (hi:Legal i)
   (m:leQ30 (t.r.v) (a.mark ⊤) (a₀.mark ⊤ + a.fee i ⊤)):
   a.Shrink a₀ i:=
 .of_le le_rfl hi (fun hp=>h.spec (t.only hp)) (downEq30 (h.pole t.fast) t.gaps.2.1.le)
   (by
     apply shift30 ((bounds30 (h.volume_gap t.fast) t.gaps.2.1.le).add m)
     exact le_of_eq (by ring))
end
end Curve.Bundle
end Square
end
end
-- Unit OAI.NumberTheory.RankCircuits.Square.Modify.PortalProd
section
noncomputable section
namespace Square
open NSA Growth HX HX.Obj
namespace Portal
variable {G:Scale} {κH:HX.Sig G} {H:HX G κH} {X Y Z X' Y' Z':H.Obj}
 {s:Obs G}
section
variable (P:Portal X X') (Q:Portal Y Y')
abbrev prod:Portal (HX.Obj.prod X Y) (HX.Obj.prod X' Y'):=
 ⟨HX.Obj.prod P.src Q.src,P.i.prod Q.i,P.j.prod Q.j⟩
set_option synthInstance.maxSize 2048 in
lemma legal_prod:Legal (@prod G _ H):=by
 refine legal_fun fun _ _ x=>plot_fun fun _ r _ y=>plot_fun fun _ s _ u=>
   plot_fun fun _ t _ v=>plot_fun fun _ w _ p=>plot_fun fun _ z _ q=>?_
 have a:=((((x.r3 r).r3 s).r3 t).r3 w).r3 z
 have b:=(((y.r3 s).r3 t).r3 w).r3 z
 have c:=((u.r3 t).r3 w).r3 z
 have e:=(v.r3 w).r3 z
 have h:=p.r3 z
 have f:=((legal_src.map a).app c).app h
 have g:=((legal_src.map b).app e).app q
 have i:=((((Hom.legal_prod.map f).app a).app g).app b).app (((legal_i.map a).app c).app h)
 have j:=((((Hom.legal_prod.map f).app c).app g).app e).app (((legal_j.map a).app c).app h)
 have o:=((legal_mk.map ((Obj.legal_prod.map a).app b)).app
   ((Obj.legal_prod.map c).app e)).app ((Obj.legal_prod.map f).app g)
 exact (o.app (i.app (((legal_i.map b).app e).app q))).app
   (j.app (((legal_j.map b).app e).app q))
lemma sees_prod {x:(HX.Obj.prod X Y).El s} {x':(HX.Obj.prod X' Y').El s}:
   (P.prod Q).Sees x x'↔P.Sees x.fst x'.fst∧Q.Sees x.snd x'.snd:=by
 simp [Sees,prod,El.exists_pair,El.ext_iff]
 aesop
lemma maps_fst:(P.prod Q).Maps P (Hom.fst ..) (Hom.fst ..):=by
 intro x x' h
 simpa using ((sees_prod ..).mp h).1
lemma maps_snd:(P.prod Q).Maps Q (Hom.snd ..) (Hom.snd ..):=by
 intro x x' h
 simpa using ((sees_prod ..).mp h).2
lemma maps_inl:P.Maps (P.prod Q) (Hom.inl ..) (Hom.inl ..):=by
 intro x x' h
 simp [sees_prod,h,Q.zero]
lemma maps_inr:Q.Maps (P.prod Q) (Hom.inr ..) (Hom.inr ..):=by
 intro x x' h
 simp [sees_prod,h,P.zero]
lemma lattice_prod:
   (P.prod Q).lattice=P.lattice.prod Q.lattice:=
 Curve.Bundle.range_prod_eq _ _
lemma ker_prod (f:HX.Hom X X') (g:HX.Hom Y Y'):
   (f.prod g).ker=f.ker.prod g.ker:=by
 apply Sub.ext;intro x;simp [El.ext_iff]
variable {P Q} [H.Rolls] {B:G.R}
lemma rollIm_prod (B:G.R):
   (HX.Obj.prod X Y).rollIm B=(X.rollIm B).prod (Y.rollIm B):=by
 apply Sub.ext;intro x;simp [HX.Obj.mem_rollIm,El.exists_pair,El.ext_iff]
lemma Valid.prod (hp:P.Valid B) (hq:Q.Valid B):
   (P.prod Q).Valid B where
 injective:=by
   rw [← Hom.ker_eq_bot_iff]
   simp only [Portal.prod,ker_prod,hp.injective.ker,hq.injective.ker]
   apply Sub.ext;intro x;simp [El.ext_iff]
 suffix_le:=by
   rw [lattice_prod,rollIm_prod]
   intro s x hx
   obtain ⟨e,f⟩:=Sub.mem_prod.mp hx
   exact Sub.mem_prod.mpr ⟨hp.suffix_le e,hq.suffix_le f⟩
 surjective:=by
   rw [← Hom.range_eq_top_iff]
   simp only [Portal.prod,Curve.Bundle.range_prod_eq,
     hp.surjective.range,hq.surjective.range]
   apply Sub.ext;intro x;simp
 ker:=by simp only [Portal.prod,ker_prod,hp.ker,hq.ker,rollIm_prod]
end
variable {I:NSA.Obj.{0}} [G.Small I]
 {A A':I→H.Obj} (P:∀ i,Portal (A i) (A' i))
abbrev pi:Portal (HX.Obj.pi (fun i=>A i)) (HX.Obj.pi (fun i=>A' i)):=
 ⟨HX.Obj.pi (fun i=>(P i).src),Hom.block (fun i=>(P i).i),Hom.block (fun i=>(P i).j)⟩
set_option synthInstance.maxSize 2048 in
lemma legal_pi:Legal (@pi G _ H):=by
 refine legal_fun fun _ _ l=>plot_fun fun _ r _ e=>plot_fun fun _ s _ a=>
   plot_fun fun _ t _ b=>plot_fun fun _ w P p=>?_
 have i:=(((l.r3 r).r3 s).r3 t).r3 w
 have k:=((e.r3 s).r3 t).r3 w
 have u:=(a.r3 t).r3 w
 have v:=b.r3 w
 have f:Plot (fun j n=>(P j n).src):=by
   refine plot_fun fun _ m _ c=>?_
   exact ((legal_src.map ((u.r3 m).app c)).app ((v.r3 m).app c)).app ((p.r3 m).app c)
 have m:=((HX.Obj.legal_pi (C:=H)).map i).app k
 have h:=((legal_mk.map (m.app u)).app (m.app v)).app (m.app f)
 have d:=(((Hom.legal_block (C:=H)).map i).app k).app f
 refine (h.app ((d.app u).app ?_)).app ((d.app v).app ?_)
 · refine plot_fun fun _ m _ c=>?_
   exact ((legal_i.map ((u.r3 m).app c)).app ((v.r3 m).app c)).app ((p.r3 m).app c)
 · refine plot_fun fun _ m _ c=>?_
   exact ((legal_j.map ((u.r3 m).app c)).app ((v.r3 m).app c)).app ((p.r3 m).app c)
private lemma family30 (a:Legal A) (b:Legal A') (p:Legal P):
   Legal (fun i=>(P i).src)∧Legal (fun i=>(P i).i)∧Legal (fun i=>(P i).j):=
 ⟨legal_fun fun _ _ c=>((legal_src.map (a.map c)).app (b.map c)).app (p.map c),
   legal_fun fun _ _ c=>((legal_i.map (a.map c)).app (b.map c)).app (p.map c),
   legal_fun fun _ _ c=>((legal_j.map (a.map c)).app (b.map c)).app (p.map c)⟩
lemma maps_eval (i:I)
   (hA:Legal A:=by first | assumption | exact legal_fun fun _ _ _=>(legal_all _).plot) (hA':Legal A':=by first | assumption | exact legal_fun fun _ _ _=>(legal_all _).plot) (hP:Legal P:=by first | assumption | exact legal_fun fun _ _ _=>(legal_all _).plot):
   (pi P).Maps (P i) (Hom.eval A i) (Hom.eval A' i):=by
 rintro _ _ ⟨z,rfl,rfl⟩
 obtain ⟨o,u,v⟩:=family30 P hA hA' hP
 exact ⟨z.eval i,by simp (disch:=assumption) [pi]⟩
lemma maps_single (i:I)
   (hA:Legal A:=by first | assumption | exact legal_fun fun _ _ _=>(legal_all _).plot) (hA':Legal A':=by first | assumption | exact legal_fun fun _ _ _=>(legal_all _).plot) (hP:Legal P:=by first | assumption | exact legal_fun fun _ _ _=>(legal_all _).plot):
   (P i).Maps (pi P) (Hom.single A i) (Hom.single A' i):=by
 rintro _ _ ⟨z,rfl,rfl⟩
 obtain ⟨o,u,v⟩:=family30 P hA hA' hP
 exact ⟨Hom.single (fun i=>(P i).src) i z,by simp (disch:=assumption) [pi]⟩
lemma lattice_pi
   (hA:Legal A:=by first | assumption | exact legal_fun fun _ _ _=>(legal_all _).plot) (hA':Legal A':=by first | assumption | exact legal_fun fun _ _ _=>(legal_all _).plot) (hP:Legal P:=by first | assumption | exact legal_fun fun _ _ _=>(legal_all _).plot):
   (pi P).lattice=Sub.pi (fun i=>(P i).lattice):=by
 obtain ⟨o,u,v⟩:=family30 P hA hA' hP
 exact Hom.range_block o hA u
lemma valid_pi [H.Rolls] {B:G.R} (h:∀ i,(P i).Valid B)
   (hA:Legal A:=by first | assumption | exact legal_fun fun _ _ _=>(legal_all _).plot) (hA':Legal A':=by first | assumption | exact legal_fun fun _ _ _=>(legal_all _).plot) (hP:Legal P:=by first | assumption | exact legal_fun fun _ _ _=>(legal_all _).plot):
   (pi P).Valid B where
 injective:=by
   rw [← Hom.ker_eq_bot_iff]
   obtain ⟨o,u,v⟩:=family30 P hA hA' hP
   simp (disch:=assumption) [pi,Hom.ker_block,(h _).injective.ker]
 suffix_le:=by
   rw [lattice_pi P hA hA' hP,rollIm_pi hA]
   exact Sub.pi_mono (fun i=>(h i).suffix_le) hA (legal_fun fun _ _ c=>
     ((legal_lattice.map (hA.map c)).app (hA'.map c)).app (hP.map c))
 surjective:=by
   rw [← Hom.range_eq_top_iff]
   obtain ⟨o,u,v⟩:=family30 P hA hA' hP
   simp (disch:=assumption) [pi,Hom.range_block,(h _).surjective.range]
 ker:=by
   obtain ⟨o,u,v⟩:=family30 P hA hA' hP
   simp (disch:=assumption) [pi,Hom.ker_block,(h _).ker,rollIm_pi]
end Portal
end Square
end
end
-- Unit OAI.NumberTheory.RankCircuits.Square.WC.Free
section
noncomputable section
namespace Square
open NSA Growth HX HX.Obj
namespace Curve
set_option synthInstance.maxSize 2048 in
class IsFree {G:Scale} {κC:HX.Sig G} {C:HX G κC} {κH:HX.Sig G} {H:HX G κH} [H.Rolls] {t:Roof G}
   (W:Curve C H t):Prop where
 free_red {X X'} (a:W.Bundle X X') {p}:p ∈ t.primes→
   ∀ U,(a.red p U).Free (G.res t.bar) U.dim
end Curve
namespace Curve.Bundle
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {κH:HX.Sig G} {H:HX G κH} {t:Roof G} {W:Curve C H t}
 {X Y Z R:C.Obj} {X' Y' Z' R':HPrime→H.Obj} {p:HPrime}
 {a:W.Bundle X X'} {b:W.Bundle Y Y'} {c:W.Bundle Z Z'} {e:W.Bundle R R'}
export IsFree (free_red)
variable [H.Rolls] [W.Sound] [W.IsFree]
lemma free (a:W.Bundle X X') (hp:p ∈ t.primes):
   (X' p).Free (G.res t.bar) X.dim:=by
 simpa [a.red_top hp] using a.free_red hp ⊤
end Curve.Bundle
end Square
end
end
-- Unit OAI.NumberTheory.RankCircuits.Square.Modify.Defs
section
noncomputable section
namespace Square
open NSA Growth HX HX.Obj
abbrev Roof.double {G:Scale} (t:Roof G):Roof G:=
 { t with
   bar:=2 * t.bar
   bar_bounds:=by
     rw [two_mul]
     exact ⟨add_pos t.bar_bounds.1 t.bar_bounds.1,t.bar_bounds.2.add t.bar_bounds.2⟩ }
lemma Roof.res_double {G:Scale} (t:Roof G):
   G.res t.double.bar=2 * G.res t.bar:=by
 change G.res (2 * t.bar)=_
 have u:=t.bar_bounds.2.mono (t.gaps.2.1.le.trans t.gaps.2.2.le)
 rw [two_mul,two_mul,Scale.res_add u u]
namespace Curve
open Bundle
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {κH:HX.Sig G} {H:HX G κH} [H.Rolls] {t:Roof G} {W:Curve C H t.double}
 {X Y Z:C.Obj} {X' Y' Z':HPrime→H.Obj} {p:HPrime}
set_option synthInstance.maxSize 2048 in
structure Cover (W:Curve C H t.double) (X:C.Obj) (X':HPrime→H.Obj) where
 hot:HPrime→H.Obj
 root:W.Bundle X hot
 way:∀ p,Portal (hot p) (X' p)
 legal_out:Legal X'
 legal_way':Legal way
 valid {p:HPrime}:p ∈ t.primes→(way p).Valid (G.res t.bar)
namespace Cover
abbrev space (W:Curve C H t.double):=
 (lawSpace (HPrime→H.Obj)).prod
   (W.space.prod ((lawSpace HPrime).hom (Portal.space H)))
set_option synthInstance.maxSize 2048 in
instance:Law (Cover W X X') (space W):=
 Law.pull (β:=Σ h,W.Bundle X h × (∀ p,Portal (h p) (X' p))) (fun a=>⟨a.hot,a.root,a.way⟩)
set_option synthInstance.maxSize 2048 in
instance:AllLegal (Cover W X X'):=
 ⟨fun a I=>⟨a.root.legal_hot I,legal_all a.root I,a.legal_way' I⟩⟩
set_option synthInstance.maxSize 2048 in
lemma legal_mk:Legal (@mk G _ C _ H _ t W):=by
 refine legal_fun fun SI0 oI0 hI0=>?_
 refine plot_fun fun SI1 rI1 oI1 hI1=>?_
 refine plot_fun fun SI2 rI2 oI2 hI2=>?_
 refine plot_fun fun SI3 rI3 oI3 hI3=>?_
 refine plot_fun fun SI4 rI4 oI4 hI4=>?_
 refine plot_fun fun SI5 rI5 oI5 hI5=>?_
 refine plot_fun fun SI6 rI6 oI6 hI6=>?_
 refine plot_fun fun I rI7 v hv=>?_
 exact ⟨((((hI2.r3 rI3).r3 rI4).r3 rI5).r3 rI6).r3 rI7,
   (((hI3.r3 rI4).r3 rI5).r3 rI6).r3 rI7,
   ((hI4.r3 rI5).r3 rI6).r3 rI7⟩
set_option synthInstance.maxSize 2048 in
lemma legal_hot:Legal (@hot G _ C _ H _ t W):=by
 refine legal_fun fun SI0 oI0 hI0=>?_
 refine plot_fun fun SI1 rI1 oI1 hI1=>?_
 refine plot_fun fun I rI2 P hP=>?_
 exact hP.1
set_option synthInstance.maxSize 2048 in
lemma legal_root:Legal (@root G _ C _ H _ t W):=by
 refine legal_fun fun SI0 oI0 hI0=>?_
 refine plot_fun fun SI1 rI1 oI1 hI1=>?_
 refine plot_fun fun I rI2 P hP=>?_
 exact hP.2.1
set_option synthInstance.maxSize 2048 in
lemma legal_way:Legal (@way G _ C _ H _ t W):=by
 refine legal_fun fun SI0 oI0 hI0=>?_
 refine plot_fun fun SI1 rI1 oI1 hI1=>?_
 refine plot_fun fun I rI2 P hP=>?_
 exact hP.2.2
variable (a:Cover W X X') (b:Cover W Y Y')
section
variable {G:Scale} {k:HX.Sig G} {H:HX G k}
private lemma portalPlot30 {I:Probe} {A B C D:I→HPrime→H.Obj}
   {f:∀ i p,Portal (A i p) (C i p)} {g:∀ i p,Portal (B i p) (D i p)}
   (a:Plot A) (b:Plot B) (c:Plot C) (d:Plot D) (x:Plot f) (y:Plot g):
   Plot (fun i p=>(f i p).prod (g i p)):=by
 refine plot_fun fun _ r _ p=>?_
 exact (((((Portal.legal_prod.map ((a.r3 r).app p)).app ((b.r3 r).app p)).app
   ((c.r3 r).app p)).app ((d.r3 r).app p)).app ((x.r3 r).app p)).app ((y.r3 r).app p)
private lemma legalWay30 {A B C D:HPrime→H.Obj}
   {f:∀ p,Portal (A p) (C p)} {g:∀ p,Portal (B p) (D p)}
   (a:Legal A) (b:Legal B) (c:Legal C) (d:Legal D) (x:Legal f) (y:Legal g):
   Legal (fun p=>(f p).prod (g p)):=by
 exact legal_fun fun _ _ u=>(((((Portal.legal_prod.map (a.map u)).app (b.map u)).app
   (c.map u)).app (d.map u)).app (x.map u)).app (y.map u)
end
abbrev prod:Cover W (HX.Obj.prod X Y) (fun p=>HX.Obj.prod (X' p) (Y' p)):=by
 have:Legal X':=a.legal_out
 have:Legal Y':=b.legal_out
 exact
   { hot:=fun p=>HX.Obj.prod (a.hot p) (b.hot p)
     root:=Curve.Bundle.prod a.root b.root
     way:=fun p=>(a.way p).prod (b.way p)
     legal_out:=prodObj30 a.legal_out b.legal_out
     legal_way':=legalWay30 a.root.legal_hot b.root.legal_hot a.legal_out b.legal_out a.legal_way' b.legal_way'
     valid:=fun hp=>(a.valid hp).prod (b.valid hp) }
def gainAt (U:X.Sub) (p:HPrime):=
 ((a.way p).cross (a.root.red p U)).dim - (3 * G.res t.bar / 2) * U.dim
def gain (U:X.Sub):=Scale.sumOn t.pays (a.gainAt U)
def mark' (U:X.Sub):=a.root.mark U + a.gain U
def red' (p:HPrime) (U:X.Sub):=(a.way p).send (a.root.red p U)
set_option synthInstance.maxSize 2048 in
lemma legal_prod:Legal (@prod G _ C _ H _ t W):=by
 refine legal_fun fun _ _ p0=>plot_fun fun _ r1 _ p1=>plot_fun fun _ r2 _ p2=>plot_fun fun _ r3 _ p3=>plot_fun fun _ r4 _ p4=>plot_fun fun _ r5 _ p5=>?_
 have x:=(((((p0.r3 r1).r3 r2).r3 r3).r3 r4).r3 r5)
 have y:=((((p1.r3 r2).r3 r3).r3 r4).r3 r5)
 have u:=(((p2.r3 r3).r3 r4).r3 r5)
 have v:=((p3.r3 r4).r3 r5)
 have a:=(p4.r3 r5)
 have b:=p5
 exact ⟨prodPlot30 a.1 b.1,(((((Bundle.legal_prod.map x).app y).app a.1).app b.1).app a.2.1).app b.2.1,
   portalPlot30 a.1 b.1 u v a.2.2 b.2.2⟩
set_option synthInstance.maxSize 2048 in
lemma legal_gainAt:Legal (@gainAt G _ C _ H _ t W):=by
 refine legal_fun fun _ _ p0=>plot_fun fun _ r1 _ p1=>plot_fun fun _ r2 _ p2=>plot_fun fun _ r3 _ p3=>plot_fun fun _ r4 _ p4=>?_
 have x:=((((p0.r3 r1).r3 r2).r3 r3).r3 r4)
 have y:=(((p1.r3 r2).r3 r3).r3 r4)
 have a:=((p2.r3 r3).r3 r4)
 have u:=(p3.r3 r4)
 have p:=p4
 have r:=((((Bundle.legal_red.map x).app a.1).app a.2.1).app p).app u
 have l:=(((legal_hot.map x).app y).app a).app p
 have j:=(((legal_way.map x).app y).app a).app p
 have h:=(((Portal.legal_cross.map l).app (y.app p)).app j).app r
 exact (Scale.legal_sub.map ((Sub.legal_dim.map l).app h)).app
   ((Scale.legal_mul.map (legal_all _).plot).app ((Sub.legal_dim.map x).app u))
set_option synthInstance.maxSize 2048 in
lemma legal_gain:Legal (@gain G _ C _ H _ t W):=by
 refine legal_fun fun _ _ p0=>plot_fun fun _ r1 _ p1=>plot_fun fun _ r2 _ p2=>plot_fun fun _ r3 _ p3=>?_
 have x:=(((p0.r3 r1).r3 r2).r3 r3)
 have y:=((p1.r3 r2).r3 r3)
 have a:=(p2.r3 r3)
 have u:=p3
 exact sumPlot30 (s:=t.pays) ((((legal_gainAt.map x).app y).app a).app u)
set_option synthInstance.maxSize 2048 in
lemma legal_mark':Legal (@mark' G _ C _ H _ t W):=by
 refine legal_fun fun _ _ p0=>plot_fun fun _ r1 _ p1=>plot_fun fun _ r2 _ p2=>plot_fun fun _ r3 _ p3=>?_
 have x:=(((p0.r3 r1).r3 r2).r3 r3)
 have y:=((p1.r3 r2).r3 r3)
 have a:=(p2.r3 r3)
 have u:=p3
 have m:=(((Bundle.legal_mark.map x).app a.1).app a.2.1).app u
 exact (Scale.legal_add.map m).app ((((legal_gain.map x).app y).app a).app u)
set_option synthInstance.maxSize 2048 in
lemma legal_red':Legal (@red' G _ C _ H _ t W):=by
 refine legal_fun fun _ _ p0=>plot_fun fun _ r1 _ p1=>plot_fun fun _ r2 _ p2=>plot_fun fun _ r3 _ p3=>plot_fun fun _ r4 _ p4=>?_
 have x:=((((p0.r3 r1).r3 r2).r3 r3).r3 r4)
 have y:=(((p1.r3 r2).r3 r3).r3 r4)
 have a:=((p2.r3 r3).r3 r4)
 have p:=(p3.r3 r4)
 have u:=p4
 have r:=((((Bundle.legal_red.map x).app a.1).app a.2.1).app p).app u
 have l:=(((legal_hot.map x).app y).app a).app p
 have j:=(((legal_way.map x).app y).app a).app p
 exact (((Portal.legal_send.map l).app (y.app p)).app j).app r
set_option synthInstance.maxSize 2048 in
lemma legal_gains (U:X.Sub):Legal (a.gainAt U):=by
 have:Legal X':=a.legal_out
 exact (((legal_gainAt.app (legal_all X)).app a.legal_out).app (legal_all a)).app (legal_all U)
def Passes (g:∀ p,HX.Hom (a.hot p) (b.hot p)) (f':∀ p,HX.Hom (X' p) (Y' p)):=
 ∀ p ∈ t.primes,(a.way p).Maps (b.way p) (g p) (f' p)
variable {I:NSA.Obj.{3}} {x:I→C.Obj} {y:I→HPrime→H.Obj}
 {f:∀ i,Cover W (x i) (y i)} {U:∀ i,(x i).Sub}
open NSA.Guide30
private lemma pw {p:I→HPrime} (hx:Petit x) (hy:Petit y)
 (hf:Petit f) (hp:Petit p):Petit (fun i=>(f i).way (p i)):=
 wayAt (pt3 (legal_hot (W:=W)) hx hy hf) hy (pt3 (legal_way (W:=W)) hx hy hf) hp
set_option synthInstance.maxSize 2048 in
lemma twoway_gainAt {p:I→HPrime} (hx:Petit x) (hy:Petit y)
   (hf:Petit f) (hp:Petit p) (hu:Richly U):
   TwoWay (fun i=>(f i).gainAt (U i) (p i)):=by
 have:=W.fertile
 have:=W.warm
 have l:=pt3 (legal_hot (W:=W)) hx hy hf
 have r:=pt3 (legal_root (W:=W)) hx hy hf
 have e:=pt2 l hp
 have b:=pt2 hy hp
 have c:=pw hx hy hf hp
 have s:=pt3 (Portal.legal_src (H:=H)) e b c
 have i:=pg s e (pt3 (Portal.legal_i (H:=H)) e b c)
 exact (Sub.twoway_dim e (Sub.rich_inf (Bundle.rich_red hx l r hp hu)
   (Hom.rich_range s e i))).sub ((Sub.twoway_dim hx hu).mul_left (.const _))
lemma twoway_gain (hx:Petit x) (hy:Petit y)
   (hf:Petit f) (hu:Richly U):
   TwoWay (fun i=>(f i).gain (U i)):=by
 exact total (s:=t.pays) (f:=fun i=>(f i).gainAt (U i)) fun _ r hr _ hp=>
  twoway_gainAt (hx.pull r hr) (hy.pull r hr) (hf.pull r hr) hp (hu.pull r hr)
end Cover
open NSA.Guide30
set_option synthInstance.maxSize 2048 in
def modified (W:Curve C H t.double):Curve C H t where
 Bundle:=Cover W
 space:=Cover.space W
 mark':=Cover.mark'
 red':=Cover.red'
 prod':=Cover.prod
 Arrow' a b f f':=∃ g,a.root.Arrow b.root f g∧a.Passes b g f'
 legal_hot':=Cover.legal_out
 legal_mark':=Cover.legal_mark'
 legal_red':=Cover.legal_red'
 legal_prod':=Cover.legal_prod
 fertile:=W.fertile
 warm:=W.warm
 reward_mark':=fun x y a u=>
   (Bundle.reward_mark x (pt3 (Cover.legal_hot (W:=W)) x y a)
     (pt3 (Cover.legal_root (W:=W)) x y a) u).add (Cover.twoway_gain x y a u).reward
 rich_red':=by
   have:=W.warm
   intro I X Y a p U x y h k u
   have l:=pt3 (Cover.legal_hot (W:=W)) x y h
   have r:=pt3 (Cover.legal_root (W:=W)) x y h
   have e:=pt2 l k
   have b:=pt2 y k
   have c:=Cover.pw x y h k
   have s:=pt3 (Portal.legal_src (H:=H)) e b c
   exact Hom.rich_image s b
    (Hom.rich_preimage s e (Bundle.rich_red x l r k u)
     (pg s e (pt3 (Portal.legal_i (H:=H)) e b c)))
    (pg s b (pt3 (Portal.legal_j (H:=H)) e b c))
namespace Cover
variable (a:Cover W X X') (b:Cover W Y Y')
def label:W.modified.Bundle X X':=a
set_option synthInstance.maxSize 2048 in
lemma legal_label:Legal (@label G _ C _ H _ t W):=by
 refine legal_fun fun SI0 oI0 hI0=>?_
 refine plot_fun fun SI1 rI1 oI1 hI1=>?_
 refine plot_fun fun I rI2 a ha=>?_
 let X:=fun i₀:I=>oI0 (rI1 (rI2 i₀))
 have hX:Plot X:=((hI0.r3 rI1).r3 rI2)
 let X':=fun i₀:I=>oI1 (rI2 i₀)
 have hX':Plot X':=(hI1.r3 rI2)
 exact ha
lemma prod_label:(Curve.Bundle.prod a.label b.label)=(a.prod b).label:=rfl
lemma mark_label (U:X.Sub):
   a.label.mark U=a.root.mark U + a.gain U:=rfl
lemma red_label (p:HPrime) (U:X.Sub):
   a.label.red p U=(a.way p).send (a.root.red p U):=rfl
lemma arrow {f g f'} (h:a.root.Arrow b.root f g)
   (hp:a.Passes b g f'):a.label.Arrow b.label f f':=⟨_,h,hp⟩
lemma arrow_label {f f'}:
   a.label.Arrow b.label f f'↔∃ g,a.root.Arrow b.root f g∧a.Passes b g f':=Iff.rfl
lemma exists_label (a:W.modified.Bundle X X'):
   ∃ c:Cover W X X',a=c.label:=⟨a,rfl⟩
end Cover
end Curve
end Square
end
end
-- Unit OAI.NumberTheory.RankCircuits.Square.Modify.Sound
section
noncomputable section
namespace Square
open NSA Growth HX HX.Obj
open scoped HX.Sizes
namespace Curve
open Bundle
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {κH:HX.Sig G} {H:HX G κH} [H.Rolls] {t:Roof G} {W:Curve C H t.double}
 {X Y Z:C.Obj} {X' Y' Z':HPrime→H.Obj} {p:HPrime}
variable [W.Sound]
namespace Cover
omit [W.Sound] in
lemma ind
   {motive:W.modified.Bundle X X'→Prop}
   (label:∀ a:Cover W X X',motive a.label)
   (a:W.modified.Bundle X X'):motive a:=label a
variable (a:Cover W X X')
lemma gain_bot:a.gain ⊥=0:=by
 unfold gain
 rw [Scale.sumOn_congr t.pays (a.legal_gains ⊥)
   (g:=fun _=>0) (legal_fun fun _ _ _=>(legal_all _).plot) (fun p hp=>by
     simp [gainAt,a.root.red_bot (t.only hp),Portal.cross])]
 have := Scale.count_slim G t.pays
 exact reval_zero (HMeasure.count t.pays)
lemma mod_gain (U:X.Sub):t.r.Mod (a.gain U):=by
 refine budget_sumOn t.pays ?_ (a.legal_gains U)
 intro p hp
 have h:t.r.Mod (a.hot p).dim:=a.root.mod_dim_hot (t.only hp)
 have hu:t.r.Mod U.dim:=a.root.mod_sub_dim U
 unfold gainAt
 exact mod30 (mod_le30 (Sub.dim_nonneg _) (Sub.dim_le _) h)
   (mod_res30 t.bar_bounds.2 (t.gaps.2.1.le.trans t.gaps.2.2.le)) hu
variable [W.IsFree]
omit [W.Sound] in
lemma free_red_doubled (hp:p ∈ t.primes) (U:X.Sub):
   (a.root.red p U).Free (2 * G.res t.bar) U.dim:=by
 rw [← t.res_double]
 exact a.root.free_red hp U
lemma free_doubled (hp:p ∈ t.primes):
   (a.hot p).Free (2 * G.res t.bar) X.dim:=by
 rw [← t.res_double]
 exact a.root.free hp
end Cover
variable [W.IsFree]
set_option synthInstance.maxSize 2048 in
instance:W.modified.IsFree where
 free_red a p hp U:=by
   exact (a.valid hp).free_send (a.free_doubled hp) (a.free_red_doubled hp U)
set_option synthInstance.maxSize 2048 in
instance:W.modified.Sound where
 mod_dim a:=by
   exact a.root.mod_dim
 mark_bot a:=by
   induction a using Cover.ind with | label a=>
   simp [Cover.mark_label,a.gain_bot]
 mark_top a:=by
   induction a using Cover.ind with | label a=>
   rw [a.mark_label]
   have:t.r.Mod (a.root.mark ⊤):=a.root.mark_top
   exact this.add (a.mod_gain ⊤)
 mark_upper a U:=by
   induction a using Cover.ind with | label a=>
   rw [a.mark_label]
   have:t.r.Mod (max (a.root.mark U) 0):=a.root.mark_upper U
   exact mark30 this (a.mod_gain U)
 red_top a p hp:=by
   induction a using Cover.ind with | label a=>
   rw [a.red_label,a.root.red_top hp]
   exact (a.way _).send_top (a.valid hp).surjective
 dim_red a p hp U:=(a.free_red hp U).dim
 red_mono a p hp:=by
   exact (a.way _).send_mono.comp (a.root.red_mono hp)
 arrow_zero a b:=by
   exact a.arrow b (a.root.arrow_zero b.root) (fun _ _=>Portal.maps_zero ..)
 arrow_id a:=by
   exact a.arrow a a.root.arrow_id (fun _ _=>Portal.maps_id ..)
 arrow_add hf hg:=by
   obtain ⟨_,hf,ef⟩:=hf
   obtain ⟨_,hg,eg⟩:=hg
   exact ⟨_,hf.add hg,fun p hp=>(ef p hp).add (eg p hp)⟩
 arrow_neg hf:=by
   obtain ⟨_,hf,ef⟩:=hf
   exact ⟨_,hf.neg,fun p hp=>(ef p hp).neg⟩
 arrow_comp hg hf:=by
   obtain ⟨_,hf,ef⟩:=hf
   obtain ⟨_,hg,eg⟩:=hg
   exact ⟨_,hg.comp hf,fun p hp=>(eg p hp).comp (ef p hp)⟩
 arrow_inl a b:=by
   exact ⟨_,a.root.arrow_inl b.root,fun p _=>(a.way p).maps_inl (b.way p)⟩
 arrow_inr a b:=by
   exact ⟨_,a.root.arrow_inr b.root,fun p _=>(a.way p).maps_inr (b.way p)⟩
 arrow_fst a b:=by
   exact ⟨_,a.root.arrow_fst b.root,fun p _=>(a.way p).maps_fst (b.way p)⟩
 arrow_snd a b:=by
   exact ⟨_,a.root.arrow_snd b.root,fun p _=>(a.way p).maps_snd (b.way p)⟩
 arrow_red hf p hp U:=by
   obtain ⟨_,hf,ef⟩:=hf
   exact (ef p hp).image (hf.red hp U)
namespace Cover
variable (a:Cover W X X') (b:Cover W Y Y')
lemma spec {f g f'} (h:a.root.Spec b.root p f g)
   (hp:(a.way p).Maps (b.way p) g f'):
   a.label.Spec b.label p f f':=by
 apply Spec.of_le (t:=t) h.mem
 rw [prod_label,red_label]
 change ((a.way p).prod (b.way p)).send
   ((Curve.Bundle.prod a.root b.root).red p f.graph)≤_
 rw [h.graph,Sub.le_iff]
 intro x' hx'
 obtain ⟨x,hx,e⟩:=(Portal.mem_send ..).mp hx'
 obtain ⟨e₁,e₂⟩:=(Portal.sees_prod ..).mp e
 exact Hom.mem_graph.mpr
   ((hp e₁).unique (b.valid h.mem).injective (by rwa [Hom.mem_graph.mp hx]))
end Cover
end Curve
end Square
end
end
-- Unit OAI.NumberTheory.RankCircuits.Square.Modify.Grade
section
noncomputable section
namespace Square
open NSA Growth HX HX.Obj
open scoped HX.Sizes
namespace Curve
open Bundle
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {κH:HX.Sig G} {H:HX G κH} [H.Rolls] {t:Roof G} {W:Curve C H t.double}
 {X Y Z:C.Obj} {X' Y' Z':HPrime→H.Obj} {p:HPrime}
open scoped Tally
variable [W.Graded] [W.IsFree]
namespace Cover
variable (a:Cover W X X') (b:Cover W Y Y')
lemma grade_gain {f f' g}
   (h:a.root.Arrow b.root f g) (pass:a.Passes b g f')
   (U:X.Sub) (V:Y.Sub):
   a.gain U + b.gain V + a.label.rebate b.label f U V≤
   a.gain (f.stop U V) + b.gain (f.pass U V) + a.root.rebate b.root f U V:=by
 have:Legal X':=a.legal_out
 have:Legal Y':=b.legal_out
 unfold gain rebate
 refine sum30 t.pays (a.legal_gains U) (b.legal_gains V)
   (a.label.legal_refund_p b.label f U V) (a.legal_gains _) (b.legal_gains _)
   (a.root.legal_refund_p b.root f U V) ?_
 intro p hp
 have ok:=t.only hp
 have s:=h.spec ok
 rw [((a.arrow b h pass).spec ok).refund_eq,s.refund_eq_stop,
     red_label,red_label,red_label]
 have k:=(pass p ok).grade (b.valid ok).injective
   _ (a.root.red p (f.stop U V)) _ _ (s.pass_le U V)
 have le {A B:(a.hot p).Sub} (h:B≤A):A.leak B=A.dim - B.dim:=by
   rw [Sub.leak,inf_of_le_right h]
 rw [le (s.le_stop U V)] at k
 unfold gainAt
 have d:=congrArg (fun x:G.R=>3 * G.res t.bar / 2 * x) (f.dim_stop_pass U V)
 rw [mul_add,mul_add] at d
 linarith only [k,d]
omit [W.IsFree] in
lemma mod_root_mark (U:X.Sub)
   (hu:t.h.Mod (a.label.mark U)):
   t.h.Mod (a.root.mark U):=by
 rw [mark_label] at hu
 rw [Scale.R.val_add] at hu
 simpa only [add_sub_cancel_right] using hu.sub ((a.mod_gain U).mono t.gaps.2.1.le)
end Cover
set_option synthInstance.maxSize 2048 in
instance:W.modified.Graded where
 grade_mark:=by
   intro X Y X' Y' a b f f'
   induction a using Cover.ind with | label a=>
   induction b using Cover.ind with | label b=>
   intro h U V hu hv
   obtain ⟨g,hg,hp⟩:=(a.arrow_label b).mp h
   have up:=Graded.grade_mark hg U V (a.mod_root_mark U hu) (b.mod_root_mark V hv)
   simp only [Cover.mark_label]
   have q:=Scale.R.val_le.mpr (a.grade_gain b hg hp U V)
   apply shift30 up
   simp only [Scale.R.val_add] at q ⊢
   linarith only [q]
namespace Cover
variable (a:Cover W X X')
variable (Q:∀ p,Portal (a.hot p) (Y' p))
 (hy:Legal Y') (hq:Legal Q)
 (v:∀ {p},p ∈ t.primes→(Q p).Valid (G.res t.bar))
abbrev recut:Cover W X Y':=
 ⟨a.hot,a.root,Q,hy,hq,v⟩
set_option maxHeartbeats 1100000 in
lemma shrink [C.Compact] (i:∀ p,HX.Hom (Y' p) (X' p)) (hi:Legal i)
   (h:∀ p ∈ t.primes,(Q p).Maps (a.way p) (Hom.id _) (i p)):
   a.label.Shrink (a.recut Q hy hq v).label i:=by
 let b:=a.recut Q hy hq v
 have f:b.label.Arrow a.label (Hom.id X) i:=b.arrow a a.root.arrow_id h
 refine Arrow.shrink f hi ?_
 have:Legal X':=a.legal_out
 have e:a.gain ⊤ - b.gain ⊤=a.label.fee i ⊤:=by
   unfold gain fee
   refine diff30 t.pays (a.legal_gains ⊤) (b.legal_gains ⊤)
     (a.label.legal_wear_p b.label.legal_hot hi ⊤) ?_
   intro p hp
   rw [wear,red_label,(h p (t.only hp)).leak_range (a.valid (t.only hp)) (v (t.only hp))]
   simp [gainAt,b,recut]
 change AlmostLE t.r.v (a.root.mark ⊤ + a.gain ⊤).val
  (a.root.mark ⊤ + b.gain ⊤ + a.label.fee i ⊤).val
 rw [← e,add_assoc,add_sub_cancel]
 exact AlmostLE.refl _
end Cover
end Curve
end Square
end
end
-- Unit OAI.NumberTheory.RankCircuits.HX.Hyper
noncomputable section
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.HX
open OAI.NumberTheory.RankCircuits.HX.Obj
variable {G:Scale} {C:HX G} {s:Obs G} {I:NSA.Obj.{0}} [G.Small I]
variable {X Y Z:C.Obj} {A B:I→C.Obj}
example (f:∀ i,HX.Hom X (A i)) (hA:Legal A) (hf:Legal f)
   (x:X.El s) (i:I):(Hom.pi f x).eval i=f i x:=by
 exact Hom.eval_pi hA hf
example (f:∀ i,HX.Hom X (A i)) (hA:Legal A) (hf:Legal f)
   (g:HX.Hom Y X):
   (Hom.pi f).comp g=Hom.pi (fun i=>(f i).comp g):=by
 have l:Legal (fun i=>(f i).comp g):=legal_fun fun _ _ u=>
   ((((Hom.legal_comp.map (legal_all Y).plot).app (legal_all X).plot).app
     (hA.map u)).app (hf.map u)).app (legal_all g).plot
 apply Hom.ext;intro ξ;apply El.pi_ext;intro i
 rw [Hom.comp_apply,Hom.eval_pi hA hf,Hom.eval_pi hA l,Hom.comp_apply]
example (U:I→X.Sub) (W:X.Sub) (hU:Legal U)
   (h:∀ i,U i≤W):(HX.Obj.Sub.join (fun i=>U i))≤W:=
 Sub.join_le h hU
example [s.q.Small I] (x:(HX.Obj.pi (fun i=>A i)).El s)
   (U:∀ i,(A i).Sub) (hA:Legal A) (hU:Legal U)
   (hx:(Sub.pi U).contains x) (i:I):(U i).contains (x.eval i):=
 (Sub.mem_pi hA hU).mp hx i
example (f:HX.Hom X Y) (U:I→X.Sub) (hU:Legal U):
   f.image (HX.Obj.Sub.meet (fun i=>U i))≤HX.Obj.Sub.meet (fun i=>f.image (U i)):=by
 rw [Sub.le_iff]
 intro y hy
 obtain ⟨x,hx,rfl⟩:=Hom.mem_image.mp hy
 have l:Legal (fun i=>f.image (U i)):=legal_fun fun _ _ h=>
   (((Hom.legal_image.app (legal_all X)).app (legal_all Y)).app (legal_all f)).map (hU.map h)
 exact (Sub.mem_meet l).mpr fun i=>Hom.mem_image.mpr ⟨x,(Sub.mem_meet hU).mp hx i,rfl⟩
example (f:HX.Hom (HX.Obj.pi (fun i=>A i)) X) (hA:Legal A)
   (h:∀ i,f.comp (Hom.single A i)=0):
   f=0:=by
 refine Hom.pi_left_ext ?_ hA
 intro i
 rw [h];apply Hom.ext;intro ξ;simp
end
-- Unit OAI.NumberTheory.RankCircuits.NSA.Pouch
section
noncomputable section
namespace NSA
open Growth ShelfModel Transfer P743Read ScaleSeq
lemma log_card_fun (I J:Obj.{0}) [HFinite I] [HFinite J]:
   hlog (hcard (NSA.Arr I J))=hcard I * hlog (hcard J):=by
 exact Ramp.info_array I J
lemma log_card_IPred (I:Obj.{0}) [HFinite I]:
   hlog (hcard (IPred I))=hcard I * hlog 2:=by
 have r:hcard (fixed Prop)=2:=by
   apply Rep.unique (rep_hcard (rep_std .first Prop))
   simpa using (rep_std .first (2:ℕ))
 rw [IPred,log_card_fun,r,hnatCast_ofNat]
lemma Scale.pocket_fun (G:Scale) [G.Pocket] (I J:Obj.{0}) [G.Small I] [HFinite J]
   (h:G.Mod (hlog (hcard J))):Testable (NSA.Arr I J):=by
 have:HFinite I:=G.small_hFinite _
 have q:0≤horizonH:=by
   rw [horizonH,← show (hnatCast 0:Hy ℝ)=0 from hnatCast_zero,hnatCast_le]
   exact zero_le
 have g:Much (Cloud 1) 1 horizonH:=Cloud_below (by decide)
 have e:=g.abs_lt
 rw [abs_one,abs_of_nonneg q] at e
 have p:=zero_lt_one.trans e
 obtain ⟨j,a,b,u,v⟩:=pair_rep_hy (hcard (NSA.Arr I J)) horizonH
 have r:=Lift.rep_map (Nat.cast:ℕ→ℝ) u
 have t:=Lift.rep_map Real.log v
 have l:0≤hlog horizonH:=by
   apply (predRep₂ (·≤·) (rep_std j (0:ℝ)) t).mpr
   exact ((predRep₂ (· < ·) (rep_std j (1:ℝ)) v).mp e).mono fun _ y=>(Real.log_pos y).le
 have s:hlog (hcard (NSA.Arr I J))≤hlog horizonH:=by
   rw [log_card_fun]
   have z:Grow G.v (hcard I * hlog (hcard J)) 1:=by
     have w:Grow G.v (hcard I) 1:=Scale.Small.mod
     simpa only [one_mul] using w.mul h
   have w:=(z.trans_much (Scale.Pocket.gap' (G:=G))).abs_lt
   rw [abs_of_nonneg l] at w
   exact (le_abs_self _).trans w.le
 have k:(hcard (NSA.Arr I J):Hy ℝ)≤horizonH:=by
   apply (predRep₂ (·≤·) r v).mpr
   filter_upwards [(predRep₂ (· < ·) (rep_std j (0:ℝ)) v).mp p,
     (predRep₂ (·≤·) (Lift.rep_map Real.log r) t).mp s] with i hi he
   exact le_of_not_gt fun y=>(Real.log_lt_log hi y).not_ge he
 rw [testable_iff_card]
 have hp:0≤(hcard (NSA.Arr I J):Hy ℝ):=
   (predRep₂ (·≤·) (rep_std j (0:ℝ)) r).mpr (.of_forall fun _=>Nat.cast_nonneg _)
 refine ⟨1,?_⟩
 rw [abs_of_nonneg hp,pow_one,abs_one,mul_one,abs_of_nonneg q]
 exact k.trans (le_max_right _ _)
end NSA
end
end
end OAI.NumberTheory.RankCircuits
