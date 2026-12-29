import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D079
section
-- SPDX-License-Identifier:Apache-2.0
-- openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
namespace WdB105
open OAI.NumberTheory.RankCircuits.NSA
noncomputable section
universe u v w
variable {A:Type u} {B:Type v} {C:Type w}
private def mapH (s:Hy A) (f:A→ B):Hy B:=
 (germEquiv _).symm (GermKit.G.map f (germEquiv _ s))
private theorem mapH_rep {j:ShelfModel.Stage} {s:Hy A} {a:ShelfModel.Sample→ A}
  (h:Rep j s a) (f:A→ B):Rep j (mapH s f) (fun i=> f (a i)):=by
 apply rep_hy.mpr
 rw [mapH,Equiv.apply_symm_apply,rep_hy.mp h]
 rfl
private theorem mapH_comp (s:Hy A) (f:A→ B) (g:B→ C):
  mapH (mapH s f) g= mapH s (fun i=> g (f i)):=by
 obtain ⟨j,a,h⟩:=GermKit.g_surj _ (germEquiv _ s)
 have hs:Rep j s a:=rep_hy.mpr h.symm
 exact payload_inj ((mapH_rep (mapH_rep hs f) g).trans (mapH_rep hs (fun i=> g (f i))).symm)
private theorem mapH_id (s:Hy A):mapH s id= s:=by
 obtain ⟨j,a,h⟩:=GermKit.g_surj _ (germEquiv _ s)
 have hs:Rep j s a:=rep_hy.mpr h.symm
 exact payload_inj ((mapH_rep hs id).trans hs.symm)
private theorem mapH_const (s:Hy A) (b:B):mapH s (fun _=> b)= std b:=by
 obtain ⟨j,a,h⟩:=GermKit.g_surj _ (germEquiv _ s)
 exact payload_inj ((mapH_rep (rep_hy.mpr h.symm) (fun _=> b)).trans (rep_std j b).symm)
private theorem pairH_exists (s:Hy A) (F:A→ Type v) {I:Obj.{v}} (x:I)
  (e:I= mapH s F): ∃ z:Hy (Sigma F),mapH z Sigma.fst= s∧
   ∃ (j:ShelfModel.Stage) (a:ShelfModel.Sample→ Sigma F),
    Rep j z a∧ Rep j x (fun i=> (a i).2):=by
 obtain ⟨j,a,h⟩:=GermKit.g_surj _ (germEquiv _ s)
 have h₀:Rep j s a:=rep_hy.mpr h.symm
 have h₁:Rep j I (fun i=> F (a i)):=e.symm ▸ mapH_rep h₀ F
 obtain ⟨r,y,hy⟩:=h₁.exists_rep x
 let p:ShelfModel.Sample→ Sigma F:=fun i=> ⟨a (r i),y i⟩
 exact ⟨germ r.stage p,payload_inj ((mapH_rep (rep_germ r.stage p) Sigma.fst).trans (h₀.reidx r).symm),
  r.stage,p,rep_germ _ _,hy⟩
private def pairH (s:Hy A) (F:A→ Type v) {I:Obj.{v}} (x:I)
  (e:I= mapH s F):Hy (Sigma F):=
 (pairH_exists s F x e).choose
private theorem mapH_pair (s:Hy A) (F:A→ Type v) {I:Obj.{v}} (x:I)
  (e:I= mapH s F) (g:A→ C):
  mapH (pairH s F x e) (fun p=> g p.1)= mapH s g:=by
 rw [← mapH_comp _ Sigma.fst g]
 exact congrArg (fun q=> mapH q g) (pairH_exists s F x e).choose_spec.1
private def readH (s:Hy A) (F:A→ Type v) (f: ∀ a,F a)
  {I:Obj.{v}} (e:I= mapH s F):I:=by
 have h: ∃ x:I, ∃ (j:ShelfModel.Stage) (a:ShelfModel.Sample→ A),
    Rep j s a∧ Rep j x (fun i=> f (a i)):=by
  obtain ⟨j,a,h⟩:=GermKit.g_surj _ (germEquiv _ s)
  have h₀:Rep j s a:=rep_hy.mpr h.symm
  have h₁:Rep j I (fun i=> F (a i)):=e.symm ▸ mapH_rep h₀ F
  obtain ⟨x,hx⟩:=h₁.exists_represented (fun i=> f (a i))
  exact ⟨x,j,a,h₀,hx⟩
 exact h.choose
private def zipH (x:Hy A) (y:Hy B):Hy (A× B):=
 (germEquiv _).symm (GermKit.G.map₂ Prod.mk (germEquiv _ x) (germEquiv _ y))
private theorem mapH_fst (x:Hy A) (y:Hy B) (f:A→ C):
  mapH (zipH x y) (fun p=> f p.1)= mapH x f:=by
 obtain ⟨j,a,b,h,k⟩:=GermKit.pair_surj (germEquiv _ x) (germEquiv _ y)
 unfold mapH zipH
 rw [Equiv.apply_symm_apply,← h,← k]
 rfl
private def valH (s:Hy A) (f:A→ GermKit.D.{v}) {I:Obj.{v}}
  (e:I= mapH s (fun i=> (f i).type)):I:=
 readH s (fun i=> (f i).type) (fun i=> (f i).val) e
private def tyH (s:Hy A) (F:A→ Type v):Obj.{v}:=mapH s F
private theorem pad_finite (s:Hy A) (m:A→ ℕ):
  HFinite (mapH s (fun p=> Fin (m p))):=by
 obtain ⟨j,a,h⟩:=exists_rep_hy s
 exact ⟨(rep_finite (mapH_rep h (fun p=> Fin (m p)))).mpr
  (Filter.Eventually.of_forall fun _=> inferInstance)⟩
private theorem pad_card (s:Hy A) (m:A→ ℕ):
  hcard (mapH s (fun p=> Fin (m p)))= mapH s m:=by
 obtain ⟨j,a,h⟩:=exists_rep_hy s
 apply ((rep_hcard (mapH_rep h (fun p=> Fin (m p)))).eq_iff (mapH_rep h m)).mpr
 exact Filter.Eventually.of_forall fun i=> Nat.card_fin (m (a i))
private theorem pad_volume (s:Hy A) (m:A→ ℕ) (v d:A→ ℝ)
  (e: ∀ p,v p= (m p:ℝ)* d p):
  mapH s v= hnatCast (α:=ℝ) (mapH s m)* mapH s d:=by
 obtain ⟨j,a,h⟩:=exists_rep_hy s
 apply ((mapH_rep h v).eq_iff
  (pm (phnat (α:=ℝ) (mapH_rep h m)) (mapH_rep h d))).mpr
 exact Filter.Eventually.of_forall fun i=> e (a i)
private theorem pad_bounds (s:Hy A) (m:A→ ℕ) (d:A→ ℝ)
  (hm: ∀ p,1≤ (m p:ℝ)) (hd: ∀ p,1≤ d p):
  1≤ hnatCast (α:=ℝ) (mapH s m)∧ 1≤ mapH s d:=by
 obtain ⟨j,a,h⟩:=exists_rep_hy s
 exact ⟨(ple (po (α:=ℝ) j) (phnat (α:=ℝ) (mapH_rep h m))).mpr
  (Filter.Eventually.of_forall fun i=> hm (a i)),
  (ple (po (α:=ℝ) j) (mapH_rep h d)).mpr (Filter.Eventually.of_forall fun i=> hd (a i))⟩
private theorem pad_mod {G:Scale} {x y:Hy ℝ}
  (hx:1≤ x) (hy:1≤ y) (h:G.Mod (x* y)):
  G.Mod x∧ G.Mod y:=by
 have ax:=zero_le_one.trans hx
 have ay:=zero_le_one.trans hy
 obtain ⟨n,hn⟩:=Scale.mod_iff.mp h
 rw [abs_of_nonneg (mul_nonneg ax ay)] at hn
 exact ⟨Scale.mod_iff.mpr ⟨n,(abs_of_nonneg ax).le.trans
  ((le_mul_of_one_le_right ax hy).trans hn)⟩,
  Scale.mod_iff.mpr ⟨n,(abs_of_nonneg ay).le.trans
  ((le_mul_of_one_le_left ay hx).trans hn)⟩⟩
open OAI_S2Pin.NumberTheory.RankCircuits.Growth in
private theorem screen_N (s:Hy A) (f:A→ B) (g:B→ ℝ) (n:A→ ℝ)
  (v:Hy ℝ) (large:Much v 1 (mapH (mapH s f) g))
  (hg: ∀ p,0≤ g (f p)) (hn: ∀ p,1000000≤ n p)
  (bound: ∀ p,g (f p)^ 10000≤ n p):
  0≤ mapH s n∧ Much v 1 (mapH s n):=by
 rw [mapH_comp] at large
 obtain ⟨j,a,h⟩:=exists_rep_hy s
 have hg0:0≤ mapH s (fun p=> g (f p)):=
  (ple (pz (α:=ℝ) j) (mapH_rep h (fun p=> g (f p)))).mpr
    (Filter.Eventually.of_forall fun i=> hg (a i))
 have le:mapH s (fun p=> g (f p))≤ mapH s n:=by
  apply (ple (mapH_rep h (fun p=> g (f p))) (mapH_rep h n)).mpr
  apply Filter.Eventually.of_forall
  intro i
  rcases le_total (g (f (a i))) 1 with z|z
  · exact z.trans ((by norm_num:(1:ℝ)≤ 1000000).trans (hn (a i)))
  · exact (le_self_pow₀ z (by decide:(10000:ℕ)≠ 0)).trans (bound (a i))
 have hn0:=hg0.trans le
 refine ⟨hn0,Much.trans_grow large (Grow.of_abs_le ?_)⟩
 rwa [abs_of_nonneg hg0,abs_of_nonneg hn0]
private theorem screen_mul {n k r t:ℝ}
  (hn:1000000≤ n) (hnk:n^ 10000≤ k) (hkr:k≤ r)
  (hrt:r^ 10000≤ t⁻¹) (ht:0< t):n* t≤ 1:=by
 have hn1:=(by norm_num:(1:ℝ)≤ 1000000).trans hn
 have nr:=((le_self_pow₀ hn1 (by decide:(10000:ℕ)≠ 0)).trans hnk).trans hkr
 have nt:=nr.trans ((le_self_pow₀ (hn1.trans nr) (by decide:(10000:ℕ)≠ 0)).trans hrt)
 rw [← one_div] at nt
 exact (le_div_iff₀ ht).mp nt
open OAI_S2Pin.NumberTheory.RankCircuits.Growth in
private theorem screen_s (s:Hy A) (n t:A→ ℝ) (v:Hy ℝ)
  (hn:0≤ mapH s n∧ Much v 1 (mapH s n))
  (ht: ∀ p,0< t p) (bound: ∀ p,n p* t p≤ 1):
  0≤ mapH s t∧ Much v (mapH s t) 1:=by
 obtain ⟨j,a,h⟩:=exists_rep_hy s
 have ts:0≤ mapH s t:=(ple (pz (α:=ℝ) j) (mapH_rep h t)).mpr
  (Filter.Eventually.of_forall fun i=> (ht (a i)).le)
 have mt:mapH s n* mapH s t≤ 1:=
  (ple (pm (mapH_rep h n) (mapH_rep h t)) (po (α:=ℝ) j)).mpr
   (Filter.Eventually.of_forall fun i=> bound (a i))
 refine ⟨ts,fun he=> hn.2 ?_⟩
 have step:=Grow.mul (Grow.refl (g:=v) (mapH s n)) he
 rw [mul_one] at step
 apply Grow.trans step
 apply Grow.of_abs_le
 rwa [abs_of_nonneg (mul_nonneg hn.1 ts),abs_one]
end
end WdB105
open WdB105
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits
open Spectrum
abbrev Scenery.wf (s:Scenery):=Wind.frame s.chart
def Scenery.ink (s:Scenery):FQ.Book s.theater.clock:=
 fun _ l=> WLabel.F l= s.wf
def Production.Inked (s:Production):=
 ∀ v l,s.ink v l→ s.book v l
end OAI.NumberTheory.EllipticRank.Casting
end
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square
open scoped Classical
namespace Flyer
variable {z:Scenery} (f:Flyer z)
structure Box:Prop where
 width (a): |f.widths a| ≤ (z.n:ℝ)^2
 a: |Real.log f.s.a| ≤ (z.n:ℝ)^2
 b: |Real.log f.s.b| ≤ (z.n:ℝ)^2
 order:(f.s.m z.n:ℝ)≤ (z.n:ℝ)^2
 price (j):commonPrice (f.A j)< (z.n:ℝ)^2
end Flyer
namespace Program
variable (z:Program)
def Retail:Prop:=
 ∀ (f:Flyer z.toScenery),f.Box→
 ∀ i:z.Item,f.Print i.sku 0→
  |i.e| ≤ (z.n:ℝ)^2→ |i.h| ≤ (z.n:ℝ)^2→
   ∃ j:z.U,f.Print (z.item j).sku z.tix∧
    i.e≤ (z.item j).e+ z.tix∧ (z.item j).h≤ i.h+ z.tix
variable [Nonempty z.U]
def regret (entropy height:ℝ) (j:z.U):ℝ:=
 max (entropy- (z.item j).e) ((z.item j).h- height)
theorem exists_index (f:Flyer z.toScenery) (e h:ℝ):
   ∃ i:z.U, ∀ j,f.Print (z.item j).sku z.tix→
    f.Print (z.item i).sku z.tix∧ z.regret e h i≤ z.regret e h j:=by
 let:=Fintype.ofFinite z.U
 let S:Finset z.U:=Finset.univ.filter fun j=> f.Print (z.item j).sku z.tix
 have mem j:j∈ S↔ _:=Finset.mem_filter_univ _
 by_cases hs:S.Nonempty
 · obtain ⟨i,a,b⟩:=S.exists_min_image (z.regret e h) hs
   exact ⟨i,fun j pj=> ⟨(mem _).mp a,b j ((mem j).mpr pj)⟩⟩
 · exact ⟨Classical.ofNonempty,fun j pj=> (hs ⟨j,(mem _).mpr pj⟩).elim⟩
def index (f:Flyer z.toScenery) (e h:ℝ):z.U:=
 (z.exists_index f e h).choose
abbrev pick (f:Flyer z.toScenery) (e h:ℝ):z.Item:=
 z.item (z.index f e h)
theorem index_spec (r:z.Retail) {f:Flyer z.toScenery} (box:f.Box)
  {i:z.Item} (p:f.Print i.sku 0)
  (ae: |i.e| ≤ (z.n:ℝ)^2) (ah: |i.h| ≤ (z.n:ℝ)^2)
  (e h:ℝ):
  f.Print (z.pick f e h).sku z.tix∧
    e- (z.pick f e h).e≤ max (e- i.e) (i.h- h)+ z.tix∧
    (z.pick f e h).h- h≤ max (e- i.e) (i.h- h)+ z.tix:=by
 obtain ⟨j,q,a,b⟩:=r f box i p ae ah
 obtain ⟨pr,le⟩:=(z.exists_index f e h).choose_spec j q
 refine ⟨pr,max_le_iff.mp (le.trans ?_)⟩
 rw [← max_add_add_right]
 exact max_le_max (by linarith) (by linarith)
end Program
end OAI.NumberTheory.EllipticRank.Casting
end
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits NSA Growth
open OAI.NumberTheory.EllipticRank.FQ
open Transfer Transfer.Prog
set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 2048 in
structure Runnable (f:Hy Frame) (G:Scale) (A:(fixed Real)):Prop where
 ready:Oracle.Ready
 age:1≤ A∧ (OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much 2 A ((mapH (f) (fun f=> (f.s.J:ℝ)))))
 width:Oracle.width≤ (mapH (f) (fun f=> (f.s.M:ℝ)))
 L_mod:(OAI.NumberTheory.RankCircuits.Growth.Grow G.v ((mapH (f) (fun f=> f.s.L))) 1)
 g_large:(OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much G.v 1 ((mapH (f) (fun f=> (f.s.G:ℝ)))))
 marks_light:G.Light (I:=(Prog.readType (Σ _:Unit,Frame) (fun ρ=> Frame.Label ρ.2) (Prog.push Unit (fun _=> Frame) (fixed Frame) Prog.empty f)))
  (Prog.read (Σ _:Unit,Frame) (fun ρ=> Finset (Frame.Label ρ.2))
   (fun ρ=> Frame.labels ρ.2) (Prog.push Unit (fun _=> Frame) (fixed Frame) Prog.empty f) (HFinset (Prog.readType (Σ _:Unit,Frame) (fun ρ=> Frame.Label ρ.2) (Prog.push Unit (fun _=> Frame) (fixed Frame) Prog.empty f))) (by
    obtain ⟨j,a,h⟩:=exists_rep_hy f
    have e:=models_push Unit (fun _=> Frame) (fixed Frame) Prog.empty f
     (fun _=> ()) a (models_empty (j:=j)) h
    exact Prog.fits _ _ _ _ _ _ e
     (rep_hFinset (rep_readType _ (fun ρ=> Frame.Label ρ.2) _ _ e))))
 places_test:Testable (Prog.readType (Σ _:Unit,Frame) (fun ρ=> Gems.Clock.V (Inv.Palette.K (FQ.Frame.toPalette ρ.2))) (Prog.push Unit (fun ρ=> FQ.Frame) (fixed Frame) Prog.empty f))
theorem runnable (x:Input):Runnable x.f x.G x.A:=
 { ready:=x.ready
   age:=x.age
   width:=x.width
   L_mod:=x.L_mod
   g_large:=x.g_large
   marks_light:=x.marks_light
   places_test:=x.places_test }
def frameOf (p:Hy Production):Hy Frame:=(mapH (p) (fun p=> p.frame))
structure Performance where
 p:Hy Production
 G:Scale
 A:(fixed Real)
 run:Runnable (frameOf p) G A
abbrev Performance.input (z:Performance):FQ.Input:=
 { z.run with f:=frameOf z.p,G:=z.G,A:=z.A }
theorem Performance.label (z:Performance):
  z.input.P= fixed Nat.Primes:=by
 obtain ⟨j,a,h⟩:=exists_rep_hy z.p
 have e:=models_push Unit (fun _=> Frame) (fixed Frame) Prog.empty (frameOf z.p)
  (fun _=> ()) (fun i=> (a i).frame) (models_empty (j:=j)) (mapH_rep h Production.frame)
 exact (rep_readType _ (fun ρ=> Frame.Label ρ.2) _ _ e).unique (rep_std j Nat.Primes)
end OAI.NumberTheory.EllipticRank.Casting
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Por
open Growth NSA St MeasureTheory Velo
open Square ScaleSeq Igneous Freeze HX HX.Obj Assembly
open Pas (Deck Across)
variable [PlaceAPI]
 {z:Archive} {F:Cab z} {ξ ε:(fixed Real)} {r:Grove}
set_option synthInstance.maxSize 2048 in
structure Oath (F:Cab z):Prop where
 bright:Bright z
 pulse:F.Pulse
 lit:F.Lit
namespace Oath
variable (o:Oath F)
omit [PlaceAPI] in
private lemma real105 {G:Scale} {x:fixed ℝ} (l:Grow 2 x 1)
  (y:G.R) (k:AlmostLE 2 y.val (2*x^2)):
  AlmostLE 2 y (G.ofReal ((Real.sqrt 2*sts x)^2)):=by
 rw [mul_pow,Real.sq_sqrt (by norm_num:(0:ℝ)≤2)]
 have s:HasSt (2*x^2) (2*(sts x)^2):=HasSt.mul (.ofNat _) ((has_sts l).pow 2)
 exact ((Foam.Matches.of_val G y).iff_ale (Foam.Matches.ofReal G _) (Foam.Matches.ofNat G 2)).mpr
  (AlmostLE.trans k (AlmostEq.le s))
omit [PlaceAPI] in
private lemma unit105 {G:Scale} {κ:HX.Sig G} {C:HX G κ} {V:C.Obj} (X:V.Flag)
  (m:G.Mod (1:fixed ℝ)⁻¹):X.scale 1⁻¹ m=X:=by
 simpa only [inv_one] using (show X.scale 1 G.mod_one=X from X.scale_one)
include o
set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 2048 in
lemma cruise_one (S:Stage F ξ 1 r):S.Cruise (Real.sqrt 2):=by
 refine ⟨Real.sqrt_nonneg _,o.pulse,?_⟩
 intro i a x ha l
 have k:=o.lit.pas.speed (S.sound ha) l (y:=0) (Grow.zero 1)
 rw [F.dart_zero (S.live ha),sub_zero] at k
 rw [S.dart a x,unit105,Span.cold,unit105,mul_one]
 exact real105 l _ k
set_option synthInstance.maxSize 2048 in
def pitches (p:(fixed Real)) (j:(fixed Nat)):(fixed Real):=
 (mapH (zipH (p) (j)) (fun ρ=> ρ.1^ ((Denumerable.eqv ℤ).symm ρ.2)))
set_option synthInstance.maxSize 2048 in
def voice (a b t:(fixed Real)):Slot:=
 (mapH (zipH (zipH (a) (b)) (t)) (fun ρ=> Function.invFun (fun s:Stamp=> (s.a,s.b,s.t)) (ρ.1.1,ρ.1.2,ρ.2)))
set_option synthInstance.maxSize 2048 in
def play (r:Grove) (j:HFin horizonN):Slot:=
 let w:=pitches r.p.num (hval j)
 voice (r.a*w) (r.b*w) (r.a*r.ell*w)
omit o [PlaceAPI] in
set_option synthInstance.maxSize 2048 in
lemma voice_slot (s:Slot):voice s.a s.b s.t= s:=by
 obtain ⟨j,a,h⟩:=exists_rep_hy s
 have i:=Lift.rep_map Stamp.toBand h
 have ab:=Lift.rep_map₂ Prod.mk (Lift.rep_map Band.a i) (Lift.rep_map Band.b i)
 have u:=Lift.rep_map₂ Prod.mk ab (Lift.rep_map Stamp.t h)
 have e:Function.Injective (fun s:Stamp=> (s.a,s.b,s.t)):=by
  intro v w q
  simp only [Prod.mk.injEq] at q
  exact Stamp.ext q.1 q.2.1 q.2.2
 apply ((mapH_rep u (fun ρ=> Function.invFun (fun s:Stamp=> (s.a,s.b,s.t))
  (ρ.1.1,ρ.1.2,ρ.2))).eq_iff h).mpr
 exact Filter.Eventually.of_forall fun k=> Function.leftInverse_invFun e (a k)
omit o [PlaceAPI] in
private lemma fat105 {x y:fixed ℝ} (hx:Size x 1) (hy:Size y 1):Size (x*y) 1:=by
 refine ⟨mul_pos hx.1 hy.1,?_,?_⟩
 · simpa only [one_mul] using Grow.mul hx.2.1 hy.2.1
 · simpa only [one_mul] using Grow.mul hx.2.2 hy.2.2
open NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog
omit o [PlaceAPI] in
private lemma pitch105 (v:fixed ℝ) (j:ℤ):
  ∃ d:HFin horizonN,pitches v (hval d)= v^ j:=by
 let n:=Denumerable.eqv ℤ j
 obtain ⟨b,m,h⟩:=exists_rep_hy horizonN
 obtain ⟨s,_,hr⟩:=reindex_of_eventually ((plt (rep_std b n) h).mp (horizonN_gt n))
 obtain ⟨d,k⟩:=(rep_hfin (h.reidx s)).exists_represented (fun i=> ⟨n,hr i⟩)
 have e:=(rep_hval (h.reidx s) k).unique (rep_std s.stage n)
 refine ⟨d,?_⟩
 rw [e]
 obtain ⟨t,_,a⟩:=exists_rep_hy v
 have u:=Lift.rep_map₂ Prod.mk a (rep_std t n)
 apply ((mapH_rep u (fun p=> p.1^ ((Denumerable.eqv ℤ).symm p.2))).eq_iff (pzp j a)).mpr
 exact Filter.Eventually.of_forall fun _=> by simp [n]
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxSize 2048 in
lemma large (S:Stage F 1 1 r)
   {w h x c ω:(fixed Real)} (W:Size w 1) (H:Size h 1) (l:OAI.NumberTheory.RankCircuits.Growth.Grow (2) (x) (1)) (k:OAI.NumberTheory.RankCircuits.Growth.Grow (2) (c) (1))
   (p:0< ω) (hi:OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (1) (ω))
   {i a} (ha:r.Tag 1 i a) (f:(r.pane w h).Fits z.main a):
   OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (2) (c) ((pointer F (r.pane w h) a x).val)∨
     ∃ j,let s:=play r j; s.ell= r.ell∧ ω⁻¹≤ s.a∧ s.a≤ ω∧ s.t= s.a*s.ell∧
      OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (2) ((probe F (r.pane w h) s x).val) (c):=by
 refine or_iff_not_imp_right.mpr fun n=> ?_
 have B:=fat105 S.well.1 S.well.2.2
 choose s hs thick using (fun j=> S.zone.slot (-j) (r.size B j))
 have q:=o.cruise_one S
 have t:=q.pointer_st l i W H ha f
 simp only [mul_one,one_pow,div_one] at t
 refine ((has_sts k).le t).mp ?_
 refine q.escalate l i W H (fat105 B r.log) hs ?_ ?_
 · intro j; rw [thick]; unfold Grove.zoom; ring
 intro j
 by_contra! lt
 have ell:=(hs j).ell
 have a' :=S.sector (hs j)
 obtain ⟨d,e⟩: ∃ d,play r d= s j:=by
   obtain ⟨d,e⟩:=pitch105 r.p.num (-j)
   refine ⟨d,?_⟩
   simp only [play,e]
   erw [← (hs j).1,← (hs j).2.1]
   have t:=thick j
   unfold Grove.zoom at t
   rw [← t]; exact voice_slot _
 apply n
 refine ⟨d, ?_⟩
 dsimp only; rw [e]
 have ap:=a'.1.1
 have u:=Much.abs_lt (Grow.trans_much a'.1.2.1 hi)
 have v:=Much.abs_lt (Grow.trans_much (Grow.inv_bounded a'.1.2.2) hi)
 rw [abs_of_pos ap,abs_of_pos p] at u
 rw [abs_of_pos (inv_pos.mpr ap),abs_of_pos p] at v
 refine ⟨ell,(inv_le_comm₀ p ap).mpr v.le,u.le,?_,?_⟩
 · rw [thick,ell,(hs j).1]; unfold Grove.zoom; ring
 · have m:=q.probe_st l (-j) W H (hs j)
   simp only [mul_one,one_pow,div_one] at m
   exact (m.le (has_sts k)).mp lt.le
end Oath
end OAI.NumberTheory.RankCircuits.Por
end
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting.Performance
open OAI.NumberTheory.RankCircuits NSA Growth
open Gate Gems Arrow
variable (z:Performance)
def volume:(fixed Real):=(mapH (z.p) (fun P=> (P.Stereo P.shard).vol))
def width:(fixed Real):=(mapH (z.p) (fun P=> P.dial.width))
def pad:(fixed Nat):=(mapH (z.p) (fun P=> P.pad))
def N:(fixed Real):=(mapH (z.p) (fun P=> (P.dial.N:ℝ)))
def s:(fixed Real):=(mapH (z.p) (fun P=> P.dial.s))
class Airy:Prop where
 live:z.G.Mod z.volume
theorem volume_eq:z.volume= z.pad* z.width:=by
 exact pad_volume z.p (fun P=> P.pad) (fun P=> (P.Stereo P.shard).vol)
  (fun P=> P.dial.width) (fun P=> P.stage.vol P.shard)
theorem N_size:
  0≤ z.N∧ ((OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much z.G.v 1 z.N)):=by
 exact screen_N z.p (fun P=> P.frame) (fun f=> (f.s.G:ℝ))
  (fun P=> (P.dial.N:ℝ)) z.G.v z.run.g_large (fun _=> Nat.cast_nonneg _)
  (fun P=> P.dial.N_large) (fun P=> P.dial.G_N)
theorem s_size:
  0≤ z.s∧ ((OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much z.G.v z.s 1)):=by
 exact screen_s z.p (fun P=> (P.dial.N:ℝ)) (fun P=> P.dial.s) z.G.v
  z.N_size (fun P=> P.dial.s_pos)
  (fun P=> screen_mul P.dial.N_large P.dial.N_n P.dial.n_H P.dial.H_s P.dial.s_pos)
def Pad:NSA.Obj.{0}:=(tyH (z.p) (fun P=> P.Pad))
set_option synthInstance.maxSize 2048 in
instance:Zero z.Pad:=⟨(readH (z.p) (fun P=> P.Pad) (fun P=> 0) (by first | rfl | simp only [mapH_comp,mapH_const,mapH_id]))⟩
set_option synthInstance.maxSize 2048 in
@[simp] theorem card_pad:hcard z.Pad= z.pad:=by
 exact pad_card z.p (fun P=> P.pad)
set_option synthInstance.maxSize 2048 in
instance:HFinite z.Pad:=pad_finite z.p (fun P=> P.pad)
variable [z.Airy]
theorem dimensions:
  1≤ (z.pad:(fixed Real))∧ 1≤ z.width∧ z.volume= z.pad* z.width∧ z.G.Mod z.volume:=
 by
  have hv:=pad_bounds z.p (fun P=> P.pad) (fun P=> P.dial.width)
   (fun P=> P.stage.ratio_ge) (fun P=> P.dial.width_ge)
  exact ⟨hv.1,hv.2,z.volume_eq,Airy.live⟩
set_option synthInstance.maxSize 2048 in
instance:z.G.Small z.Pad where
 finite:=inferInstance
 mod:=by
  rw [card_pad]
  exact (pad_mod z.dimensions.1 z.dimensions.2.1
   (z.volume_eq ▸ z.dimensions.2.2.2:z.G.Mod ((z.pad:Hy ℝ)* z.width))).1
open NSA.Pin21
private abbrev view105:=ad start z.p
set_option maxHeartbeats 1200000 in
private def board105 (E:∀ P:Production,Shape (P.stage.g P.shard)):z.input.shapes:=by
 refine (im (view105 z) _).pick ?_
 exact fun t=>E t.2
set_option maxHeartbeats 1500000 in
private lemma bill105 (E:∀ P:Production,Shape (P.stage.g P.shard)):
  z.input.vol (z.board105 E)=mapH z.p (fun P=>(E P).vol):=by
 refine (ask (view105 z) _).use ?_
 exact fun _=>rfl
private lemma raw105:z.input.vol (z.board105 fun P=>P.Raw P.shard)=z.width:=by
 rw [z.bill105]
 exact congrArg (mapH z.p) (funext fun P=>P.raw_vol _)
def padWire:z.input.Reg:=
 ⟨z.board105 fun P=>P.Stereo P.shard,by
   unfold FQ.Input.Active
   rw [z.bill105]
   exact z.dimensions.2.2.2⟩
def rawWire:z.input.Reg:=
 ⟨z.board105 fun P=>P.Raw P.shard,by
   unfold FQ.Input.Active
   rw [z.raw105]
   have h:z.G.Mod ((z.pad:Hy ℝ)* z.width):=z.volume_eq ▸ z.dimensions.2.2.2
   exact (pad_mod z.dimensions.1 z.dimensions.2.1 h).2⟩
theorem pad_sz:z.input.sz z.padWire= z.volume:=z.bill105 fun P=>P.Stereo P.shard
theorem raw_sz:z.input.sz z.rawWire= z.width:=z.raw105
open HX
def Lane:NSA.Obj.{0}:=(tyH (z.p) (fun P=> P.stage.D→ P.stage.D→ ℤ))
def Beam:NSA.Obj.{0}:=(tyH (z.p) (fun P=> P.Beam))
set_option maxHeartbeats 1350000 in
def lane (a:z.Lane):z.input.sig.Arr z.padWire z.padWire:=by
 refine (im (ad (view105 z) a) _).pick ?_
 rintro ⟨⟨_,P⟩,x⟩
 exact P.stage.laneMul P.shard x
set_option maxHeartbeats 1350000 in
def strut (M:z.Beam):z.input.sig.Arr z.rawWire z.rawWire:=by
 refine (im (ad (view105 z) M) _).pick ?_
 rintro ⟨⟨_,P⟩,x⟩
 exact P.strut P.shard x
set_option maxHeartbeats 1350000 in
def pick (j:z.Pad):z.input.sig.Arr z.padWire z.rawWire:=by
 refine (im (ad (view105 z) j) _).pick ?_
 rintro ⟨⟨_,P⟩,x⟩
 exact P.toScenery.pick P.shard x
set_option maxHeartbeats 1350000 in
def poke (j:z.Pad):z.input.sig.Arr z.rawWire z.padWire:=by
 refine (im (ad (view105 z) j) _).pick ?_
 rintro ⟨⟨_,P⟩,x⟩
 exact P.poke P.shard x
set_option maxHeartbeats 1350000 in
theorem pick_poke (j):
  (z.pick j).comp (z.poke j)= Knobs.id _:=by
 refine (ask (ad (view105 z) j) _).use ?_
 rintro ⟨⟨_,P⟩,j⟩
 exact P.pick_poke ..
set_option maxHeartbeats 1350000 in
theorem block_lane (j k M):
  ∃ a,z.lane a= (z.poke j).comp ((z.strut M).comp (z.pick k)):=by
 refine (ask (ad (ad (ad (view105 z) j) k) M) _).use ?_
 rintro ⟨⟨⟨⟨_,P⟩,j⟩,k⟩,M⟩
 exact ⟨P.toScenery.block j k M,P.toScenery.block_eq P.shard j k M⟩
set_option maxHeartbeats 1350000 in
theorem proj_lane (j k):
  ∃ a,z.lane a= (z.poke j).comp (z.pick k):=by
 refine (ask (ad (ad (view105 z) j) k) _).use ?_
 rintro ⟨⟨⟨_,P⟩,j⟩,k⟩
 classical
 have h:=P.block_eq P.shard j k 1
 rw [P.strut_one] at h
 exact ⟨_,h⟩
end OAI.NumberTheory.EllipticRank.Casting.Performance
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Por
open Growth NSA St MeasureTheory Velo
open Square ScaleSeq Igneous Freeze HX HX.Obj Assembly
open Pas (Deck Across)
variable [PlaceAPI]
 {z:Archive} {F:Cab z} {ξ ε:(fixed Real)} {r:Grove}
open Filter
open scoped Whisk
namespace Oath
variable (o:Oath F) {p:Nat.Primes}
set_option synthInstance.maxSize 2048 in
def stretch (q x y:(fixed Real)):=0< x∧ OAI.NumberTheory.RankCircuits.Growth.Grow (q) (x) (y)∧ OAI.NumberTheory.RankCircuits.Growth.Grow (q) (y) (x)
set_option synthInstance.maxSize 2048 in
def Eligible (z:Archive) (r:Grove) (q ξ:(fixed Real)) (i:ℤ) (w h x:(fixed Real)) (a:Slot):=
 (stretch q r.a 1∧ r.a< r.b∧ r.b≤ 2*r.a)∧ stretch q r.ell ξ∧
  stretch q w 1∧ stretch q h 1∧ OAI.NumberTheory.RankCircuits.Growth.Grow (q) (x) (1)∧
  (a.a= r.a*r.p.num^i∧ a.b= r.b*r.p.num^i∧ stretch q a.t 1)∧
  (r.pane w h).Fits z.main a
set_option synthInstance.maxSize 2048 in
def Ask (F:Cab z) (p:Nat.Primes) (i:ℤ) (ω q:(fixed Real)):=
 ∀ α β w h x a c,
  let r:Grove:=⟨p,α,β⟩
  Eligible z r q 1 i w h x a→
   OAI.NumberTheory.RankCircuits.Growth.Grow (q) (c) (1)→
   (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (q) (c) ((pointer F (r.pane w h) a x).val)∨
    ∃ j,let s:=play r j; s.ell= r.ell∧ ω⁻¹≤ s.a∧ s.a≤ ω∧ s.t= s.a*s.ell∧
     OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (q) ((probe F (r.pane w h) s x).val) (c))
open Whisk.Test
section
variable {I:Probe} {a b w h x c:I→Hy ℝ} {s:I→Slot} (u:Plot a) (v:Plot b)
 (W:Plot w) (H:Plot h) (X:Plot x)
private lemma eq105 (u:Plot a) (v:Plot b):Plot (fun j=>a j=b j):=
 ((legal_internal_eq.map (legal_auto (fixed ℝ) I)).app u).app v
private lemma le105 (u:Plot a) (v:Plot b):Plot (fun j=>a j≤ b j):=
 legal_truth.map (Lift.plot_map₂ (fun x y:ℝ=>x≤ y) u v)
private lemma pc105 (u:Plot a) (v:Plot b) (W:Plot w) (H:Plot h):
 Plot (fun j=>(Grove.mk p (a j) (b j)).pane (w j) (h j)):=
 ((((Aperture.legal_mk.map (legal_auto (std p) I)).app u).app v).app W).app H
private lemma ns105 (u:Plot a) (v:Plot b):
 Plot (fun j=>Whisk.Test.neg (fun q=>stretch q (a j) (b j))):=by
 simp only [stretch,mk_nand,mk_ngrow,mk_much,neg_const]
 have pos:=legal_truth.map (Lift.plot_map (fun x:ℝ=>0<x) u)
 exact (legal_either.map (legal_const.map (legal_not.map pos))).app
  ((legal_either.map ((legal_much.map v).app u)).app ((legal_much.map u).app v))
include u v W H X
set_option maxHeartbeats 850000 in
private lemma elig105 (A:Plot s) (z:Archive) (p:Nat.Primes) (d:ℤ) (ξ:Hy ℝ):
 Plot (fun j=>Whisk.Test.neg (fun q=>Eligible z ⟨p,a j,b j⟩ q ξ d (w j) (h j) (x j) (s j))):=by
 have m:=legal_auto ((HPrime.num (std p))^d) I
 have l:=legal_auto (1:Hy ℝ) I
 have t:=Lift.plot_map Stamp.toBand A
 have e:=eq105 (Lift.plot_map Band.a t) (PV.mul u m)
 have f:=eq105 (Lift.plot_map Band.b t) (PV.mul v m)
 have k:=((Aperture.legal_Fits z.main).map (pc105 (p:=p) u v W H)).app A
 have r:=legal_truth.map (Lift.plot_map₂ (fun x y:ℝ=>x<y) u v)
 have i:=le105 v (PV.mul (legal_auto (2:Hy ℝ) I) u)
 simp only [Eligible,mk_nand,mk_ngrow,mk_much]
 let n:=legal_either
 have v₁:=(n.map (legal_const.map (legal_not.map r))).app (legal_const.map (legal_not.map i))
 have v₂:=(n.map (legal_const.map (legal_not.map f))).app (ns105 (Lift.plot_map Stamp.t A) l)
 have v₃:=(n.map ((n.map (legal_const.map (legal_not.map e))).app v₂)).app (legal_const.map (legal_not.map k))
 have v₄:=(n.map (ns105 H l)).app ((n.map ((legal_much.map l).app X)).app v₃)
 exact (n.map ((n.map (ns105 u l)).app v₁)).app
  ((n.map (ns105 (PV.log (PV.div v u)) (legal_auto ξ I))).app ((n.map (ns105 W l)).app v₄))
set_option maxHeartbeats 1200000 in
private lemma seek105 (C:Plot c) (F:Cab z) (p:Nat.Primes) (ω:Hy ℝ):
 Plot (fun i=>Whisk.Test.mk (fun q=>∃ j,let r:Grove:=⟨p,a i,b i⟩;let s:=play r j
   s.ell=r.ell∧ ω⁻¹≤ s.a∧ s.a≤ ω∧ s.t=s.a*s.ell∧ AlmostLE q
   (probe F (r.pane (w i) (h i)) s (x i)).val (c i))):=by
 simp only [mk_some]
 apply ((Whisk.Test.legal_some.map (legal_auto (HFin horizonN) I)).app
   (legal_auto (inferInstance:Testable (HFin horizonN)) I)).app
 refine plot_fun fun J r j hJ=>?_
 have a':=u.reindex r
 have b':=v.reindex r
 have e:=PV.log (PV.div b' a')
 have m:Plot (fun i=>pitches (HPrime.num (std p)) (hval (j i))):=
   Lift.plot_map (fun t:ℝ×ℕ=>t.1^((Denumerable.eqv ℤ).symm t.2))
    (Lift.plot_map₂ Prod.mk (legal_auto (HPrime.num (std p)) J) (NSA.P743Read.indexLeg.map hJ))
 have t:Plot (fun i=>play ⟨p,a (r i),b (r i)⟩ (j i)):=
   Lift.plot_map (fun t:(ℝ×ℝ)×ℝ=>Function.invFun (fun s:Stamp=>(s.a,s.b,s.t)) (t.1.1,t.1.2,t.2))
    (Lift.plot_map₂ Prod.mk (Lift.plot_map₂ Prod.mk (PV.mul a' m) (PV.mul b' m)) (PV.mul (PV.mul a' e) m))
 have U:=Lift.plot_map Stamp.toBand t
 have l:=Lift.plot_map Band.ell U
 have d:=Lift.plot_map Band.a U
 have q:=(((legal_probe F).map ((pc105 (p:=p) u v W H).reindex r)).app t).app (X.reindex r)
 have g:⊥<z.main.G:=z.main.gaps.1.trans (z.main.ur.trans z.main.rG)
 have z₀:=(Whisk.Test.legal_le.map ((Whisk.legal_res g).map q)).app (Whisk.legal_flake.map (C.reindex r))
 simp only [mk_and,mk_le]
 let n:=legal_both
 have k:=(n.map (legal_const.map (eq105 (Lift.plot_map Stamp.t t) (PV.mul d l)))).app z₀
 exact (n.map (legal_const.map (eq105 l e))).app
  ((n.map (legal_const.map (le105 (legal_auto (ω⁻¹) J) d))).app
   ((n.map (legal_const.map (le105 d (legal_auto ω J)))).app k))
end
set_option maxHeartbeats 1600000 in
lemma ask_whisk (i:ℤ) (ω:(fixed Real)) (k:Ask F p i ω 2):
  ∀ᶠ q in Swell,Ask F p i ω q:=by
 dsimp only [Ask]
 iterate 6 apply swPair
 apply swIntro
 intro f
 refine Whisk.overspill ?_ (fun j=>k _ _ _ _ _ _ _)
 rw [mk_all]
 apply (Whisk.Test.legal_all.app (legal_auto ShelfGrid)).app (legal_auto (inferInstance:Testable ShelfGrid)) |>.app
 simp only [mk_imp]
 refine legal_fun fun I ii hi=>?_
 have y:=(legal_ieval_const f).map hi
 have C:=legal_isnd.map y
 have y:=legal_ifst.map y
 have A:=legal_isnd.map y
 have y:=legal_ifst.map y
 have X:=legal_isnd.map y
 have y:=legal_ifst.map y
 have H:=legal_isnd.map y
 have y:=legal_ifst.map y
 have W:=legal_isnd.map y
 have y:=legal_ifst.map y
 have v:=legal_isnd.map y
 have y:=legal_ifst.map y
 have u:=y
 have D:=elig105 u v W H X A z p i 1
 have t:=(((legal_pointer F).map (pc105 (p:=p) u v W H)).app A).app X
 have g:⊥<z.main.G:=z.main.gaps.1.trans (z.main.ur.trans z.main.rG)
 have n:=(Whisk.Test.legal_le.map (Whisk.legal_flake.map C)).app ((Whisk.legal_res g).map t)
 have m:=(legal_either.map n).app (seek105 u v W H X C F p ω)
 exact (legal_either.map D).app ((legal_either.map ((legal_much.map (legal_auto (1:Hy ℝ) I)).app C)).app m)
include o in
set_option synthInstance.maxSize 2048 in
lemma ask (hp:p∉ z.E.bad) (i:ℤ) {ω:(fixed Real)} (pω:0< ω) (hi:OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (1) (ω)):
  ∀ᶠ q in Swell,Ask F p i ω q:=by
 apply ask_whisk
 rintro α β w h x a c r₀ ⟨zone,ell,W,H,l,ha,f⟩ k
 have u:Step 1:=⟨zero_lt_one,Grow.refl _,Grow.refl _⟩
 have S:Stage F 1 1 ⟨p,α,β⟩:=⟨⟨u,u⟩,o.bright,hp,zone,ell⟩
 exact o.large S W H l k pω hi ha f
set_option synthInstance.maxSize 2048 in
def lower (x:(fixed Real)):=2*x^2- 4*|x|^3
set_option synthInstance.maxSize 2048 in
def Reads (F:Cab z) (p:Nat.Primes) (i:ℤ) (ξ q:(fixed Real)):=
 ∀ α β w h x a,
  let r:Grove:=⟨p,α,β⟩
  Eligible z r q ξ i w h x a→
   OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (q) (lower x) ((pointer F (r.pane w h) a x).val)
set_option synthInstance.maxSize 2048 in
private lemma lowerLegal105:Legal lower:=by
 refine legal_fun fun I _ X=>?_
 exact PV.sub (PV.mul (legal_auto (2:Hy ℝ) I) (Lift.plot_map (fun x:ℝ=>x^2) X))
  (PV.mul (legal_auto (4:Hy ℝ) I) (Lift.plot_map (fun x:ℝ=>x^3) (NSA.legal_abs.map X)))
set_option maxHeartbeats 490000 in
private lemma readTest105 {I:Probe} {a b w h x:I→Hy ℝ} {s:I→Slot}
  (u:Plot a) (v:Plot b) (W:Plot w) (H:Plot h) (X:Plot x)
  (A:Plot s) (F:Cab z) (p:Nat.Primes) (i:ℤ) (ξ:Hy ℝ):
  Plot (fun j=>Whisk.Test.mk (fun q=>
   Eligible z ⟨p,a j,b j⟩ q ξ i (w j) (h j) (x j) (s j)→
   OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE q (lower (x j))
    (pointer F ((Grove.mk p (a j) (b j)).pane (w j) (h j)) (s j) (x j)).val)):=by
 simp only [Whisk.Test.mk_imp,Whisk.Test.mk_le]
 have D:=elig105 u v W H X A z p i ξ
 have t:=(((legal_pointer F).map (pc105 (p:=p) u v W H)).app A).app X
 have g:⊥<z.main.G:=z.main.gaps.1.trans (z.main.ur.trans z.main.rG)
 have l:=lowerLegal105.map X
 exact (legal_either.map D).app ((Whisk.Test.legal_le.map (Whisk.legal_flake.map l)).app ((Whisk.legal_res g).map t))
set_option maxHeartbeats 800000 in
private lemma readSwell105 {i} (k:Reads F p i ξ 2):
  ∀ᶠ q in Swell,Reads F p i ξ q:=by
 dsimp only [Reads]
 iterate 5 apply swPair
 apply swIntro
 intro f
 refine Whisk.overspill ?_ (fun j=>k
  (ifst (ifst (ifst (ifst (ifst (f j))))))
  (isnd (ifst (ifst (ifst (ifst (f j))))))
  (isnd (ifst (ifst (ifst (f j)))))
  (isnd (ifst (ifst (f j))))
  (isnd (ifst (f j))) (isnd (f j)))
 rw [mk_all]
 apply (Whisk.Test.legal_all.app (legal_auto ShelfGrid)).app (legal_auto (inferInstance:Testable ShelfGrid)) |>.app
 refine legal_fun fun I ii hi=>?_
 have y:=(legal_ieval_const f).map hi
 have A:=legal_isnd.map y
 have y:=legal_ifst.map y
 have X:=legal_isnd.map y
 have y:=legal_ifst.map y
 have H:=legal_isnd.map y
 have y:=legal_ifst.map y
 have W:=legal_isnd.map y
 have y:=legal_ifst.map y
 have v:=legal_isnd.map y
 have y:=legal_ifst.map y
 have u:=y
 exact readTest105 u v W H X A F p i ξ
lemma reads_whisk {i} (k:Reads F p i ξ 2):
 ∀ᶠ ε in Slow,Reads F p i ξ ε⁻¹:=readSwell105 k
omit [PlaceAPI] in
set_option synthInstance.maxSize 2048 in
lemma Eligible.stretch {i w h x a} (e:Eligible z r 2 ξ i w h x a) (tiny:OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (ξ) (1)):
  Eligible z r ξ⁻¹ 1 i w h x a:=by
 rcases e with ⟨⟨A,b,d⟩,L,W,H,l,⟨m,n,T⟩,f⟩
 have mv {x:Hy ℝ} (k:Oath.stretch 2 x 1):Oath.stretch ξ⁻¹ x 1:=
  ⟨k.1,k.2.1.weaken,k.2.2.weaken⟩
 have z₀:=L.2.1.nonzero L.1.ne'
 have u:Grow ξ⁻¹ 1 ξ:=by
  simpa only [inv_mul_cancel₀ z₀,one_mul] using (Grow.base_of_le (le_refl |ξ⁻¹|)).mul (Grow.refl ξ)
 exact ⟨⟨mv A,b,d⟩,⟨L.1,(L.2.1.trans (Much.grow tiny)).weaken,u.trans L.2.2.weaken⟩,mv W,mv H,
  l.weaken,⟨m,n,mv T⟩,f⟩
end Oath
end OAI.NumberTheory.RankCircuits.Por
end
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square NSA Growth ScaleSeq
set_option synthInstance.maxSize 2048 in
def sceneOf (p:Hy Production):Hy Scenery:=(mapH (p) (fun p=> p.toScenery))
set_option synthInstance.maxSize 2048 in
structure Playhouse where
 p:Hy Production
 size:StageLimits (snapshot (sceneOf p))
 runs (v:View):Runnable (frameOf p) v.level logHorizonCore
 width:(mapH (p) (fun p=> p.dial.width))≤ StageSize.rolls
 pad:(mapH (p) (fun p=> p.pad))= EjN 14
 bits:(mapH (p) (fun p=> p.bits))+1= Ejbits 30
 l:(mapH (p) (fun p=> p.dial.I.l))= EjN 15
 L:(mapH (p) (fun p=> p.dial.I.L))= Ej 16
 mill:FQ.Delivery
namespace Playhouse
open NSA.Pin21
variable (z:Playhouse) (v:View)
set_option synthInstance.maxSize 2048 in
abbrev sound:Soundstage:=
 ⟨snapshot (sceneOf z.p),z.size⟩
set_option synthInstance.maxSize 2048 in
abbrev raw:=z.sound.raw v
set_option synthInstance.maxSize 2048 in
abbrev finish:=z.sound.finish
set_option synthInstance.maxSize 2048 in
abbrev showing:Performance:=
 ⟨z.p,v.level,logHorizonCore,z.runs v⟩
set_option synthInstance.maxSize 2048 in
abbrev input:FQ.Input:=(z.showing v).input
set_option synthInstance.maxSize 2048 in
abbrev zoom:FQ.Zoom (z.input .mid):=
 ⟨View.high.level,(View.range .mid).2,(z.input .high).g_large⟩
set_option synthInstance.maxSize 2048 in
abbrev fuel:FQ.Yield (z.input v):=
 z.mill.gives _
set_option synthInstance.maxSize 2048 in
abbrev chute:
  FQ.Chute z.zoom (z.fuel .mid).toMill (z.fuel .high).toMill:=
 z.mill.chute _
set_option synthInstance.maxSize 2048 in
theorem bounds:
   (z.showing v).pad= EjN 14∧ (z.showing v).width≤ StageSize.rolls:=
 ⟨z.pad,z.width⟩
set_option synthInstance.maxSize 2048 in
instance airy:(z.showing v).Airy:=by
 constructor
 obtain ⟨a,b⟩:=z.bounds v
 have c:1≤ (z.showing v).width:=(pad_bounds z.p (fun P=>P.pad)
  (fun P=>P.dial.width) (fun P=>P.stage.ratio_ge) (fun P=>P.dial.width_ge)).2
 rw [Performance.volume_eq,a,EjN_cast]
 change v.level.Mod _
 have e:EjS 14<EjS 17:=fun k=>Ej_gap (by decide:14<17)
  (Grow.change (Grow.change (EjS_cmp 17).2 k) (EjS_cmp 14).1)
 have f:StageSize.floorG≤EjS 17:=by
  apply Scale.of_le.mpr
  have t:=(Slack_growth 600000000).2.2.1
  rw [Slack_zero,←Ej_zero] at t
  exact Grow.change (Grow.base_of_le (by
   rw [abs_of_pos (Slack_positive _),abs_of_pos (zero_lt_two.trans_le (Ej_two_le 17))]
   exact t.trans (Ej_trigger 17).1)) (EjS_cmp 17).2
 have q:QS 500000000<StageSize.floorG:=by
  apply lt_trans (QS_strictMono (by decide:500000000<509999999))
  exact fun e=>Q_Slack_gap _ (Grow.change (Grow.change (SlackS_cmp _).2 e) (QS_cmp _).1)
 rw [show (StageSize.rolls:fixed ℝ)=Q 500000000 from QN_cast _] at b
 exact Scale.Mod.mul (Scale.Mod.mono (EjS_cmp 14).2 (e.le.trans v.range.1))
  (Scale.Mod.of_between (Scale.Mod.mono (QS_cmp 500000000).2 (q.le.trans (f.trans v.range.1)))
   (zero_le_one.trans c) b)
set_option synthInstance.maxSize 2048 in
theorem coin:
  (z.input v).l= Ej 15∧ (z.input v).L= Ej 16:=by
 rw [← EjN_cast 15, ← z.l, ← z.L]
 refine (ask (ad start z.p) _).use ?_
 rintro ⟨_,P⟩
 exact ⟨rfl,rfl⟩
end Playhouse
end OAI.NumberTheory.EllipticRank.Casting
end
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting.Performance
open OAI.NumberTheory.RankCircuits NSA Growth
open Gate Gems Arrow
variable (z:Performance)
open HX NSA.Pin21
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 650000 in
def env:(fixed Housing.Env):=(mapH (z.p) (fun P=> P.dial.toEnv))
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 650000 in
def stock:Housing.Stencil.Stocks z.env:=by
 refine (im (view105 z) _).pick ?_
 rintro ⟨_,P⟩
 exact P.stock
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 650000 in
def Table:=Housing.Stencil.Tables z.env z.stock
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 650000 in
def Scalar:=Housing.Stencil.Scalars z.env z.stock
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 650000 in
def Valid (a:z.Table):=Housing.Stencil.Valid z.env z.stock a
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 650000 in
def Admits (a:z.Scalar):=Housing.Stencil.Admits z.env z.stock a
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 650000 in
def Ready (tol:(fixed Real)) (a:z.Table):=
 Housing.Stencil.ReadyAt z.env z.stock tol a
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 650000 in
theorem ready_valid {tol a} (h:z.Ready tol a):z.Valid a:=by
 revert h
 refine (ask (ad (ad (view105 z) tol) a) _).use ?_
 rintro ⟨⟨⟨_,P⟩,tol⟩,a⟩ h
 exact h.gate
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 650000 in
def U:NSA.Obj.{0}:=(tyH (z.p) (fun P=> P.U))
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 650000 in
def Mark:NSA.Obj.{0}:=(tyH (z.p) (fun P=> P.script.Mark))
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 650000 in
def full:z.Mark:=by
 refine (im (view105 z) _).pick ?_
 rintro ⟨_,P⟩
 exact .mask none
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 650000 in
def mask (u:z.U):z.Mark:=by
 refine (im (ad (view105 z) u) _).pick ?_
 rintro ⟨⟨_,P⟩,u⟩
 exact .mask (some u)
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 650000 in
def gate (a:z.Table):z.Mark:=by
 refine (im (ad (view105 z) a) _).pick ?_
 rintro ⟨⟨_,P⟩,a⟩
 exact .gate a
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 650000 in
def rate (x:z.Mark):(fixed Real):=by
 refine (im (ad (view105 z) x) _).pick ?_
 rintro ⟨⟨_,P⟩,x⟩
 exact P.frame.rate (.key (.mark x))
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 650000 in
def cost (x:z.Mark):(fixed Real):=by
 refine (im (ad (view105 z) x) _).pick ?_
 rintro ⟨⟨_,P⟩,x⟩
 exact P.frame.cost (.key (.mark x))
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 650000 in
theorem rate_gate (a):z.rate (z.gate a)= z.volume:=by
 refine (ask (ad (view105 z) a) _).use ?_
 rintro ⟨⟨_,P⟩,a⟩
 exact P.cast.quality.gate_rate _
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 650000 in
theorem cost_gate (a):z.cost (z.gate a)= 0:=by
 refine (ask (ad (view105 z) a) _).use ?_
 rintro ⟨⟨_,P⟩,a⟩
 exact P.cast.quality.gate_cost _
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 650000 in
theorem rate_full:z.rate z.full= z.volume+z.volume:=by
 refine (ask (view105 z) _).use ?_
 rintro ⟨_,P⟩
 exact P.cast.quality.fresh_rate.trans (Shape.vol_prod ..)
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 650000 in
theorem cost_full:z.cost z.full= 0:=by
 refine (ask (view105 z) _).use ?_
 rintro ⟨_,P⟩
 exact P.cast.quality.fresh_cost
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 650000 in
def Limit (u:z.U) (b:(fixed Real)):=
 pred (ad (ad (view105 z) u) b) (fun t=>t.1.1.2.script.Limit t.1.1.2.shard
  (t.1.1.2.script.item t.1.2) t.2)
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 650000 in
def Sharp (u:z.U):=
 ∃ b,z.Limit u b∧ (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE z.G.v b (z.rate (z.mask u)))
variable [z.Airy]
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 650000 in
def slot (s:z.Scalar):z.input.sig.Arr z.padWire z.padWire:=by
 refine (im (ad (view105 z) s) _).pick ?_
 rintro ⟨⟨_,P⟩,s⟩
 exact P.stage.slotMul P.shard s
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 650000 in
abbrev pairWire:=z.input.pair z.padWire z.padWire
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 650000 in
def note (x:z.Mark):z.input.Ore z.pairWire:=by
 refine (im (ad (view105 z) x) _).pick ?_
 rintro ⟨⟨_,P⟩,x⟩
 exact P.script.note P.shard x
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 650000 in
theorem fine_note (x):z.input.Fine (z.note x):=by
 have:z.input.countOre (z.note x)= 1:=by
  refine (ask (ad (view105 z) x) _).use ?_
  rintro ⟨⟨_,P⟩,x⟩
  simp [Script.note,Bundle.single,SlotList.ofFamily,SlotList.single,SlotList.size]
  exact Fintype.card_unique
 unfold FQ.Input.Fine
 rw [this]
 exact z.G.mod_one
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 650000 in
theorem norm_note (x):z.input.normOre (z.note x)= z.rate x:=by
 refine (ask (ad (view105 z) x) _).use ?_
 rintro ⟨⟨_,P⟩,x⟩
 simp [FQ.Frame.normOre,Script.note,Bundle.single,SlotList.total,SlotList.ofFamily,SlotList.single]
 erw [Finset.card_univ,Fintype.card_unique (α:=Unit)]
 simp
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 650000 in
theorem fee_note (x):z.input.feeOre (z.note x)= z.cost x:=by
 refine (ask (ad (view105 z) x) _).use ?_
 rintro ⟨⟨_,P⟩,x⟩
 simp [FQ.Frame.feeOre,Script.note,Bundle.single,SlotList.total,SlotList.ofFamily,SlotList.single]
 erw [Finset.card_univ,Fintype.card_unique (α:=Unit)]
 simp
end OAI.NumberTheory.EllipticRank.Casting.Performance
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Por
open Growth NSA St MeasureTheory Velo
open Square ScaleSeq Igneous Freeze HX HX.Obj Assembly
open Pas (Deck Across)
variable [PlaceAPI]
 {z:Archive} {F:Cab z} {ξ ε:(fixed Real)} {r:Grove}
open Filter
open scoped Whisk
namespace Oath
variable (o:Oath F) {p:Nat.Primes}
omit [PlaceAPI] in
set_option synthInstance.maxSize 2048 in
lemma threshold {q x y:(fixed Real)} (hx:OAI.NumberTheory.RankCircuits.Growth.Grow (2) (x) (1)) (hy:0≤ y)
   (k: ∀ c,OAI.NumberTheory.RankCircuits.Growth.Grow (q) (c) (1)→ OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (2) (c) (y)∨ OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (2) (x) (c)):
   OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (2) (x) (y):=by
 change AlmostLE 2 x y
 by_cases h:x≤y
 · exact AlmostLE.of_le h
 have a:=lt_of_not_ge h
 have b:Grow q ((x+y)/2) 1:=
   Grow.weaken ((K36.rise (by linarith) (show (x+y)/2≤x by linarith)).trans hx)
 rcases k _ b with j|j
 · have z:=AlmostLE.add (AlmostLE.add j j) (AlmostLE.refl (-y))
   convert z using 1<;> ring
 · have z:=AlmostLE.add (AlmostLE.add j j) (AlmostLE.refl (-x))
   convert z using 1<;> ring
set_option synthInstance.maxSize 2048 in
lemma pointer_nn (F:Cab z) (u:Aperture) (a) (x):0≤ (pointer F u a x).val:=
 sq_nonneg _
omit [PlaceAPI] in
private lemma lower105 {x:Hy ℝ} (l:Grow 2 x 1):Grow 2 (lower x) 1:=by
 have l₂:Grow 2 (2*x^2) 1:=by
  simpa using Grow.mul B35.twice (l.pow 2)
 have l₃:Grow 2 |x| 1:=(Grow.of_abs_le (abs_abs x).le).trans l
 have l₄:Grow 2 (4:Hy ℝ) 1:=by
  have h:=Grow.mul B35.twice B35.twice
  norm_num at h
  exact h
 have l₅:Grow 2 (-(4*|x|^3)) 1:=by
  apply Grow.trans (Grow.of_abs_le (abs_neg _).le)
  simpa using Grow.mul l₄ (l₃.pow 3)
 unfold lower
 rw [sub_eq_add_neg]
 exact Grow.add l₂ l₅
omit [PlaceAPI] in
set_option maxHeartbeats 650000 in
private lemma thick105 {z:Archive} {h:Hy ℝ} (H:stretch 2 h 1):Thick z (z.main.G.res h):=by
 have a:z.main.G.Mod h:=Grow.weaken H.2.1
 have i:z.main.G.Mod h⁻¹:=Grow.inv_bounded (Grow.weaken H.2.2)
 have r:=C38.ip a i H.1
 rw [Scale.res_inv a (C38.nz i H.1)] at r
 have d:z.main.u.Mod h:=Grow.weaken H.2.1
 have t:=(d.trans_much z.main.on_u.2).abs_lt
 rw [abs_of_pos H.1,abs_of_pos z.main.gaps.2.2.1] at t
 refine ⟨inv_pos.mp r,B35.res a (z.main.on_r.2.mono z.main.rG.le) t.le,?_⟩
 exact ((Foam.Matches.one _).iff_grow (Foam.Matches.of_res _ _ a)
  (Foam.Matches.ofNat _ 2) (fun t=>t (Grow.weaken H.2.2))).mpr H.2.2
variable [SQ.Passage] [SQ.PassagePlus]
include o
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1800000 in
lemma largeScale_read (hp:p∉ z.E.bad) (i:ℤ):
   ∀ᶠ ξ in Slow,Reads F p i ξ 2:=by
 obtain ⟨ω,m,j,k⟩:=(swell_pos.and (swell_inf.and o.lit.pearl)).exists
 have ask: ∀ᶠ ξ in Slow,Ask F p i ω ξ⁻¹:=o.ask hp i m j
 filter_upwards [ask,slow_tiny,slow_tiny' (show OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (ω⁻¹) (1) by
   exact fun w=>j (by simpa [m.ne'] using Grow.mul w (Grow.refl ω)))] with ξ v tiny top
 intro α β w h x a r e
 have L:=e.2.1
 have H:=e.2.2.2.1
 have l:=e.2.2.2.2.1
 refine threshold (q:=ξ⁻¹) (lower105 l) (pointer_nn F (r.pane w h) a x) ?_
 intro c hc
 rcases v α β w h x a c (e.stretch tiny) hc with g | ⟨j,same,u,d,t,g⟩
 · left; exact fun h=>g (Grow.weaken h)
 right
 let s:=play r j
 change s.ell= r.ell at same
 have v₁:Grow ξ⁻¹ 1 r.ell:=(e.stretch tiny).2.1.2.2
 have v₂:ω⁻¹≤r.ell:=by
   have z:=(Much.trans_grow top v₁).abs_lt
   rw [abs_of_pos (inv_pos.mpr m),abs_of_pos L.1] at z
   exact z.le
 have a' :Pearl ω s:=by
   refine ⟨?_,?_,u,d,t⟩
   · rw [same];exact v₂
   · rw [same];exact Grow.trans_much L.2.1 tiny
 have b:Thick z ((r.pane w h).depth z.main):=by
   rw [e.2.2.2.2.2.2.ok.depth]
   change Thick z (z.main.G.res h)
   exact thick105 H
 have lo:OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (2) (lower x) ((probe F (r.pane w h) s x).val):=
   k p hp s a' _ b x l
 refine AlmostLE.trans lo ?_
 change OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (ξ⁻¹) ((probe F (r.pane w h) s x).val) (c) at g
 exact fun h=>g (Grow.weaken h)
set_option synthInstance.maxSize 2048 in
def Spark (F:Cab z) (ξ ε:(fixed Real)):Prop:=
 ∀ p:Nat.Primes,p∉ z.E.bad→ ∀ i,Reads F p i ξ ε⁻¹
set_option synthInstance.maxSize 2048 in
lemma spark: ∀ᶠ ξ in Slow, ∀ᶠ ε in Slow,Spark F ξ ε:=by
 have k: ∀ᶠ ξ in Slow, ∀ p:Nat.Primes,p∉ z.E.bad→ ∀ i,Reads F p i ξ 2:=by
  refine eventually_countable_forall.mpr fun p=>
   eventually_countable_forall.mpr fun h=> eventually_countable_forall.mpr (o.largeScale_read h)
 filter_upwards [k] with ξ h
 exact eventually_countable_forall.mpr fun p=>
  eventually_countable_forall.mpr fun hp=> eventually_countable_forall.mpr fun i=>
   reads_whisk (h p hp i)
end Oath
end OAI.NumberTheory.RankCircuits.Por
end
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square NSA Growth HX
open NSA.Pin21
section Relabel
variable {G:Scale} {K:Sig G} {P P' :NSA.Obj.{0}}
 {m:HFinset P} {m' :HFinset P'}
 [G.Light m] [G.Light m'] {d d' :G.R}
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 850000 in
abbrev gaugeLike
  (g:QGauge G P m d K)
  (f:P'→ P)
  (h:P'=P) (hf: ∀ x,f x= itransport P' P h x)
  (marks: ∀ x,x∈ m'↔ f x∈ m)
  (e:d'=d):
  QGauge G P' m' d' K where
 C:=g.C
 H:=g.H
 red p:=g.red (f p)
 legal_red:=by
  have l:Legal f:=by
   subst P'
   have a:f=fun x=>x:=funext fun x=>(hf x).trans (itransport_eq _ _ rfl _)
   rw [a]
   exact legal_fun fun _ _ h=>h
  exact legal_fun fun _ _ h=>g.legal_red.map (l.map h)
 depth_nonneg:=e.symm ▸ g.depth_nonneg
 free_red mp _ _:=by rw [e]; exact g.free_red ((marks _).mp mp) _
 red_off mp _ U:=g.red_off (mt (marks _).mpr mp) U
 red_carries p:=g.red_carries (f p)
 δ:=g.δ
 δ_nonneg:=g.δ_nonneg
 lip:=g.lip
 lip_nonneg:=g.lip_nonneg
 ht:=g.ht
 ht_isWeight:=g.ht_isWeight
 ht_change:=g.ht_change
 ht_grade:=by
  subst P' d'
  have:f= fun x=> x:=by
   rw [funext hf]
   funext x
   exact itransport_eq _ _ rfl _
  subst f
  have:m'= m:=by
   revert marks
   refine (ask (ad (ad (ad start P) m) m') _).use ?_
   rintro ⟨⟨⟨_,P⟩,m⟩,n⟩ k
   exact Finset.ext k
  subst m'
  exact @g.ht_grade
end Relabel
namespace Playhouse
variable (z:Playhouse) (v:View)
open FQ NSA.Transfer NSA.Transfer.Prog NSA.ShelfModel
set_option synthInstance.maxSize 2048 in
def label (p:HPrime):(z.input v).P:=
 itransport hPrimes (z.input v).P (z.showing v).label.symm p
private lemma labelLeg105:Legal (z.label v):=by
 have aux (A B:NSA.Obj.{0}) (h:A=B):Legal (itransport A B h):=by
  subst B
  rw [show itransport A A rfl= fun x=>x from funext (itransport_eq _ _ rfl)]
  exact legal_fun fun _ _ h=>h
 exact aux _ _ _
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 850000 in
theorem label_mem (p:HPrime):
  p∈ (z.raw v).primes↔ z.label v p∈ (z.input v).marks:=by
 obtain ⟨j,X,h⟩:=exists_rep_hy z.p
 obtain ⟨t,P,e⟩:=(rep_std j Nat.Primes).exists_rep p
 have a:=h.reidx t
 have h₁:=models_push Unit (fun _=>Scenery) (fixed Scenery) Prog.empty (sceneOf z.p)
  (fun _=>()) _ models_empty (mapH_rep a (fun P:Production=>P.toScenery))
 have h₂:=models_push Unit (fun _=>Frame) (fixed Frame) Prog.empty (frameOf z.p)
  (fun _=>()) _ models_empty (mapH_rep a Production.frame)
 have k:Rep t.stage (z.input v).P (fun _=>Nat.Primes):=rep_readType (Σ _:Unit,Frame) (fun r=>Frame.Label r.2) _ _ h₂
 have u:Rep t.stage (z.raw v).primes (fun j=>(X (t j)).primes):=rep_read (Σ _:Unit,Scenery) (fun _=>Finset Nat.Primes) (fun r=>r.2.primes) _ (HFinset hPrimes) _ _ h₁
 have w:Rep t.stage (z.input v).marks (fun j=>(X (t j)).primes):=rep_read (Σ _:Unit,Frame) (fun r=>Finset (Frame.Label r.2)) (fun r=>Frame.labels r.2) _ (HFinset (z.input v).P) _ _ h₂
 have lift (A B:NSA.Obj.{0}) (l:A=B) (x:A) (h:Rep t.stage x P):Rep t.stage (itransport A B l x) P:=by
  subst B
  rw [itransport_eq]
  exact h
 exact (HFinset.rep_mem (rep_std t.stage Nat.Primes) u e).trans
  (HFinset.rep_mem k w (lift _ _ (z.showing v).label.symm p e)).symm
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 850000 in
theorem D_eq:(z.input v).D= 2*(z.raw v).bar:=by
 refine (ask (ad start z.p) _).use ?_
 rintro ⟨_,P⟩
 rfl
set_option synthInstance.maxSize 2048 in
theorem depth_eq:
  (z.raw v).G.res (z.input v).D= 2*(z.raw v).B:=by
 rw [z.D_eq]
 unfold Params.B
 have h:=(z.raw v).on_r.2.mono (z.raw v).rG.le
 rw [Scale.res_mul (B35.twoMod _) h,Scale.res_ofNat]
set_option synthInstance.maxSize 2048 in
instance fin:HFinite z.sound.L:=z.sound.fin
set_option synthInstance.maxSize 2048 in
instance ne:Nonempty z.sound.L:=z.sound.nonempty
set_option synthInstance.maxSize 2048 in
instance test:Testable z.sound.L:=z.sound.test_L
set_option synthInstance.maxSize 2048 in
instance light_r:StageSize.R.Light z.sound.primes:=(z.raw .mid).r_small
set_option synthInstance.maxSize 2048 in
instance light_u:StageSize.U.Light z.sound.primes:=(z.raw .mid).small
set_option synthInstance.maxSize 2048 in
instance primes_light:(z.raw v).G.Light (z.raw v).primes:=(z.raw v).g_small
set_option synthInstance.maxSize 2048 in
instance marks_light:(z.input v).G.Light (z.input v).marks:=(z.input v).marks_light
set_option synthInstance.maxSize 2048 in
instance:(z.showing .high).Airy:=z.airy _
set_option synthInstance.maxSize 2048 in
instance:(z.input .high).G.Light (z.input .high).marks:=z.marks_light _
set_option synthInstance.maxSize 2048 in
instance:(z.raw .high).G.Light (z.raw .high).primes:=z.primes_light _
set_option synthInstance.maxSize 2048 in
instance:(z.showing .mid).Airy:=z.airy _
set_option synthInstance.maxSize 2048 in
instance:(z.input .mid).G.Light (z.input .mid).marks:=z.marks_light _
set_option synthInstance.maxSize 2048 in
instance:(z.raw .mid).G.Light (z.raw .mid).primes:=z.primes_light _
set_option synthInstance.maxSize 2048 in
instance:StageSize.floorG.Light z.sound.primes:=z.finish.g_small
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 850000 in
abbrev gauge:
  QGauge (z.raw v).G hPrimes (z.raw v).primes (2*(z.raw v).B) (z.input v).sig:=
 gaugeLike (z.fuel v).toQGauge (z.label v) (z.showing v).label.symm (fun _=>rfl)
  (z.label_mem v) (z.depth_eq v).symm
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 850000 in
abbrev pairing:
  Low.Pairing (z.gauge v).C (z.gauge v).H (@(z.gauge v).red) (@(z.gauge v).ht) where
 cold:=(z.fuel v).compiler.cold
 hot:=(z.fuel v).compiler.hot
 price:=(z.fuel v).compiler.price
 reduce:=by
  intro I P d a g p U ig la lp fast
  exact (z.fuel v).compiler.reduce g (z.label v∘ p) ig la (legal_fun fun _ _ h=>(z.labelLeg105 v).map (lp.map h)) fast
set_option synthInstance.maxSize 2048 in
example:HFinite (z.raw v).L:=inferInstance
set_option synthInstance.maxSize 2048 in
example:Testable (z.raw v).L:=inferInstance
set_option synthInstance.maxSize 2048 in
example:(z.raw v).r.Light (z.raw v).primes:=inferInstance
set_option synthInstance.maxSize 2048 in
example:Testable (z.input v).loc:=inferInstance
set_option synthInstance.maxSize 2048 in
example:(z.showing v).Airy:=inferInstance
set_option synthInstance.maxSize 2048 in
example:(z.gauge v).H.Rolls:=inferInstance
set_option synthInstance.maxSize 2048 in
example:Legal (@(z.gauge v).red):=(z.gauge v).legal_red
set_option synthInstance.maxSize 2048 in
example:(ScaleSeq.EjS 50).Light z.sound.primes:=inferInstance
set_option synthInstance.maxSize 2048 in
example:(z.raw .high).G.Light (z.raw .high).primes:=inferInstance
set_option synthInstance.maxSize 2048 in
example:(z.input .high).G.Light (z.input .high).marks:=inferInstance
set_option synthInstance.maxSize 2048 in
example:(z.showing .high).Airy:=inferInstance
set_option synthInstance.maxSize 2048 in
example:(z.gauge .high).H.Rolls:=inferInstance
set_option synthInstance.maxSize 2048 in
example:Legal (@(z.gauge .high).red):=(z.gauge .high).legal_red
set_option synthInstance.maxSize 2048 in
theorem δ:(z.gauge v).δ= v.level.res ((ScaleSeq.Ej 15)⁻¹):=by
 change (z.fuel v).δ= (z.input v).G.res _
 rw [(z.fuel v).δ_eq,(z.input v).d_eq,(z.coin v).1]
set_option synthInstance.maxSize 2048 in
theorem lip:(z.gauge v).lip= v.level.res (ScaleSeq.Ej 16):=by
 change (z.fuel v).lip= (z.input v).G.res _
 rw [(z.fuel v).lip_eq,(z.coin v).2]
end Playhouse
end OAI.NumberTheory.EllipticRank.Casting
end
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting.Performance
open OAI.NumberTheory.RankCircuits NSA Growth
open Gate Gems Arrow
open HX Obj
variable (z:Performance) [z.Airy] (m:FQ.Mill z.input)
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 650000 in
instance (z:Performance):(no_index z.G).Light z.input.marks:=z.input.marks_light
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 650000 in
def inscription (x:z.Mark):m.C.Zone z.pairWire:=
 m.useOre _ (z.fine_note x)
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 650000 in
theorem legal_inscription:Legal (z.inscription m):=by
 have l:Legal z.note:=by
  refine legal_fun fun J _ h=>?_
  apply NSA.Transfer.Prog.plot_read
  exact NSA.Transfer.Prog.plot_push _ _ (legal_auto _ J) h
 exact legal_fun fun J x h=>((m.legal_useOre.map (legal_auto z.pairWire J)).app (l.map h)).app
  (plot_proof (fun i=>z.fine_note (x i)))
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 650000 in
theorem dim_inscription (x):
  (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq z.G.v (z.rate x) ((z.inscription m x).dim.val)):=by
 rw [← z.norm_note x]; exact m.dim_ingot (z.fine_note x)
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 650000 in
theorem ht_inscription (x):
  (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE z.G.v ((m.ht (z.inscription m x)).val) (z.cost x)):=by
 rw [← z.fee_note x]; exact m.ht_ingot (z.fine_note x)
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 650000 in
def hall:m.C.Obj:=
 ((z.inscription m z.full).image (@Knobs.fst z.input.knobs z.padWire z.padWire)).obj
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 650000 in
theorem cap (U:m.C.Zone z.padWire):
  U.dim≤ z.G.res z.volume:=by
 rw [← z.pad_sz]; exact m.vol_bound _
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 650000 in
private theorem hallVol:
  (z.hall m).num.dim= z.G.res z.volume:=by
 let U:=z.inscription m z.full
 let Y:=U.image (@Knobs.snd z.input.knobs z.padWire z.padWire)
 have vd:U.dim= z.G.res z.volume+ z.G.res z.volume:=by
  have:=z.dim_inscription m z.full
  rw [rate_full] at this
  have h:z.G.Mod z.volume:=z.dimensions.2.2.2
  exact (Scale.res_eq this).symm.trans (Scale.res_add h h)
 refine (z.cap m _).antisymm ?_
 have h:U≤ (z.hall m).num.prod Y:=by
  intro t a ha
  exact Zone.mem_prod.mpr ⟨Zone.act_mem_image _ ha,Zone.act_mem_image _ ha⟩
 have h:=Zone.dim_mono h
 have d:=Zone.dim_prod (z.hall m).num Y
 exact le_of_add_le_add_right (vd.ge.trans ((h.trans_eq d).trans (add_le_add le_rfl (z.cap m Y))))
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 650000 in
instance:(z.hall m).Whole where
 den:=rfl
 le V:=by
  rw [← sup_eq_left]
  symm
  apply Zone.eq_of_le_of_dim_ge le_sup_left
  rw [hallVol]; exact z.cap m _
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 650000 in
theorem dim_hall:
 (z.hall m).dim= z.G.res z.volume:=(Lucid.dim _).trans (z.hallVol m)
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 650000 in
theorem ht_hall:
  m.ht (z.hall m).num= 0:=by
 apply (m.ht_isWeight.nonneg _).antisymm'
 apply (m.ht_isWeight.image_le ..).trans
 have:=z.ht_inscription m z.full
 rw [cost_full] at this
 have h:=(Scale.res_le_iff (Scale.R.mod (m.ht (z.inscription m z.full))) z.G.mod_zero).mpr this
 rwa [Scale.res_val,Scale.res_zero] at h
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 650000 in
def line (x:z.Mark):(Du (z.hall m)).Sub:=
 (Du (z.hall m)).subzone (z.inscription m x)
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 650000 in
theorem legal_line:Legal (z.line m):=by
 exact legal_fun fun _ _ h=>(z.legal_inscription m).map h
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 650000 in
theorem zone_line (x):
 (z.line m x).zone= m.ingot (z.note x):=rfl
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 650000 in
theorem dim_line (x):
  (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq z.G.v (z.rate x) ((z.line m x).dim.val)):=by
 rw [Sub.dim_zone]; exact z.dim_inscription m x
end OAI.NumberTheory.EllipticRank.Casting.Performance
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Por
open Growth NSA St MeasureTheory Velo
open Square ScaleSeq Igneous Freeze HX HX.Obj Assembly
open Pas (Deck Across)
variable [PlaceAPI]
 {z:Archive} {F:Cab z} {ξ ε:(fixed Real)} {r:Grove}
set_option synthInstance.maxSize 2048 in
structure Take (F:Cab z) (ξ ε:(fixed Real)):Prop extends Span F ξ ε where
 narrow:OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (ξ) (1)
 bright:Bright z
 pulse:F.Pulse
 tone:F.Tone ξ ε
 spark:Oath.Spark F ξ ε
open Filter
set_option synthInstance.maxSize 2048 in
theorem Oath.take [SQ.Passage] [SQ.PassagePlus] (o:Oath F):
  ∀ᶠ ξ in Slow, ∀ᶠ ε in Slow,Take F ξ ε:=by
 have ok: ∀ᶠ x in Slow,Step x:=by
  filter_upwards [slow_lt (QS 1000) (bot_le.trans_lt (QS_strictMono (by decide:0<1000))),slow_pos,slow_tiny] with x h p t
  have d:(QS 1000).Mod x⁻¹:=Grow.base_of_le ((Grow.trans_much (Grow.base_of_le le_rfl) h).abs_lt.le)
  have e:=Grow.mul (Grow.change d (QS_cmp 1000).1) (Grow.refl x)
  rw [inv_mul_cancel₀ p.ne',one_mul] at e
  exact ⟨p,Much.grow t,e⟩
 filter_upwards [ok,slow_tiny,o.spark] with ξ p n k
 filter_upwards [ok,o.lit.tone n,k] with ε e y s
 exact ⟨⟨p,e⟩,n,o.bright,o.pulse,y,s⟩
namespace Take
variable (t:Take F ξ ε)
 {a:Slot} {x y:(fixed Real)} {u v:ℝ}
include t
set_option synthInstance.maxSize 2048 in
lemma stage (g:r.prime∉ z.E.bad) (w:r.Well ξ):Stage F ξ ε r:=
 ⟨t.toSpan,t.bright,g,w.zone t.narrow,w.2.2⟩
set_option synthInstance.maxSize 2048 in
lemma treble (ha:Sector ξ ε a):Treble ξ a:=by
 have u {x} (e:Step x):(QS 80000).Mod x⁻¹:=
  Grow.change (Grow.inv_bounded e.2.2) (Scale.Mod.mono (QS_cmp 1000).2
   (QS_strictMono.monotone (by decide:1000≤80000)))
 exact ⟨ha.good t.e.2.1 (u t.e) (u t.xi),ha.1.2,ha.2.1.2.1⟩
set_option synthInstance.maxSize 2048 in
lemma chord (ha:Sector ξ ε a) (hx:HasSt x u) (hy:HasSt y v):
  HasSt ((t.wave a x).nd (t.wave a y)^ 2) (2*(u-v)^2):=by
 rw [t.dart,t.dart,sq_scale _ _ t.e.1]
 exact t.tone.dart_sq (t.treble ha) hx hy
set_option synthInstance.maxSize 2048 in
lemma tail (ha:Sector ξ ε a) (hx:HasSt x u) (hy:HasSt y v) (k:ℝ):
  HasSt ((t.wave a x).ntail (t.wave a y) (z.main.G.ofReal k))
   (Normal.tail (Real.sqrt 2* |u-v|) k):=by
 rw [t.dart,t.dart]
 rw [← Scale.res_std,tail_scale _ _ t.e.1 _ ((z.main.G.mod_std k).mul (Grow.weaken t.e.2.1))]
 exact t.tone.dart_tail (t.treble ha) hx hy (.of_std k)
variable (S:Stage F ξ ε r)
set_option synthInstance.maxSize 2048 in
lemma cruise:S.Cruise (Real.sqrt 2):=by
 refine ⟨Real.sqrt_nonneg _,t.pulse,?_⟩
 intro i a x ha l
 have h:=t.chord (S.sector ha) (has_sts l) HasSt.zero
 rw [t.wave_zero (S.sector ha),sub_zero] at h
 rw [mul_pow,Real.sq_sqrt (by norm_num:(0:ℝ)≤ 2)]
 exact AlmostEq.le h
set_option synthInstance.maxSize 2048 in
lemma slope (l:OAI.NumberTheory.RankCircuits.Growth.Grow (2) (x) (1)):HasSt (Oath.lower (x*ε)/ε^2) (2*(sts x)^2):=by
 have e:Oath.lower (x*ε)/ε^2= 2*x^2- 4*|x|^3*ε:=by
  unfold Oath.lower
  rw [abs_mul,abs_of_pos t.e.1,div_eq_iff (pow_ne_zero _ t.e.1.ne')]
  ring
 rw [e]
 apply AlmostEq.trans _ (HasSt.mul (.ofNat 2) ((has_sts l).pow 2))
 change Much 2 (2*x^2- 4*|x|^3*ε- 2*x^2) 1
 rw [sub_right_comm,sub_self,zero_sub]
 have l₁:Grow 2 |x| 1:=(Grow.of_abs_le (abs_abs x).le).trans l
 have a:Grow 2 (4:Hy ℝ) 1:=by
  have h:=Grow.mul B35.twice B35.twice
  norm_num at h
  exact h
 refine Grow.trans_much ?_ t.tone.tiny
 apply Grow.trans (Grow.of_abs_le (abs_neg _).le)
 simpa using (a.mul (l₁.pow 3)).mul (Grow.refl ε)
set_option synthInstance.maxSize 2048 in
theorem rect_pace {w h} (W:Size w ε) (H:Size h ε) (i:ℤ) (l:OAI.NumberTheory.RankCircuits.Growth.Grow (2) (x) (1)):
   (S.rect W H).pace (Token.tap i x l)= 2*(sts x)^2:=by
 have q:=t.cruise S
 apply le_antisymm
 · simpa only [mul_pow,Real.sq_sqrt (by norm_num:(0:ℝ)≤ 2)] using q.rect_pace l i W H
 obtain ⟨a',ha,f,_⟩:=S.fitting W H i
 have k:Oath.Eligible z r ε⁻¹ ξ i w h (x*ε) a' :=by
   have mv {y z} (a:Size y z):Oath.stretch ε⁻¹ y z:=⟨a.1,a.2.1.weaken,a.2.2.weaken⟩
   have f₁:Grow ε⁻¹ 1 ε:=by
    simpa only [inv_mul_cancel₀ t.e.1.ne',one_mul] using (Grow.base_of_le (le_refl |ε⁻¹|)).mul (Grow.refl ε)
   have me {y} (a:Size y ε):Oath.stretch ε⁻¹ y 1:=
    ⟨a.1,(a.2.1.trans t.e.2.1).weaken,f₁.trans a.2.2.weaken⟩
   refine ⟨⟨mv S.zone.1,S.zone.2⟩,mv S.arc,me W,me H,?_,⟨ha.1,ha.2.1,me ha.2.2⟩,f⟩
   simpa using Grow.weaken (l.mul t.e.2.1)
 apply ((t.slope l).le (q.pointer_st l i W H ha f)).mpr
 have g:OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (ε⁻¹) (Oath.lower (x*ε)) ((pointer F (r.pane w h) a' (x*ε)).val):=
   t.spark _ S.good i _ _ _ _ _ _ k
 rw [div_eq_mul_inv,div_eq_mul_inv]
 have j:=AlmostLE.mul_right_nonneg g (inv_nonneg.mpr (sq_nonneg ε)) (by
   rw [←inv_pow]
   simpa using (Grow.base_of_le (le_refl |ε⁻¹|)).pow 2)
 exact fun x=>j (Grow.weaken x)
end Take
end OAI.NumberTheory.RankCircuits.Por
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square
namespace Scenery
open Real NumberField DeskTheory
variable (z:Scenery)
def Rings (s:Stamp):Prop:=2*z.trim< s.ell
lemma trim_nn:0≤z.trim:=by unfold trim;positivity
set_option maxRecDepth 6000 in
lemma rings_mono {s t:Stamp} (l:s≤ t) (r:z.Rings s):z.Rings t:=by
 obtain ⟨a,b⟩:=Band.subset_iff.mp l.1
 apply r.trans_le
 rw [Band.ell_eq,Band.ell_eq]
 exact sub_le_sub (log_le_log s.pos' b) (log_le_log t.pos a)
set_option maxRecDepth 6000 in
def core (s:Stamp) (h:z.Rings s):Stamp where
 a:=s.a*exp z.trim
 b:=s.b/exp z.trim
 pos:=mul_pos s.pos (exp_pos _)
 lt:=by
  rw [←log_lt_log_iff (mul_pos s.pos (exp_pos _)) (div_pos s.pos' (exp_pos _)),
   log_mul s.pos.ne' (exp_pos _).ne',log_div s.pos'.ne' (exp_pos _).ne',log_exp]
  rw [Rings,Band.ell_eq] at h;linarith
 t:=s.t
 t_pos:=s.t_pos
 b_le:=by
  have e:=one_le_exp z.trim_nn
  refine (div_le_self s.pos'.le e).trans (s.b_le.trans ?_)
  rw [←mul_assoc]
  exact le_mul_of_one_le_right (mul_nonneg (by norm_num) s.pos.le) e
set_option maxRecDepth 6000 in
lemma core_le {s} (h:z.Rings s):z.core s h≤ s:=
 ⟨Band.subset_iff.mpr
   ⟨le_mul_of_one_le_right s.pos.le (one_le_exp z.trim_nn),
    div_le_self s.pos'.le (one_le_exp z.trim_nn)⟩,le_rfl⟩
set_option maxRecDepth 6000 in
lemma core_mono {s t hs ht} (l:s≤ t):z.core s hs≤z.core t ht:=
 let ⟨a,b⟩:=Band.subset_iff.mp l.1
 ⟨Band.subset_iff.mpr
   ⟨mul_le_mul_of_nonneg_right a (exp_pos _).le,
    div_le_div_of_nonneg_right b (exp_pos _).le⟩,l.2⟩
set_option maxRecDepth 6000 in
lemma core_ell {s} (h:z.Rings s):(z.core s h).ell= s.ell-2*z.trim:=by
 rw [Band.ell_eq,Band.ell_eq]
 unfold core
 rw [log_div s.pos'.ne' (exp_pos _).ne',log_mul s.pos.ne' (exp_pos _).ne',log_exp]
 ring
set_option maxRecDepth 6000 in
def Hears {α:Type} (d:Desk z.theater.P α) (s:Stamp) (f:α→z.Rod):Prop:=
 ∀h σ i,d.Tagged (Frost.entry z.n (z.core s h) σ) (fun a=>f a i)
def Soft (x:ℝ) (r:z.Rod):Prop:=
 ∀i, |(z.encode r i:ℝ)| ≤exp (z.n*(x-z.fold))
lemma soft_zero {x} (hx:x<z.fold) {r} (t:z.Soft x r):r=0:=by
 apply z.encode.injective
 rw [map_zero];funext i
 have u:=(t i).trans_lt (exp_lt_one_iff.mpr
  (mul_neg_of_pos_of_neg z.stage.n_pos (sub_neg.mpr hx)))
 norm_cast at u
 rw [abs_lt] at u
 exact (show z.encode r i=0 by omega)
end Scenery
end OAI.NumberTheory.EllipticRank.Casting
end
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG
open OAI.NumberTheory.RankCircuits DeskTheory.Proof Wind
open ProbabilityTheory MeasureTheory
variable {ι:Type} [Fintype ι] {k:Sector ι} {f:Face ι}
private lemma int (f:Face ι):Integrable (fun p=> |f (mom ι p)|) (stdGaussian (Space ι)):=by
 simpa only [dual_inner] using (Gaussian.integ (dual ι f)).abs
private lemma fee (f:Face ι):
  rootTau*(∫p, |f (mom ι p)| ∂(stdGaussian (Space ι)))=2* ‖dual ι f‖ :=by
 simpa only [dual_inner,rootTau] using Gaussian.abs_projection (dual ι f)
private lemma compare (h:Space ι→ℝ) (hi:Integrable h (stdGaussian (Space ι))) (h0: ∀p,0≤h p)
   (hf: ∀p,mom ι p∈k.cone→f (mom ι p)≤h p):
   rise k f≤rootTau*(∫p,h p ∂(stdGaussian (Space ι))):=by
 apply le_trans (tilt_homogeneous k (fun p=>max (f p) 0) (by fun_prop)
   (fun _=>le_max_right ..)
   (fun p r hr=>by simp [mul_max_of_nonneg _ _ hr])).le
 refine mul_le_mul_of_nonneg_left (integral_mono_of_nonneg ?_ hi ?_) rootTau_pos.le
 · exact .of_forall fun p=>Set.indicator_nonneg (fun _ _=>le_max_right ..) _
 · filter_upwards with p
   have nn:=h0 p
   by_cases m:mom ι p∈k.cone
   · simpa [m] using max_le (hf p m) nn
   · simpa [m]
lemma rise_nonneg (k:Sector ι) (f:Face ι):0≤rise k f:=
 integral_nonneg fun _=>le_max_right ..
lemma rise_le (k:Sector ι) (f:Face ι):rise k f≤2* ‖dual ι f‖ :=
 (compare _ (int f) (fun _=>abs_nonneg _) (fun _ _=>le_abs_self _)).trans (fee f).le
lemma rise_quadratic (m:k.carrier⊆ side f) (g:Face ι):
   ‖dual ι f‖ *rise k (f+g)≤2* ‖dual ι g‖^2:=by
 let h (p:Space ι):=
   |(f+g) (mom ι p)| + |(f-g) (mom ι p)| -(|f (mom ι p)| + |f (mom ι p)|)
 have r:rise k (f+g)≤rootTau* ∫p,h p ∂(stdGaussian (Space ι)):=by
   apply compare
   · exact ((int _).add (int _)).sub ((int _).add (int _))
   · intro p
     simp only [h,add_apply,sub_apply]
     generalize f (mom ι p)=a
     generalize g (mom ι p)=b
     grind
   · intro p mp
     have e:f (mom ι p)≤0:=by
      obtain ⟨t,t0,x,mx,w⟩:=mp
      rw [w,map_smul]
      exact mul_nonpos_of_nonneg_of_nonpos t0 (m mx)
     simp only [h,add_apply,sub_apply,abs_of_nonpos e]
     generalize f (mom ι p)=a
     generalize g (mom ι p)=b
     grind
 apply (mul_le_mul_of_nonneg_left r (norm_nonneg _)).trans
 unfold h
 rw [integral_sub,integral_add (int _) (int _),integral_add (int _) (int _),
   mul_sub rootTau,mul_add rootTau,mul_add rootTau,fee,fee,fee,map_add,map_sub]
 · generalize dual ι f=a
   generalize dual ι g=b
   nlinarith only [sq_nonneg (‖a+b‖ - ‖a‖),sq_nonneg (‖a-b‖ - ‖a‖),
     parallelogram_law_with_norm ℝ a b]
 · exact (int _).add (int _)
 · exact (int _).add (int _)
end OAI.NumberTheory.EllipticRank.ANG
end
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square
namespace Scenery
open DeskTheory
open Real
variable (z:Scenery)
structure Reach {I:Type} [Fintype I] (s:I→Stamp) (x:ℝ):Prop where
 card:(Nat.card I:ℝ)≤z.N
 thickness i:(s i).t≤z.N
 apart:Pairwise fun i j=>(s i).b≤(s j).a∨(s j).b≤(s i).a
 length:x≤ ∑i,(s i).t*(s i).ell
lemma reach_one {s:Stamp} (t:s.t≤z.N):
  z.Reach (fun _:Unit=>s) (s.t*s.ell):=by
 refine ⟨?_,fun _=>t,fun _ _ h=>(h rfl).elim,by simp⟩
 simpa using (show (1:ℝ)≤z.N from le_trans (by norm_num) z.dial.N_large)
variable {z} {I:Type} [Fintype I] {s:I→Stamp} {x:ℝ}
open scoped Classical
set_option maxRecDepth 6000 in
abbrev cores (z:Scenery) (s:I→Stamp):=fun i:{i // z.Rings (s i)}=>z.core _ i.2
set_option maxRecDepth 6000 in
lemma Reach.breadth (r:z.Reach s x):
  DeskTheory.breadth (Frost.profiles (K:=z.K) (z.cores s) z.n)≤
   z.N*((z.n:ℝ)*z.N+1):=by
 apply (Frost.breadth_le_profiles (K:=z.K) (z.cores s) z.n (fun i=>r.thickness i.1)).trans
 apply mul_le_mul_of_nonneg_right _ (by positivity)
 exact (Nat.cast_le.mpr (Nat.card_le_card_of_injective _ Subtype.val_injective)).trans r.card
set_option maxRecDepth 6000 in
lemma Reach.separate (r:z.Reach s x):
   Separate (Frost.profiles (K:=z.K) (z.cores s) z.n):=by
 refine Frost.sep_profiles _ _ (fun i j h=> ?_)
 have a:=Band.subset_iff.mp (z.core_le i.2).1
 have b:=Band.subset_iff.mp (z.core_le j.2).1
 rcases r.apart (show i.1≠j.1 from fun e=>h (Subtype.ext e)) with u|u
 · exact .inl (a.2.trans (u.trans b.1))
 · exact .inr (b.2.trans (u.trans a.1))
set_option maxRecDepth 6000 in
lemma Reach.total (r:z.Reach s x):
   z.n*(x-z.N*(z.N*(2*z.trim)))≤
    ell (Frost.profiles (K:=z.K) (z.cores s) z.n):=by
 apply le_trans _ (Frost.target_profiles ..)
 apply mul_le_mul_of_nonneg_left _ (by positivity)
 have l:(∑_i:I,(z.N:ℝ)*(2*z.trim))≤z.N*(z.N*(2*z.trim)):=by
   rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←Nat.card_eq_fintype_card]
   have:=z.trim_nn
   exact mul_le_mul_of_nonneg_right r.card (by positivity)
 refine (sub_le_sub r.length l).trans ?_
 rw [←Finset.sum_sub_distrib,
   ←Fintype.sum_subtype_add_sum_subtype (fun i=>z.Rings (s i))]
 apply sum_nonpos_tail
 · apply Finset.sum_le_sum
   intro i _
   change _≤(s i).t*(z.core _ i.2).ell
   rw [core_ell,mul_sub]
   exact sub_le_sub_left (mul_le_mul_of_nonneg_right
    (r.thickness i) (mul_nonneg (by norm_num) z.trim_nn)) _
 · exact Finset.sum_nonpos (fun i _=>sub_nonpos.mpr
    (mul_le_mul (r.thickness i) (le_of_not_gt i.2) (s i).ell_pos.le (by positivity)))
where
 sum_nonpos_tail {a b c:ℝ} (h:a≤c) (k:b≤0):a+b≤c:=by linarith
end Scenery
end OAI.NumberTheory.EllipticRank.Casting
end
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square
open DeskTheory
namespace Scenery
variable (z:Scenery)
def deg:ℝ:=Module.finrank ℚ z.K
def rods:ℝ:=z.deg*Nat.card z.L
theorem rods_pos:0<z.rods:=
 mul_pos (Nat.cast_pos.mpr Module.finrank_pos) (Nat.cast_pos.mpr Nat.card_pos)
def par:=z.rods*z.n
def rent:=z.par*z.n
theorem base_eq:z.theater.base=z.par:=by
 change (z.n:ℝ)*Nat.card (Fin z.pad×(z.L×Arch z.K))/z.pad=_
 rw [Nat.card_prod,Nat.card_fin,Nat.card_prod,
  Nat.card_eq_fintype_card (α:=Arch _),NumberField.Embeddings.card]
 push_cast
 have e:(z.pad:ℝ)≠0:=Nat.cast_ne_zero.mpr (NeZero.ne _)
 rw [div_eq_iff e]
 unfold par rods deg;ring
def ceiling:=(z.dial.I.G:ℝ)^4
def wide:=(z.n:ℝ)*(z.dial.width-z.trim)
def coeff:=z.K0/100000000
end Scenery
namespace Flyer
variable {z:Scenery} (f:Flyer z)
theorem list [Grading z.theater.P] (pn:0<(z.n:ℝ))
   (w: ∀a,f.widths a≤z.wide)
   {r p} (b:f.Backed r p) {e h}
   (er:e≤ max (r/z.par) 0) (ph:p/z.rent≤h)
   (ec:0≤e∧e≤z.ceiling) (hc:h≤z.ceiling):
   ∃i:z.Item,f.Print i.sku 0∧i.e=e∧i.h=h:=by
 obtain ⟨d,t,I,α,m,n,D,x,u,v,inj,fit⟩:=b
 refine ⟨⟨f.sku d,w,f.sku_band d,h,e,?_,hc,ec.1,ec.2⟩,f.print_sku t,rfl,rfl⟩
 have base:0<z.par:=mul_pos z.rods_pos pn
 rw [z.base_eq]
 refine ⟨I,α,m,n,D,x,?_,?_,inj,fit⟩
 · exact u.trans (mul_le_mul_of_nonneg_right
     ((div_le_iff₀ (mul_pos base pn)).mp ph) (Nat.cast_nonneg _))
 · rcases le_max_iff.mp er with l|l
   · exact (mul_le_mul_of_nonneg_right ((le_div_iff₀ base).mp l)
      (Nat.cast_nonneg _)).trans v
   · rw [le_antisymm l ec.1,zero_mul,zero_mul]
     exact @Desk.e_nonneg z.theater.K z.theater.field z.theater.num z.theater.scene z.theater.P α z.theater.kit.flow_laws D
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
structure Guarded (W:World S v α) (z:Sig S L α) (x:W.A 0)
  (s:Gates C):Prop where
 eval:W.Eval 0 z
 val:W.val 0 z=x
 guard:W.Guard z s
 away:Away s
namespace Guarded
variable {W:World S v α} {z:Sig S L α} {x:W.A 0} {s:Gates C}
lemma free (h:Guarded W z x s) {a:ℝ} (ha:High a x):
  W.Tap z (rod (S.core 0) a):=by
 have tap:=h.eval.weak (h.val ▸ ha)
 rw [←site_core C] at tap
 simpa only [World.Tap,MeasureTheory.integral_zero] using h.guard.improve h.eval tap tap a
  (.inl h.away) (fun _=>0) (MeasureTheory.integrable_zero ..)
  (fun _=>le_rfl) (by simp)
lemma buy (h:Guarded W z x s) {a:ℝ} (an:0≤a) (hi:High 0 x)
  {U} (w:C.Window U) (sub:region s⊆U):
  W.Can (a*C.mass U) (Lit z (rod (S.core 0) a)):=by
 have tap:=h.eval.weak (h.val ▸ hi)
 rw [←site_core C] at tap
 obtain ⟨i,e⟩:=charge_info w a 0
 simp only [fee,mul_zero,add_zero] at e
 rw [mul_comm,←e]
 exact h.guard.improve h.eval tap tap a (.inl h.away) _ i (charge_nn (by simp [an]))
  (fun k hk=>by simp [charge,indicator_of_mem (sub hk)])
end Guarded
namespace Theater
variable (T:Theater S v α)
abbrev Voice:=(u:Log S L α)→(T.showAt u).A 0
variable (base:Log S L α)
lemma cmd_guarded {z:Sig S L α} {x:T.Voice} (o:Own base.1 z)
  {s:Gates C} (g: ∀u,base≤u→Guarded (T.showAt u) z (x u) s) (a:ℝ):
  T.Cmd base (fun u=>High a (x u)) (rodTap z a) where
 footprint:=by rwa [rodTap,used_single,Extra.vars]
 mono _:=T.E.mono_tap T.good _ _
 achieve u hu h:=by
  have tap:=World.tap_mem (W:=T.showAt u)
    (Multiset.mem_of_le h (Multiset.mem_singleton_self _))
  rw [←(g u hu).val]
  exact tap.norm_le
 install t ht high:=by
  simpa [cost,showAt,rodTap] using ((g t ht).free (high t le_rfl)).can.install_tap
    (Subset.trans o base.2)
def Dial (U:Set C.M) (x:T.Voice):=
 ∃(z:Sig S L α) (s:Gates C),Own base.1 z∧region s⊆U∧
  ∀u,base≤u→Guarded (T.showAt u) z (x u) s
variable {T base} {x:T.Voice} {U:Set C.M}
lemma Dial.trio (d:T.Dial base U x) (a b c:ℝ) (eq:c=(a+b)/2):
  T.Trio base (fun u=>High a (x u)) (fun u=>High b (x u)) (fun u=>High c (x u)):=by
 obtain ⟨z,s,o,-,g⟩:=d
 refine ⟨_,_,_,T.cmd_guarded _ o g _,T.cmd_guarded _ o g _,T.cmd_guarded _ o g _,?_⟩
 have e:c=(1-1/2)*a+1/2*b:=by linarith only [eq]
 rw [e]
 simpa only [mul_zero,add_zero] using!
  (Mix.tap (z:=z) (x:=0) (y:=0) (u:=1/2) (a:=a) (b:=b))
lemma Reach.buy {b} {P} (h:T.Reach base b P) (d:T.Dial base U x)
   (w:C.Window U) (unit: ∀u,base≤u→High 0 (x u)) {a:ℝ} (an:0≤a):
   T.Reach base (b+a*C.mass U) (fun u=>P u∧High a (x u)):=by
 obtain ⟨z,s,o,sub,g⟩:=d
 have cmd:=T.cmd_guarded _ o g a
 obtain ⟨t,l,k,paid,done⟩:=h
 refine ⟨_,?_,k.plus cmd.physical cmd.mono,?_,?_⟩
 · exact l.trans (le_self_add:t.1≤_)
 · rw [EReal.coe_add]
   exact (((g t l).buy an (unit t l) w sub).install_tap (Subset.trans o base.2)).trans
    (add_le_add paid le_rfl)
 · intro u le
   have lu:t≤u:=(le_self_add:t.1≤ t.1+rodTap z a).trans le
   exact ⟨done _ lu,cmd.achieve u (l.trans lu) (le_add_self.trans le)⟩
lemma Reach.drive [Fintype I] {b} {P} (h:T.Reach base b P)
  {U:I→Set C.M} {x:I→T.Voice} {a:I→ℝ}
  (d: ∀i,T.Dial base (U i) (x i))
  (w: ∀i,C.Window (U i)) (unit: ∀i u,base≤u→High 0 (x i u))
  (an: ∀i,0≤a i):
  T.Reach base (b+ ∑i,a i*C.mass (U i)) (fun u=>P u∧ ∀i,High (a i) (x i u)):=by
 suffices ∀s:Finset I,T.Reach base (b+ ∑i∈ s,a i*C.mass (U i))
    (fun u=>P u∧ ∀i∈ s,High (a i) (x i u)) by simpa using this Finset.univ
 intro s
 induction s using Finset.cons_induction with
 | empty=>simpa
 | cons i _ _ ih=>
  rw [Finset.sum_cons,add_comm (_*_),←add_assoc]
  refine (ih.buy (d i) (w i) (unit i) (an i)).map ?_ le_rfl
  exact fun _ _ e=>⟨e.1.1,by simp [e.2];exact e.1.2⟩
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
variable {A:Type} {c d:E.Chart} {s:Set E.Root} {a:E.Key}
namespace Perm
variable (π:E.Perm)
def chart (c:E.Chart):E.Chart:=c.map π.spot.toEmbedding
@[simp] lemma mem_chart {p}:π.spot p∈ π.chart c↔p∈c:=
 Finset.mem_map' π.spot.toEmbedding
@[simp] lemma key_mem {a}:Spot.key (π.key a)∈ π.chart c↔Spot.key a∈c:=
 π.mem_chart (p:= .key _)
lemma chart_mul (ρ:E.Perm) (c:E.Chart):
  (π* ρ).chart c= π.chart (ρ.chart c):=by
 ext p
 obtain ⟨p,rfl⟩:=(π* ρ).spot.surjective p
 rw [mem_chart,spot_mul,mem_chart,mem_chart]
@[simp] lemma chart_one (c):(1:E.Perm).chart c=c:=by
 ext p
 simpa [spot_one] using (1:E.Perm).mem_chart (c:=c) (p:=p)
@[simp] lemma inv_chart_chart (c):(π⁻¹).chart (π.chart c)=c:=by
 rw [←chart_mul,inv_mul_cancel,chart_one]
@[simp] lemma chart_inv_chart (c):π.chart ((π⁻¹).chart c)=c:=by
 rw [←chart_mul,mul_inv_cancel,chart_one]
lemma chart_surjective:Function.Surjective π.chart:=
 fun c=>⟨_,π.chart_inv_chart c⟩
lemma chart_mono (h:c⊆d):π.chart c⊆ π.chart d:=by
 intro p m
 obtain ⟨p,rfl⟩:=π.spot.surjective p
 exact π.mem_chart.mpr (h (π.mem_chart.mp m))
def rename (c:E.Chart):c.ctx.Rename (π.chart c).ctx where
 key:=Equiv.subtypeEquiv π.spot (fun _=>π.mem_chart.symm)
 agrees i:=(π.spot_bundle i.val).symm
lemma act_emb (c:E.Chart):
   π.act∘(π.chart c).emb=c.emb∘(π.rename c).send.symm:=by
 funext x p
 change p.sym (π.act _)= p.sym (c.emb _)
 rw [π.act_at]
 by_cases m:p∈c
 · rw [c.emb_at m,Chart.emb_at (π.mem_chart.mpr m)]
   exact ((π.rename c).symm_apply ⟨p,m⟩ x).symm
 · simp only [Spot.sym,Chart.emb,π.mem_chart,m,dite_false]
   cases p<;>rfl
lemma Q_chart (c:E.Chart) (v:E.Mode) (u:ℝ) (T:Test (E.port v) E.Ω):
  (π.chart c).ctx.Q v (fun _=>u) ((T.pull π.act).pull (π.chart c).emb)=
   c.ctx.Q v (fun _=>u) (T.pull c.emb):=by
 rw [Test.pull_pull,π.act_emb, ←Test.pull_pull]
 exact (π.rename c).reindex_symm ..
lemma uses (f:E.Ω→A) (h:Uses c f):Uses (π.chart c) (f∘ π.act):=
 fun _ _ g=>h fun p m=>by
  rw [π.act_at,π.act_at,g _ (π.mem_chart.mpr m)]
lemma uses_iff {f:E.Ω→A}:Uses (π.chart c) (f∘ π.act)↔Uses c f:=by
 refine ⟨fun h=> ?_,π.uses f⟩
 have j:=(π⁻¹).uses _ h
 rwa [inv_chart_chart,Function.comp_assoc,act_inv_act,Function.comp_id] at j
end Perm
lemma Key.Legal.perm (π:E.Perm) (h:a.Legal):(π.key a).Legal where
 nonconst:=by
  obtain ⟨x,y,t⟩:=h.nonconst
  obtain ⟨x,rfl⟩:=π.act_surjective x
  obtain ⟨y,rfl⟩:=π.act_surjective y
  exact ⟨x,y,by rw [←π.arg];exact t⟩
 height:=h.height
 capacity c:=by
  obtain ⟨c,rfl⟩:=π.chart_surjective c
  rw [←π.arg,π.uses_iff,π.key_mem, ←π.res]
  intro u m
  exact (π.Q_chart c none 0 (.exact 1 a.res)).le.trans (h.capacity _ u m)
 recover c:=by
  obtain ⟨c,rfl⟩:=π.chart_surjective c
  rw [←π.arg,π.uses_iff,π.key_mem, ←π.res, ←π.pad]
  intro sc m v u d T
  rw [←(π.rename c).reindex, ←(π.rename c).reindex (t:=T+_+_)]
  have back:π.act∘((π.chart c).emb∘(π.rename c).send)=c.emb:=by
   rw [←Function.comp_assoc,π.act_emb,Function.comp_assoc,Equiv.symm_comp_self,
    Function.comp_id]
  simp only [Test.add_pull,Test.exact_pull,Function.comp_assoc,back]
  exact h.recover c sc m v u d _
lemma Perm.key_surjective (π:E.Perm):Function.Surjective π.key:=
 fun a=>⟨(π⁻¹).key a,by rw [←Perm.key_mul,mul_inv_cancel,Perm.key_one]⟩
lemma Chart.Sound.perm (h:c.Sound) (π:E.Perm):(π.chart c).Sound:=by
 intro a
 obtain ⟨a,rfl⟩:=π.key_surjective a
 rw [π.key_mem, ←π.arg,π.uses_iff]
 intro m
 exact ⟨(h a m).1.perm _,(h a m).2⟩
lemma Chart.Within.perm (h:c.Within s) (π:E.Perm):
  (π.chart c).Within (π.root '' s):=by
 intro r m
 obtain ⟨r,rfl⟩:=π.root.surjective r
 exact ⟨r,h r (π.mem_chart.mp m),rfl⟩
lemma On.perm {f:E.Ω→A} (h:On s f) (π:E.Perm):
  On (π.root '' s) (f∘ π.act):=by
 obtain ⟨c,g,w,u⟩:=h
 exact ⟨_,g.perm _,w.perm _,π.uses _ u⟩
lemma Based.perm {P:Flow.Ports} {T:Test P E.Ω} (h:Based s T) (π:E.Perm):
  Based (π.root '' s) (T.pull π.act):=by
 intro r m
 obtain ⟨_,t,rfl⟩:=Test.mem_pull.mp m
 exact (h _ t).perm _
lemma Perm.tendsto_chart (π:E.Perm):Tendsto π.chart E.charts E.charts:=by
 let C:={c:E.Chart // c.Sound}
 let F (c:C):C:=⟨_,c.2.perm π⟩
 have h:Tendsto F atTop atTop:=by
  refine tendsto_atTop.2 fun c=> ?_
  exact (eventually_ge_atTop (⟨_,c.2.perm π⁻¹⟩:C)).mono fun d l=>by
   show c.val⊆ π.chart _
   rw [←π.chart_inv_chart c.val]
   exact π.chart_mono l
 exact tendsto_map'_iff.mpr (tendsto_map.comp h)
lemma Perm.eventually_chart (π:E.Perm) {P:E.Chart→Prop}:
   (∀ᶠ c in E.charts,P (π.chart c))↔(∀ᶠ c in E.charts,P c):=
 ⟨fun h=>((π⁻¹).tendsto_chart.eventually h).mono fun _ t=>by simpa using t,
  π.tendsto_chart.eventually⟩
end Env
end OAI.NumberTheory.EllipticRank.LEX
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
open Function
structure Code (E:Env) {A:Type} (d:Station E.C A) where
 color:E.Color
 read:color.Sym≃A
 back:color.st.Ω≃d.Ω
 iso:color.st.reel.Iso d.reel read back
lemma succ_code (X:Type) [Finite X] [Nonempty X]: ∃n,Nonempty (Fin (n+1)≃X):=by
 let:=Fintype.ofFinite X
 exact ⟨_,⟨(Fintype.equivFinOfCardEq
  (Nat.succ_pred_eq_of_pos (Fintype.card_pos (α:=X))).symm).symm⟩⟩
def code (E:Env) {A:Type} (d:Station E.C A):E.Code d:=
 Classical.choice (by
  have:=d.finite
  have:=d.nonempty
  obtain ⟨n,⟨read⟩⟩:=succ_code A
  obtain ⟨h,⟨back⟩⟩:=succ_code d.Ω
  have i:=d.reel.rename_iso read back
  exact ⟨⟨⟨n,h,_,i.ready d.ready⟩,read,back,i⟩⟩)
structure Seat (E:Env) {A:Type} (d:Station E.C A) where
 index:ℕ
theorem Seat.ext {E:Env} {A:Type} {d:Station E.C A} {x y:E.Seat d}
  (h0:x.index=y.index):x=y:=by
 cases x
 cases y
 simp_all
namespace Seat
variable {A:Type} {d:Station E.C A} (x:E.Seat d)
def root:E.Root:=⟨(E.code d).color,x.index⟩
def read:x.root.Sym≃A:=(E.code d).read
def sym:E.Ω→A:=x.read∘x.root.sym
lemma support {s:Set E.Root} (h:x.root∈ s):On s x.sym:=
 (On.root h).map _
lemma uses {u:Set E.Spot} (h:Spot.root x.root∈u):Uses u x.sym:=
 (Uses.root h).map _
lemma iso:x.root.st.reel.Iso d.reel x.read (E.code d).back:=(E.code d).iso
@[simp] lemma e:x.root.e=E.rate d:=
 congrArg (· *(E.D/E.Z)) (x.iso.e d.ready.roll)
@[simp] lemma ht:x.root.ht=E.ht d:=
 congrArg (· /E.Z) (x.root.st.ready.ht_iso d.ready x.iso)
lemma root_injective:Injective (root (d:=d)):=
 fun _ _ h=>Seat.ext (congrArg Root.index h)
def perm (π:E.Perm):E.Seat d:=⟨(π.root x.root).index⟩
@[simp] lemma root_perm (π):(x.perm π).root= π.root x.root:=rfl
@[simp] lemma sym_perm (π):(x.perm π).sym=x.sym∘ π.act:=rfl
lemma perm_of_root (π:E.Perm) (y:E.Seat d) (h:π.root x.root=y.root):
 x.perm π=y:=root_injective h
lemma sym_of_root (π:E.Perm) (y:E.Seat d) (h:π.root x.root=y.root):
 x.sym∘ π.act=y.sym:=congrArg sym (x.perm_of_root π y h)
end Seat
theorem Perm.exists_map {ι:Type*} [Finite ι] (x y:ι→E.Root) (hx:Injective x)
  (hy:Injective y) (same: ∀i,(x i).color=(y i).color):
  ∃π:E.Perm, ∀i,π.root (x i)=y i:=by
 let parts (c:E.Color):={i // (x i).color=c}
 have inj {c:E.Color} {z:ι→E.Root} (iz:Injective z)
   (s: ∀i,(x i).color=(z i).color):
   Injective (fun i:parts c=>(z i.1).index):=
  fun i j h=>Subtype.ext (iz (Root.ext
   (by rw [←s, ←s,i.2,j.2]) h))
 choose π eq using fun c:E.Color=>Equiv.Perm.exists_extending_pair _ _
  (@inj c x hx (fun _=>rfl)) (@inj c y hy same)
 exact ⟨Perm.of π,fun i=>Root.ext (same i) (eq _ ⟨i,rfl⟩)⟩
theorem Perm.exists_map_avoiding {ι:Type*} [Finite ι] (s:Finset E.Root)
  (x y:ι→E.Root) (hx:Injective x) (hy:Injective y)
  (sx: ∀i,x i∉ s) (sy: ∀i,y i∉ s)
  (same: ∀i,(x i).color=(y i).color):
  ∃π:E.Perm,(∀i,π.root (x i)=y i)∧Set.EqOn π.root id s:=by
 have inj {z:ι→E.Root} (h:Injective z) (m: ∀i,z i∉ s):
    Injective (Sum.elim z (fun r:s=>r.val)):=by
  rintro (i|a) (j|b) e
  · exact congrArg _ (h e)
  · change z i=b at e;exact (m i (e.symm ▸ b.2)).elim
  · change a.val=z j at e;exact (m j (e ▸ a.2)).elim
  · exact congrArg _ (Subtype.ext e)
 obtain ⟨π,g⟩:=Perm.exists_map _ _ (inj hx sx) (inj hy sy)
  (by rintro (i|a);exact same i;rfl)
 exact ⟨π,fun i=>g (.inl i),fun r m=>g (.inr ⟨r,m⟩)⟩
structure Batch (E:Env) {I:Type} {α:I→Type} (d:(i:I)→Station E.C (α i)) where
 seat (i):E.Seat (d i)
 inj:Injective (fun i=>(seat i).root)
theorem Batch.ext {E:Env} {I:Type} {α:I→Type} {d:(i:I)→Station E.C (α i)} {x y:E.Batch d}
  (h0:x.seat=y.seat):x=y:=by
 cases x
 cases y
 simp_all
namespace Batch
variable {I:Type} {α:I→Type} {d:(i:I)→Station E.C (α i)}
 (x:E.Batch d)
def root (i:I):E.Root:=(x.seat i).root
def sym (ω:E.Ω): ∀i,α i:=fun i=>(x.seat i).sym ω
def perm (π:E.Perm):E.Batch d where
 seat i:=(x.seat i).perm π
 inj:=π.root.injective.comp x.inj
@[simp] lemma root_perm (π) (i):(x.perm π).root i= π.root (x.root i):=rfl
@[simp] lemma sym_perm (π):(x.perm π).sym=x.sym∘ π.act:=rfl
variable [Finite I]
def roots:Finset E.Root:=(Set.finite_range x.root).toFinset
@[simp] lemma coe_roots:(x.roots:Set E.Root)= Set.range x.root:=by simp [roots]
lemma mem (i):x.root i∈x.roots:=
 Set.Finite.mem_toFinset _ |>.mpr ⟨_,rfl⟩
lemma on_roots:On x.roots x.sym:=
 On.pi (fun i=>(x.seat i).support (x.mem i))
lemma uses:Uses (Chart.roots x.roots) x.sym:=
 Uses.pi fun i=>(x.seat i).uses (Chart.mem_roots.mpr (x.mem i))
lemma exists_fresh (d:(i:I)→Station E.C (α i)) (s:Finset E.Root):
  ∃y:E.Batch d,Disjoint s y.roots:=by
 let m:=s.sup Root.index
 let:=Fintype.ofFinite I
 let b (i):E.Seat (d i):=⟨(Fintype.equivFin I i).val+(m+1)⟩
 have j:Injective fun i=>(b i).root:=fun i k h=>
  (Fintype.equivFin I).injective (Fin.ext (Nat.add_right_cancel
   (show _+(m+1)=_ from congrArg Root.index h)))
 let y:E.Batch d:=⟨b,j⟩
 refine ⟨y,Finset.disjoint_left.mpr ?_⟩
 intro r hr t
 obtain ⟨i,rfl⟩:=y.coe_roots ▸ (show r∈(y.roots:Set _) from t)
 exact Nat.not_lt_of_le (show (y.root i).index≤ m from Finset.le_sup hr)
  (show m<_+(m+1) from Nat.le_add_left ..)
lemma exists_perm {s:Finset E.Root} (y:E.Batch d)
  (hx:Disjoint s x.roots) (hy:Disjoint s y.roots):
  ∃π:E.Perm,x.perm π=y∧Set.EqOn π.root id s:=by
 obtain ⟨π,h,w⟩:=Perm.exists_map_avoiding s x.root y.root x.inj y.inj
  (fun i=>Finset.disjoint_right.mp hx (x.mem i))
  (fun i=>Finset.disjoint_right.mp hy (y.mem i)) (fun _=>rfl)
 exact ⟨π,Batch.ext (funext fun i=>Seat.root_injective (h i)),w⟩
end Batch
end Env
end OAI.NumberTheory.EllipticRank.LEX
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
variable {K α β:Type} [Field K] [NumberField K] {p:Nat.Primes} {v:FinEmb K p}
 {C:Config.Costs S K}
 {ts:Multiset (Test S (Cp p) α)} {us:Multiset (Test S (Cp p) β)}
 {c:Config S K α} {d:Config S K β}
 {t:Tape S (Cp p) α} {u:Tape S (Cp p) β}
structure Pool (C:Config.Costs S K) (v:FinEmb K p) where
 I:Type 1
 eng:I→Eng S v
 E:Mean I
 agree {α:Type} [Finite α] [Nonempty α] (c:Config S K α) (h:c.Valid):
  ∃f:I→ℝ,(∀i,(eng i).cost c 0= f i)∧
   Mean.Bounded f∧C.cost (.fin ⟨p,v⟩) c=E.avg f
lemma pool (a:Agree C v):Nonempty (Pool C v):=by
 let:Infinite (Row S (Cp p)):=⟨fun _=>rows_infinite S (Cp p) (toFinite _)⟩
 obtain ⟨I,eng,E,h⟩:=a (Row S (Cp p))
 exact ⟨⟨I,eng,E,h⟩⟩
omit [NumberField K] in
lemma intV (v:FinEmb K p):Integral v:=finEmb_norm_le_one v
namespace Pool
variable (P:Pool C v) [Finite α] [Nonempty α]
def bill (c:Config S K α) (ts) (i):=(quote (P.eng i) c ts).toReal
def price (c:Config S K α) (ts):=P.E.avg (P.bill c ts)
lemma info (hc:Valid c ts):
   Mean.Bounded (P.bill c ts)∧ ∀i,quote (P.eng i) c ts=P.bill c ts i:=by
 obtain ⟨f,zero,b,-⟩:=P.agree c hc.config
 obtain ⟨r,h⟩:=quote_upper (intV v) hc
 have lo (i):f i≤quote (P.eng i) c ts:=by rw [←zero];exact quote_lower _ hc
 have hi (i):quote (P.eng i) c ts≤ ↑(f i+r):=by rw [EReal.coe_add, ←zero];exact h _
 have eq (i):quote (P.eng i) c ts=P.bill c ts i:=
   (EReal.coe_toReal ((hi i).trans_lt (EReal.coe_lt_top _)).ne
    ((EReal.bot_lt_coe _).trans_le (lo i)).ne').symm
 refine ⟨b.sandwich (b.add (.const r)) ?_ ?_,eq⟩
 · intro i;rw [←EReal.coe_le_coe_iff, ←eq];exact lo i
 · intro i;rw [←EReal.coe_le_coe_iff, ←eq];exact hi i
lemma cost (j:Impl v ts t) (hc:Valid c ts) (i):
  (P.eng i).cost c t=P.bill c ts i:=
 (j.quote _ hc).symm.trans ((P.info hc).2 i)
lemma base (hc:c.Valid):P.price c 0=C.cost (.fin ⟨p,v⟩) c:=by
 obtain ⟨f,h,-,a⟩:=P.agree c hc
 have e:P.bill c 0= f:=funext fun i=>
  EReal.coe_injective ((P.cost .zero ⟨hc,by simp⟩ i).symm.trans (h i))
 rw [price,e,a]
variable [Finite β] [Nonempty β]
lemma le_fee (hc:Valid c ts) (hd:Valid d us) {b:ℝ}
  (h: ∀E:Eng S v,quote E c ts≤quote E d us+b):
  P.price c ts≤P.price d us+b:=by
 rw [price,price, ←P.E.const b, ←P.E.add]
 refine P.E.mono (P.info hc).1 ((P.info hd).1.add (.const b)) (fun i=> ?_)
 rw [←EReal.coe_le_coe_iff,EReal.coe_add, ←(P.info hc).2, ←(P.info hd).2]
 exact h _
lemma le_tape (hc:Valid c ts) (hd:Valid d us) (j:Impl v ts t) (k:Impl v us u) {b:ℝ}
  (h: ∀E:Eng S v,E.cost c t≤E.cost d u+b):
  P.price c ts≤P.price d us+b:=
 P.le_fee hc hd fun E=>by rw [j.quote E hc,k.quote E hd];exact h E
lemma eq_tape (hc:Valid c ts) (hd:Valid d us) (j:Impl v ts t) (k:Impl v us u)
  (h: ∀E:Eng S v,E.cost c t=E.cost d u):P.price c ts=P.price d us:=by
 unfold price
 apply congrArg _
 funext i
 apply EReal.coe_injective
 rw [←P.cost j hc, ←P.cost k hd]
 exact h _
end Pool
end OAI.NumberTheory.RankCircuits.Virtual
end
end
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
lemma rangeLog_nonneg (f:α→A):0≤rangeLog f:=by
 unfold rangeLog
 cases Nat.card (Set.range f) with
 | zero=>simp
 | succ _=>exact Real.log_nonneg (by exact_mod_cast Nat.succ_pos _)
namespace Offer
lemma mix {s c d:ℝ} (hs:s∈ Set.Icc (0:ℝ) 1)
  (h:Offer b u (tap a f p) c) (j:Offer b u (tap a f q) d):
  Offer b u (tap a f ((1-s)•p+s•q)) ((1-s)*c+s*d):=by
 refine ⟨good_record,fun {_} hz=>
  (b.convex (hz.add good_record) (hz.add good_record) hs
   (.add (.refl _) (mix_tap ..))).trans ?_⟩
 apply (add_le_add
  (mul_le_mul_of_nonneg_left (h.le hz) (sub_nonneg.mpr hs.2))
  (mul_le_mul_of_nonneg_left (j.le hz) hs.1)).trans
 exact le_of_eq (by ring)
lemma mix_free {s:ℝ} (hs:s∈ Set.Icc (0:ℝ) 1)
  (h:Knows b u a f p) (j:Knows b u a f q):
  Knows b u a f ((1-s)•p+s•q):=
 (h.mix hs j).weaken (by simp)
lemma discount {c:ℝ} {v:Config S K α} (h:Offer b u v c) (d:ℝ)
   (dec: ∀e>d,Offer b u v e→ ∃e'<e,Offer b u v e'):
   Offer b u v d:=by
 by_cases z:Offer b u v d
 · exact z
 let F:={e | Offer b u v e}
 have bound:d∈lowerBounds F:=
   fun e m=>le_of_not_gt fun q=>z (weaken m q.le)
 have ne:F.Nonempty:=⟨_,h⟩
 have k:Offer b u v (sInf F):=by
   refine of_le_all fun _ j=> ?_
   obtain ⟨_,m,lt⟩:=exists_lt_of_csInf_lt ne j
   exact weaken m lt.le
 apply k.weaken
 by_contra! r
 obtain ⟨_,lt,m⟩:=dec _ r k
 exact lt.not_ge (csInf_le ⟨_,bound⟩ m)
private lemma small (tf:Hue a b.x k f) (r:Face ι) (ne:r≠0)
  (m:k.carrier⊆ side r) (p:Face ι) (e:ℝ) (ep:0<e):
  ∃s∈ Set.Ioo (0:ℝ) 1,solo b.x a f (r+s•p)< s*e:=by
 have pos:0< ‖dual ι r‖ :=norm_pos_iff.mpr (by simpa)
 have t:Tendsto (fun s=>s*(2* ‖dual ι p‖^2*rangeLog f)) (𝓝[>] 0) (𝓝 0):=by
  simpa using ((show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from
   nhdsWithin_le_nhds).mul_const (2* ‖dual ι p‖^2*rangeLog f))
 obtain ⟨s,hs,j⟩:=(Filter.Eventually.and (Ioo_mem_nhdsGT zero_lt_one)
  (t.eventually (gt_mem_nhds (mul_pos pos ep)))).exists
 refine ⟨s,hs,lt_of_le_of_lt (tf.solo_le_rise _) ?_⟩
 apply lt_of_mul_lt_mul_left _ pos.le
 rw [←mul_assoc]
 apply lt_of_le_of_lt
  (mul_le_mul_of_nonneg_right (rise_quadratic m _) (rangeLog_nonneg f))
 rw [map_smul,norm_smul,Real.norm_of_nonneg hs.1.le]
 convert mul_lt_mul_of_pos_left j hs.1 using 1<;>ring
variable [AddCommGroup A] {g:α→A}
private lemma tilted
  (tf:Hue a b.x k f) (tg:Hue a b.x l g)
  (r:Face ι) (ne:r≠0)
  (kf:k.carrier⊆ side r) (lg: ∀s∈l,0≤r (dir s))
  (h:Knows b u a (f+g) p) (j:Knows b u a (f+g) (p+r)):
  Knows b u a f p:=by
 refine (base.copy _).discount _ fun e ep rt=> ?_
 obtain ⟨s,hs,low⟩:=small tf r ne kf p e ep
 have o:=mix ⟨hs.1.le,hs.2.le⟩ rt base
 rw [smul_zero,add_zero,mul_zero,add_zero] at o
 have t:=o.copy (p+r)
 rw [show p+r-(1-s)•p=r+s•p by rw [sub_smul (1:ℝ) s p,one_smul];abel] at t
 have back:=(t.fetch₂ (k:=g) j (fun _ _ l m=>by
  simpa using congrArg₂ (fun (a b:A)=>b-a) l m)).move (q:=p) tg
  (fun s m=>by rw [add_apply];exact le_add_of_nonneg_right (lg s m))
 refine ⟨_, ?_,back.fetch₂ h (fun _ _ l m=>by
  simpa using congrArg₂ (fun (a b:A)=>b-a) l m)⟩
 linarith only [low]
lemma pivot
  (tf:Hue a b.x k f) (tg:Hue a b.x l g)
  (r:Face ι) (ne:r≠0)
  (kf: ∀s∈k,r (dir s)≤0) (lg: ∀s∈l,0≤r (dir s))
  (h:Knows b u a (f+g) p):
  Knows b u a f p:=by
 obtain ⟨B,bound⟩:=l.compact.bddAbove_image
  (show Continuous (fun s=>r (dir s)) from r.continuous.comp continuous_dir).continuousOn
 let w:Face ι:= -(max B 0)•coord none
 have w0 (s):w (dir s)≤0:=by simp [w]
 have lo (v:Face ι)
   (m: ∀s∈k,v (dir s)≤0) (n: ∀s∈l,v (dir s)≤0):
   Knows b u a (f+g) v:=
  ((tf.knows m).fetch₂ (tg.knows n) (fun _ _=>congrArg₂ (·+·))).weaken (by simp)
 have here:=lo w (fun s _=>w0 s) (fun s _=>w0 s)
 have there:=lo (w+r)
  (fun s m=>by rw [add_apply];exact add_nonpos (w0 s) (kf s m))
  (fun s m=>by simpa [w] using (bound ⟨s,m,rfl⟩).trans (le_max_left B 0))
 have t:Tendsto (fun s=>s*solo b.x a f (p-w)) (𝓝[>] 0) (𝓝 0):=by
  simpa using ((show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from
   nhdsWithin_le_nhds).mul_const (solo b.x a f (p-w)))
 apply Offer.close t
 filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
 have h' :=mix_free ⟨hs.1.le,hs.2.le⟩ h there
 rw [smul_add, ←add_assoc] at h'
 have m:=tilted tf tg (s•r) (smul_ne_zero hs.1.ne' ne)
  (fun z hz=>by
   change (s•r) (dir z)≤0
   simpa using mul_nonpos_of_nonneg_of_nonpos hs.1.le (kf z hz))
  (fun z hz=>by simpa using mul_nonneg hs.1.le (lg z hz))
  (mix_free ⟨hs.1.le,hs.2.le⟩ h here) h'
 apply (m.copy p).weaken
 rw [zero_add,show p-((1-s)•p+s•w)= s•(p-w) by
    rw [sub_smul (1:ℝ) s p,one_smul,smul_sub];abel,
   solo_smul _ _ _ hs.1.le]
end Offer
end OAI.NumberTheory.EllipticRank.ANG
end
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG
open OAI.NumberTheory.RankCircuits Config DeskTheory DeskTheory.Proof Wind
open Filter MeasureTheory
open scoped Topology Classical
variable {S:Scene} {K:Type} [Field K] [NumberField K] {C:Costs S K}
variable {α A B:Type} {ι:Type} [Fintype ι]
variable {a:Chart S ι} {p q:Face ι}
variable {d:Station C α} {u:Config S K α} {k l:Sector ι}
lemma together {f:α→A} {g:α→B} (e: ∀x y,f x= f y→ g x= g y)
  (h:Hue a d k g)
  {c:ℝ} (i:Offer (cold d) 0 (tap a f p) c)
  {L} (lg:rangeLog g≤L)
  {z:ℝ} (hz:0≤z) (top: ∀s∈k,p (dir s)≤z):
  d.reel.price .cold (tap a f p+tap a g (z•coord none))≤
    c+(z*k.mass-rise k p)*L:=by
 let q:Face ι:=z•coord none
 have later:Offer (cold d) (0+tap a f p) (tap a g q) ((z*k.mass-rise k p)*L):=by
  apply (offer_sharp h.faces (Finset.insert_nonempty p {0})
    (Finset.subset_insert q _) (Finset.mem_insert_self ..) ?_).weaken
  · simp only [faceTop_sup (Finset.insert_nonempty ..),
      Finset.sup'_insert (Finset.insert_nonempty ..),
      Finset.sup'_insert (Finset.singleton_nonempty _),
      Finset.sup'_singleton,zero_apply]
    rw [setIntegral_congr_fun k.compact.measurableSet
      (g:=fun s=>z-max (p (dir s)) 0) (fun s m=>by
       rw [show q (dir s)=z by simp [q],sup_eq_left.mpr (sup_le (top s m) hz)])]
    apply (mul_le_mul_of_nonneg_left lg (setIntegral_nonneg k.compact.measurableSet
      (fun s m=>sub_nonneg.mpr (max_le (top s m) hz)))).trans
    rw [integral_sub (integrable_const _)
      ((show Continuous (fun s=>max (p (dir s)) 0) from (p.continuous.comp continuous_dir).max continuous_const).continuousOn.integrableOn_compact
       k.compact),setIntegral_const,smul_eq_mul,mul_comm _ z]
    exact le_rfl
  · simp only [Finset.mem_insert,Finset.mem_singleton]
    rintro _ (rfl|rfl)
    · exact (Offer.read holds_record.add_left).by_eq e
    · exact Offer.base
 have j:=i.step later
 have t:=j.cost good_zero
 rw [zero_add,cold_q _ j.good,cold_q _ good_zero,d.ready.roll.cold_zero,zero_add] at t
 exact t
lemma Hue.offer {f:α→A} (h:Hue a d k f) (p) {L} (lg:rangeLog f≤L):
  Offer (cold d) u (tap a f p) (rise k p*L):=by
 refine (Offer.base.copy p).weaken ?_
 rw [zero_add,sub_zero]
 exact (h.solo_le_rise p).trans (mul_le_mul_of_nonneg_left lg (rise_nonneg ..))
structure Tilt (a:Chart S ι) (d:Station C α) (k:Sector ι)
  (r:α→A) (L H:ℝ) (q:Face ι):Prop where
 via:
  ∃(l:Sector ι),l.carrier⊆ side q∧
  ∃(U V:Type) (u:α→U) (v:α→V),
   Hue a d l u∧rangeLog u≤L∧
   Hue a d k v∧rangeLog v≤L+2/H^2∧
   ∀x y,u x=u y→v x=v y→ r x=r y
variable {r:α→A} {L H:ℝ}
def spillage (L H:ℝ):=(2*L+8)/H
lemma Tilt.offer (hq:Tilt a d k r L H q) (hl:0≤L) (hh:1≤H)
  {t:ℝ} (ht:0≤ t) (size:t* ‖dual ι q‖ =H)
  (e:p= t•q+coord none):
  Offer (cold d) u (tap a r p) (rise k p*L+spillage L H):=by
 obtain ⟨l,m,_,_,_,_,i,o,j,s,b⟩:=hq.via
 refine ((i.offer p o).fetch₂ (j.offer p s) b).weaken ?_
 have hpos:0<H:=by positivity
 have vert: ‖dual ι (coord none)‖ =1:=by simp [Scene.up]
 have big: ‖dual ι (t•q)‖ =H:=by rw [map_smul,norm_smul,Real.norm_of_nonneg ht,size]
 have small:rise l p≤2/H:=by
  have sub:l.carrier⊆ side (t•q):=
    fun _ x=>mul_nonpos_of_nonneg_of_nonpos ht (m x)
  rw [le_div_iff₀ hpos,mul_comm _ H,e,←big]
  exact (rise_quadratic sub (coord none)).trans (by rw [vert];norm_num)
 have bound:rise k p≤4*H:=by
  apply (rise_le k p).trans
  rw [e,map_add]
  linarith only [norm_add_le (dual ι (t•q)) (dual ι (coord none)),vert,big,hh]
 rw [mul_add,spillage,add_left_comm]
 refine add_le_add le_rfl ((add_le_add
  (mul_le_mul_of_nonneg_right small hl)
  (mul_le_mul_of_nonneg_right bound (by positivity))).trans ?_)
 exact le_of_eq (by field_simp;ring)
lemma short {f:α→B} (e: ∀x y,r x=r y→f x= f y)
  (h:Hue a d k f) (lg:rangeLog f≤L)
  (hl:0≤L) (hh:1≤H)
  (ne:q≠0)
  (left:Tilt a d k r L H q) (right:Tilt a d k r L H (-q)):
  ∃z:ℝ,0≤z∧
   d.reel.price .cold (send 1 r+send z f)≤
    spillage L H+z*(k.mass*L):=by
 let t:=H/ ‖dual ι q‖
 have pos:0< ‖dual ι q‖ :=norm_pos_iff.mpr (by simpa)
 have ht:0≤ t:=by unfold t;positivity
 have size:t* ‖dual ι q‖ =H:=div_mul_cancel₀ _ pos.ne'
 let p:=t•q+coord none
 let s:=t•(-q)+coord none
 have high (w:Face ι): ∀ᶠ z:ℝ in atTop, ∀u∈k,w (dir u)≤z:=by
  obtain ⟨z,m⟩:=k.compact.bddAbove_image
   (show Continuous (fun u=>w (dir u)) from w.continuous.comp continuous_dir).continuousOn
  exact (eventually_ge_atTop z).mono fun _ le u mu=>(m ⟨u,mu,rfl⟩).trans le
 obtain ⟨z,hz,m,n⟩:=((eventually_ge_atTop 0).and ((high p).and (high s))).exists
 refine ⟨z,hz,?_⟩
 have i:=together e h (left.offer hl hh ht size rfl) lg hz m
 have j:=together e h (right.offer hl hh ht (by simpa using size) rfl) lg hz n
 have v:=(cold d).convex (good_record.add good_record) (good_record.add good_record)
  (show (1/2:ℝ)∈ Set.Icc 0 1 by constructor<;>norm_num)
  ((mix_tap a r p s).add (.refl (tap a f (z•coord none))))
 rw [cold_q _ (good_record.add good_record),cold_q _ (good_record.add good_record),
  cold_q _ (good_record.add good_record),
  show (1-(1/2:ℝ))•p+(1/2:ℝ)•s=(1:ℝ)•coord none by dsimp [p,s];module] at v
 rw [←show tap (K:=K) a r ((1:ℝ)•coord none)= send 1 r by rw [tap,here_vertical],
  ←show tap (K:=K) a f (z•coord none)= send z f by rw [tap,here_vertical]]
 apply v.trans
 exact (add_le_add (mul_le_mul_of_nonneg_left i (by norm_num))
  (mul_le_mul_of_nonneg_left j (by norm_num))).trans (le_of_eq (by ring))
end OAI.NumberTheory.EllipticRank.ANG
end
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square
open Gate
namespace Scenery
variable (z:Scenery) (r:Shard)
abbrev Seat:=z.stage.RowLabel r×z.stock.slot
abbrev aperture {r} (v:z.Seat r):=z.stage.site v.1.2 (z.stock.color v.2)
def audience:= ∑ᶠ v:z.Seat r,(z.aperture v).mass
abbrev Song:=z.Seat r→z.Rod
variable {r}
lemma rows:(Nat.card z.Rows:ℝ)=z.rods:=by
 rw [Nat.card_prod,Nat.card_eq_fintype_card (α:=Arch z.K),NumberField.Embeddings.card,
  Nat.cast_mul,mul_comm]
 rfl
lemma seat_floor (v:z.Seat r):z.dial.eps^100≤(z.aperture v).mass:=
 z.stage.site_lower ..
variable (r)
lemma gateWeight:
  z.stage.W=z.rods*(∑ᶠ a,z.stage.ω (z.stock.color a)):=by
 rw [Stage.W,FSum.prod]
 simp only [FSum.const, ←mul_finsum]
 have e:(Nat.card z.stage.D:ℝ)=z.stage.ratio*z.rods:=by
  change (Nat.card (z.Pad×z.Rows):ℝ)=_
  rw [Nat.card_prod,Nat.card_fin,Nat.cast_mul,rows];rfl
 rw [e,mul_assoc,mul_div_cancel_left₀ _ z.stage.ratio_pos.ne']
 rfl
lemma audience_weight:
  z.audience r*z.rods=Nat.card (z.stage.RowLabel r)*z.stage.W:=by
 rw [gateWeight,audience,FSum.prod,FSum.comm]
 simp only [aperture]
 have lab (j:z.stock.slot):=z.stage.labs_mass r (z.stock.color j)
 simp only [lab,←mul_finsum]
 ring
lemma audience_par:
  z.audience r*z.par=z.stage.E r:=by
 rw [par,←mul_assoc,audience_weight]
 rw [mul_comm]
 unfold Stage.E
 rw [mul_assoc];rfl
lemma audience_rent:
  z.audience r*z.rent=z.stage.Z r:=by
 rw [rent,←mul_assoc,audience_par];rfl
lemma audience_pos:0<z.audience r:=by
 have h:=z.stage.E_pos r
 rw [←audience_par] at h
 exact pos_of_mul_pos_left h (mul_nonneg z.rods_pos.le (by positivity))
end Scenery
end OAI.NumberTheory.EllipticRank.Casting
end
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square
namespace Scenery
open DeskTheory
variable {z:Scenery} {I:Type} [Fintype I] {s:I→Stamp} {x:ℝ}
set_option maxRecDepth 6000 in
theorem Reach.still [PrismAPI] [Spectrum.WAPI] [Laws z.theater.P]
   (r:z.Reach s x) (surcharge_le:z.kit.surcharge≤z.N)
   {α:Type} {d:Desk z.theater.P α} {f:α→z.Rod}
   (tag: ∀i,z.Hears d (s i) f)
   (soft: ∀a,z.Soft x (f a)):
   d.H f≤z.rods*z.dial.eps^101:=by
 classical
 have ep:=z.dial.eps_pos
 rcases lt_or_ge x z.fold with h|h
 · rw [show f= fun _=>0 from funext (fun _=>z.soft_zero h (soft _)),Desk.H,d.ctx.ent_const]
   exact mul_nonneg z.rods_pos.le (by positivity)
 have sp:0≤z.kit.surcharge+z.n*(x-z.fold):=
   (add_nonneg) z.kit.surcharge_nonneg (mul_nonneg (by positivity) (by linarith))
 have be:=(mul_le_mul_of_nonneg_right r.breadth ep.le).trans (Wharf.beat z.dial)
 have ee:=(mul_le_mul_of_nonneg_right
   (Frost.ell_le_breadth_profiles _ _) ep.le).trans be
 have size:1≤(z.N:ℝ)^2:=one_le_pow₀ (le_trans (by norm_num) z.dial.N_large)
 have trim:Frost.Trim z.kit (z.n*(x-z.fold)) f:=soft
 have sum:=low_strict ⟨_,ep,Wharf.small z.dial⟩ Zeta.basic r.separate
   (x:=d) (f:=f)
   (fun p j=>tag p.1 p.1.2 p.2 j)
   sp trim.width be ee size (by
     apply le_trans _ r.total
     rw [mul_sub,mul_sub]
     have wage:=Wharf.room z.dial
     change z.N+7+(z.N:ℝ)^2+z.n*(z.N*(z.N*(2*z.trim)))≤z.n*z.fold at wage
     linarith only [wage,surcharge_le])
 have t:=sum.trans (mul_le_mul_of_nonneg_left (Wharf.wage z.dial) (by positivity))
 rw [←Nat.card_eq_fintype_card,mul_left_comm (Nat.card z.L:ℝ),mul_assoc] at t
 have t' :=le_of_mul_le_mul_left t (by dsimp;positivity)
 unfold rods
 rw [mul_assoc]
 exact (inv_mul_le_iff₀ (show 0<z.deg by
   unfold deg;exact_mod_cast Module.finrank_pos)).mp t'
end Scenery
end OAI.NumberTheory.EllipticRank.Casting
end
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square
open DeskTheory Rect NumberField
namespace Scenery
variable (z:Scenery)
def depth:=2*z.bar*z.n
def sale (s:Stamp) (p:Nat.Primes) (m:ℕ) (save:ℝ):=
 Sale.Discount z.theater.P z.kit s.toBand (s.m z.n) p
  (nilcol z.K z.L) z.depth m (save*z.rent)
end Scenery
namespace Flyer
variable {z:Scenery} (f:Flyer z)
def room (d:𝓞 z.K) (t:ℝ):Prop:=
 Room f.A d f.u f.v (z.n*t)
def cash (p:Nat.Primes) (save:ℝ):=
 ∃m,z.sale f.s p m save∧m*Real.log p.val≤z.n*f.y∧
  ∀j σ,Blurred (f.A j σ) (p.val^m)
def entry:=
 (∑j,f.u j)+f.v-Frost.bill f.s z.n z.N z.deg-
  z.deg*(2*Real.exp (-(z.N:ℝ)))
def due (t:ℝ):=
 Frost.dutyB z.kit f.s z.n z.coeff z.N
  (curtain z.kit z.Pad (z.n*t) z.N)
def boxOffice:=
 utility z.n f.s f.s.t (fun j=>z.n*f.x j) (z.n*f.y) z.kit.surcharge
variable [PrismAPI] [Grading z.theater.P]
theorem cube_back (a:f.A=0):f.Backed (z.rods* ∑j,f.u j) 0:=by
 rcases f with ⟨x,y,s,A⟩
 change A=_ at a
 subst A
 let f:Flyer z:=⟨x,y,s,0⟩
 obtain ⟨B,l,h⟩:=cube_walk (P:=z.theater.P) (L:=z.L)
  z.kit z.n s f.u f.v
 exact f.parcel (B:=B) coherent_zero l h
variable (pack:Sharp.Packets z.theater.P z.coeff)
 (m:0< f.s.m z.n) (g:1≤(z.N:ℝ))
include pack m g
theorem direct_back (a:f.A=0) (v:0≤ f.v):
  f.Backed
   (z.rods*((∑j,f.u j)+(f.v-Frost.bill f.s z.n z.N 1)))
   (z.rods*Frost.duty f.s z.n z.coeff z.N f.v 0):=by
 rcases f with ⟨x,y,s,A⟩
 change A=_ at a
 subst A
 let f:Flyer z:=⟨x,y,s,0⟩
 obtain ⟨B,l,h⟩:=direct_walk (P:=z.theater.P) (L:=z.L) z.kit pack m v g f.u
 exact f.parcel (B:=B) coherent_zero l h
theorem generic_back {d t} (hd:f.room d t):
  f.Backed (z.rods*f.entry) (z.rods*f.due t):=by
 obtain ⟨r⟩:=spin_loom (P:=z.theater.P) (k:=z.kit) pack m g hd
 exact f.parcel hd.ok r.floor_low r.price
theorem rebate_back [Harvest z.theater.P] (hd:f.room 1 f.y)
  (x: ∀j,0≤ f.x j) (y:0≤ f.y)
  (pos:0≤z.depth)
  {save:Nat.Primes→ℝ} (discount: ∀p∈z.primes,f.cash p (save p)):
  f.Backed (z.rods*f.entry)
    (z.rods*(f.due f.y+z.primes.card*(z.depth*(f.boxOffice-f.entry)))-
     (∑p∈z.primes,save p)*z.rent):=by
 obtain ⟨r⟩:=spin_loom (P:=z.theater.P) (k:=z.kit) pack m g hd
 refine f.parcel hd.ok r.floor_low ?_
 have short t:z.raw t≤z.n*t:=by
  unfold Scenery.raw
  gcongr
  apply sub_le_self;unfold Scenery.fold;positivity
 have le:z.rods*f.entry+r.gap≤z.rods*f.boxOffice:=
  r.floor_gap.trans <| guest_batch one_ne_zero
    (fun j=>mul_nonneg (Nat.cast_nonneg _) (x j)) (mul_nonneg (Nat.cast_nonneg _) y)
    le_rfl (fun _=>short _) (short _) r.load
 rw [le_sub_iff_add_le,Finset.sum_mul]
 refine (r.remit pos discount).trans ?_
 change z.rods*f.due f.y+_≤_
 rw [mul_add]
 refine add_le_add le_rfl ?_
 rw [mul_left_comm z.rods,mul_left_comm z.rods]
 gcongr
 rw [mul_sub,le_sub_iff_add_le,add_comm]
 exact le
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
namespace Theater
variable (T:Theater S v α)
structure Rehearsal where
 J:Job S v α
 held:J.word.All (T.c.Holds (S.core J.center))
 first:Block J
namespace Rehearsal
variable {T} (R:T.Rehearsal)
def atLog (u:Log S L α):Trial R.J:=
 ⟨α,id,Function.surjective_id,T.showAt u,by rw [Word.map_id];exact R.held⟩
lemma installed {u:Log S L α} {B:Block R.J} (l:B.tape≤u.1):
  (R.atLog u).Has B:=by
 change copy id B.tape≤u.1
 rwa [copy_id]
structure Cue (B:Block R.J) (x:T.Voice) (z:Sig S L α):Prop where
 own:B.Owns z
 tap: ∃a:ℝ, ∀t:Trial R.J,t.Has B→
  t.W.Tap (signalPull t.f z) (rod (S.core 0) a)
 voicing (u:Log S L α):B.tape≤u.1→(T.showAt u).val 0 z=x u
lemma Cue.eval {B:Block R.J} {x:T.Voice} {z} (h:R.Cue B x z)
  {u:Log S L α} (l:B.tape≤u.1):(T.showAt u).Eval 0 z:=by
 obtain ⟨a,tap⟩:=h.tap
 have t:(T.showAt u).Eval 0 (signalPull id z):=
  (tap (R.atLog u) (R.installed l)).eval
 rwa [sig_id] at t
def stage:Filter (Block R.J) where
 sets:={s | ∀B,R.first≤B→ ∃A,B≤A∧ ∀G,A≤ G→G∈ s}
 univ_sets B _:=⟨B,le_rfl,by simp⟩
 sets_of_superset h f _ l:=
  let ⟨_,e,g⟩:=h _ l
  ⟨_,e,fun _ le=>f (g _ le)⟩
 inter_sets h k B l:=
  let ⟨A,a,u⟩:=h B l
  let ⟨_,g,w⟩:=k A (l.trans a)
  ⟨_,a.trans g,fun _ le=>⟨u _ (g.trans le),w _ le⟩⟩
omit [Finite α] [Nonempty α] in
instance:R.stage.NeBot:=Filter.neBot_iff.mpr (by
 intro eq
 have h: ∀ᶠ _ in R.stage,False:=by simp [eq]
 obtain ⟨_,_,k⟩:=h _ le_rfl
 exact k _ le_rfl)
omit [Finite α] [Nonempty α] in
lemma began: ∀ᶠ B in R.stage,R.first≤B:=
 fun B l=>⟨B,le_rfl,fun _ le=>l.trans le⟩
def Plays (x:T.Voice):= ∀ᶠ B in R.stage, ∃z,R.Cue B x z
lemma silence:R.Plays 0:=
 .of_forall fun _=>⟨0,by simp [Block.Owns,Own,vars],
  ⟨0,fun t _=>by rw [map_zero];exact t.W.tap_zero _⟩,fun u _=>(T.showAt u).val_zero _⟩
variable {R} {x y:T.Voice}
lemma Plays.sub (h:R.Plays x) (g:R.Plays y):R.Plays (x-y):=by
 unfold Plays at*
 filter_upwards [h,g] with B f k
 obtain ⟨z,hz⟩:=f
 obtain ⟨w,hw⟩:=k
 obtain ⟨a,ta⟩:=hz.tap
 obtain ⟨b,tb⟩:=hw.tap
 refine ⟨z-w,hz.own.sub hw.own,⟨min a b,fun t e=> ?_⟩,fun u l=> ?_⟩
 · rw [map_sub]
   exact ((ta t e).lower (min_le_left ..)).sub ((tb t e).lower (min_le_right ..))
 · rw [(hz.eval _ l).val_sub (hw.eval _ l),hz.voicing _ l,hw.voicing _ l]
   rfl
lemma Plays.add (h:R.Plays x) (g:R.Plays y):R.Plays (x+y):=by
 simpa using h.sub (R.silence.sub g)
lemma Plays.mul (h:R.Plays x) (g:R.Plays y):R.Plays (x*y):=by
 unfold Plays at*
 filter_upwards [h,g] with B f k
 obtain ⟨z,hz⟩:=f
 obtain ⟨w,hw⟩:=k
 obtain ⟨a,ta⟩:=hz.tap
 obtain ⟨b,tb⟩:=hw.tap
 refine ⟨z*w,hz.own.mul hw.own,⟨a+b,fun t e=> ?_⟩,fun u l=> ?_⟩
 · rw [map_mul]
   exact (ta t e).mul_rod (tb t e)
 · rw [(hz.eval _ l).val_mul (hw.eval _ l),hz.voicing _ l,hw.voicing _ l]
   rfl
lemma Plays.sum {f:I→T.Voice} (h: ∀i,R.Plays (f i)) (s:Finset I):
  R.Plays (fun u=> ∑i∈ s,f i u):=by
 induction s using Finset.cons_induction with
 | empty=>simp;exact R.silence
 | cons i _ _ ih=>
  simp only [Finset.sum_cons]
  exact (h i).add ih
lemma play_word (w:Word S L α) (held: ∀t:Trial R.J,
  (w.map t.f).All (t.W.c.Holds (S.core 0))):
  R.Plays (fun u=>(T.showAt u).value 0 w):=by
 intro B _
 obtain ⟨A,d,z,o,a,k⟩:=B.compile w held
 refine ⟨A,d,fun G g=>⟨z,o.up g,
  ⟨a,fun t e=>(k t (e.down g)).1⟩,fun u l=> ?_⟩⟩
 rw [←sig_id z]
 simpa only [atLog,Word.map_id] using!
  (k (R.atLog u) ((R.installed l).down g)).2
variable {U:Set C.M} {s:Gates C}
lemma Plays.project (h:R.Plays x) (p:Virtual.Path U s):
   ∀ᶠ B in R.stage, ∃z,R.Cue B (fun u=>(T.showAt u).e 0 C U (x u)) z∧
    ∀u:Log S L α,B.tape≤u.1→(T.showAt u).Keeps z 0 s:=by
 intro B l
 obtain ⟨A,d,e⟩:=h B l
 obtain ⟨z,hz⟩:=e A le_rfl
 obtain ⟨a,ta⟩:=hz.tap
 have ax:=Finset.mem_singleton_self (axis C 0 a)
 obtain ⟨G,g,y,o,k⟩:=Block.project hz.own (fun t e=>
   World.tapped_singleton.mpr (by rw [plot_axis];exact ta t e)) ax p
 refine ⟨G,d.trans g,fun _ j=>⟨y,⟨o.up j,⟨a,fun t e=>
   (k t (e.down j)).tapped.on_axis ax⟩,fun u l=> ?_⟩,fun u l=> ?_⟩⟩
 · rw [←hz.voicing u (show A.tape≤u.1 from le_trans (g.trans j) l)]
   rw [←sig_id y,←sig_id z]
   exact (k _ ((R.installed l).down j)).val ax
 · rw [←sig_id y]
   exact (k _ ((R.installed l).down j)).keeps
lemma Plays.cut (h:R.Plays x) (w:IsCell U):
  R.Plays (fun u=>(T.showAt u).e 0 C U (x u)):=
 (h.project (path w).choose_spec).mono fun _ ⟨_,c,_⟩=>⟨_,c⟩
lemma Plays.dial (h:R.Plays x) (w:C.Window U):
  ∀ᶠ B in R.stage, ∀b:Log S L α,B.tape≤b.1→
    T.Dial b U (fun u=>(T.showAt u).e 0 C U (x u)):=by
 obtain ⟨s,p⟩:=path w.cell
 have away:=p.dichotomy.resolve_left (by
  obtain ⟨i,l⟩:=w.bounded
  exact fun a=>(l a).1.not_ge i.pos.le)
 refine (h.project p).mono ?_
 rintro B ⟨z,c,k⟩ b l
 exact ⟨z,s,c.own.mono l,p.eq.subset,fun u le=>
  ⟨c.eval _ (l.trans le),c.voicing _ (l.trans le),(k u (l.trans le)).guard,away⟩⟩
end Rehearsal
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
open scoped Classical
structure Trampoline {X Y F:Type} [AddCommGroup X] [AddCommGroup Y]
  {fuel:Station E.C F} (f:E.Seat fuel) (p:Station E.C X)
  (x:E.Ω→X) (y:E.Ω→Y) (yp:E.Seat p→E.Ω→Y)
  (m b cap loss ε:ℝ):Prop where
 xknown (τ:E.Trace):τ.Live (tap x+tap f.sym) y
 pknown (z:E.Seat p) (τ:E.Trace):τ.Live (tap z.sym+tap f.sym) (yp z)
 copy (z:E.Seat p) (τ:E.Trace):
  τ.May (tap (x+z.sym) 1) (tap (x+z.sym)) cap
 forward (z:E.Seat p) (τ:E.Trace):
  τ.May (tap (y+yp z) (1+b)) (tap (x+z.sym) 1+tap f.sym m) ε
 up (z:E.Seat p) (τ:E.Trace):
  τ.May (tap (yp z) 1) (tap z.sym 1+tap f.sym) ε
 down (z:E.Seat p) (τ:E.Trace):
  τ.May (tap (yp z) (-(1+b))) (tap z.sym (-1)+tap f.sym (-m)) ε
 active (z:E.Seat p) (h:f.root≠z.root):
  cap≤(Trace.start {f.root,z.root}).H (tap z.sym+tap f.sym) (yp z)+loss
def Bounce {X Y F:Type} {fuel:Station E.C F} (f:E.Seat fuel)
  (x:E.Ω→X) (y:E.Ω→Y) (m b err:ℝ):Prop:=
 ∀(τ:E.Trace) (_:f.root∉ τ.roots) (A:Exact E.Ω),
  τ.Good (A+tap x)→
  τ.p (A+tap x 1)+m*E.rate fuel≤
   (τ.enlarge {f.root}).p (A+tap x+tap f.sym m+tap y (1+b))+err
end Env
end OAI.NumberTheory.EllipticRank.LEX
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
variable {K α β:Type} [Field K] [NumberField K] {p:Nat.Primes} {v:FinEmb K p}
 {C:Config.Costs S K}
 {ts:Multiset (Test S (Cp p) α)} {us:Multiset (Test S (Cp p) β)}
 {c:Config S K α} {d:Config S K β}
 {t:Tape S (Cp p) α} {u:Tape S (Cp p) β}
section
omit [NumberField K]
lemma valid_add (hc:Valid c ts) {a:Config S K α} (ha:a.Good):Valid (c+a) ts:=
 ⟨hc.config.add ha,fun b m=>all_imp (hc.held b m) (fun _ h=>h.add)⟩
lemma pull_member (hc:Valid c ts) (f:β→α) {b} (hb:b∈ ts.map (ATest.pull f)):
  b.Held (Config.pull f c):=by
 obtain ⟨b,m,rfl⟩:=Multiset.mem_map.mp hb
 change (b.word.map f).All _
 rw [Word.all_map]
 exact all_imp (hc.held b m) fun _ h=>h.pull f
lemma valid_prod (hc:Valid c ts) (hd:Valid d us):
   Valid (c.prod d) (ts.map (ATest.pull Prod.fst)+us.map (ATest.pull Prod.snd)):=by
 refine ⟨hc.config.prod hd.config,fun _ m=> ?_⟩
 rcases Multiset.mem_add.mp m with h | h
 · exact all_imp (pull_member hc _ h) (fun _ g=>g.add)
 · exact all_imp (pull_member hd _ h) (fun _ g=>g.add_left)
end
namespace Pool
variable (P:Pool C v) [Finite α] [Nonempty α] [Finite β] [Nonempty β]
lemma pull (hc:Valid c ts) (e:β≃ α):
  P.price (Config.pull e c) (ts.map (ATest.pull e))=P.price c ts:=by
 obtain ⟨t,j⟩:=implement v ts
 exact P.eq_tape ⟨hc.config.pull e.injective,fun _=>pull_member hc e⟩ hc
  (j.copy e.surjective) j (fun E=>E.pull hc.config.good e)
lemma prod (hc:Valid c ts) (hd:Valid d us):
  P.price (c.prod d) (ts.map (ATest.pull Prod.fst)+us.map (ATest.pull Prod.snd))=
   P.price c ts+P.price d us:=by
 obtain ⟨t,j⟩:=implement v ts
 obtain ⟨u,k,g⟩:=implement_fresh v us (used_fin t)
 have f:Function.Surjective (@Prod.fst α β):=fun a=>⟨(a,Classical.ofNonempty),rfl⟩
 have s:Function.Surjective (@Prod.snd α β):=fun b=>⟨(Classical.ofNonempty,b),rfl⟩
 have m:=(j.copy f).add (k.copy s) (by rwa [Apart,used_copy f,used_copy s])
 rw [price,price,price, ←P.E.add]
 apply congrArg _
 funext i
 apply EReal.coe_injective
 rw [←P.cost m (valid_prod hc hd)]
 exact (P.eng i).prod hc.config.good hd.config.good g _ _ (P.cost j hc i) (P.cost k hd i)
lemma mono (hc:Valid c ts) {d:Config S K α} {us} (hd:Valid (c+d) (ts+us)):
  P.price c ts≤P.price (c+d) (ts+us):=by
 obtain ⟨t,j⟩:=implement v ts
 obtain ⟨u,k,g⟩:=implement_fresh v us (used_fin t)
 rw [←add_zero (P.price _ (ts+us))]
 apply P.le_tape hc hd j (j.add k g)
 intro E
 rw [EReal.coe_zero,add_zero]
 have gd:=(Config.good_add.mp hd.config.good).2
 exact (E.mono hc.config.good gd).trans (k.mono (W:=j.site E (valid_add hc gd)) g
  (fun _ m=>hd.held _ (Multiset.mem_add.mpr (.inr m))))
lemma convex (hc:Valid c ts)
  {d e:Config S K α} {us ws} (hd:Valid d us) (he:Valid e ws)
  {x:ℝ} (hx:x∈ Set.Icc 0 1) (hm:Config.Mix x c d e) (hw:ATest.Mix x ts us ws):
  P.price e ws≤(1-x)*P.price c ts+x*P.price d us:=by
 obtain ⟨t,u,w,j,k,l,g,-⟩:=mix_impl v hw finite_empty
 rw [price,price,price,←P.E.const_mul,←P.E.const_mul,←P.E.add]
 refine P.E.mono (P.info he).1
  (((P.info hc).1.const_mul _).add ((P.info hd).1.const_mul _)) fun i=> ?_
 rw [←EReal.coe_le_coe_iff,←P.cost l he]
 exact (P.eng i).convex hc.config.good hd.config.good he.config.good hx hm g _ _
  (P.cost j hc i) (P.cost k hd i)
lemma free (hc:Valid c ts) {x:S.Site} {B:Type} {f:α→B} (h:c.Holds x f):
  P.price (c+Config.record x f) ts=P.price c ts:=by
 obtain ⟨t,j⟩:=implement v ts
 exact P.eq_tape (valid_add hc Config.good_record) hc j j
  (fun E=>E.free hc.config.good h)
lemma move {x y:S.Site} {d} (h:Scene.Step x y d) {B:Type} {f:α→B}
  (hx:Valid (c+Config.record x f) ts) (hy:Valid (c+Config.record y f) ts):
  P.price (c+Config.record y f) ts≤P.price (c+Config.record x f) ts+d*Config.rangeLog f:=by
 obtain ⟨t,j⟩:=implement v ts
 exact P.le_tape hy hx j j (fun E=>E.move (Config.good_add.mp hx.config.good).1 h f)
lemma copy (hc:Valid c ts) (F:Frame S) {s r:Finset F.M} (hs:s.Nonempty) (hr:s⊆r)
  {B:Type} {f:α→B} (h: ∀x∈ s,c.Holds (F.site x) f):
  P.price (c+ ∑x∈r,Config.record (F.site x) f) ts≤
    P.price c ts+(gwidth r-gwidth s)*Config.rangeLog f:=by
 obtain ⟨t,j⟩:=implement v ts
 exact P.le_tape (valid_add hc (by simp)) hc j j
  (fun E=>E.copy hc.config.good F hs hr h)
lemma mask_zero (hc:Valid c ts) (b f x):
  P.price (c+Config.mask b f x 0) ts=P.price (c+Config.record (S.core x) f) ts:=by
 obtain ⟨t,j⟩:=implement v ts
 exact P.eq_tape (valid_add hc (by simp)) (valid_add hc Config.good_record) j j
  (fun E=>E.mask_zero hc.config.good b f x)
end Pool
end OAI.NumberTheory.RankCircuits.Virtual
end
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square
open Gate DeskTheory
lemma subadd {F:Flow} [Flow.Laws F] {I A:Type} [Finite I]
  (c:Flow.Ctx F) (f:c.Ω→I→A):
  c.ent f≤ ∑ᶠ i,c.ent (fun a=>f a i):=by
 let:=Fintype.ofFinite I
 rw [finsum_eq_sum_of_fintype]
 exact Frost.subarray ..
namespace Scenery
variable {z:Scenery} {r:Shard}
lemma seating {F:Flow} [Flow.Laws F] {A:Type} (c:Flow.Ctx F) (f:c.Ω→z.Seat r→A)
  (x:ℝ) (h: ∀v,c.ent (fun a=>f a v)≤(z.aperture v).mass*(z.par*x)):
  c.ent f/z.stage.E r≤x:=by
 rw [div_le_iff₀' (z.stage.E_pos _), ←z.audience_par,mul_assoc,audience,finsum_mul]
 exact (subadd c f).trans (FSum.le h)
variable {I:Type} [Fintype I] {s:I→Stamp} {x:ℝ}
theorem Reach.quiet [PrismAPI] [Spectrum.WAPI] [Laws z.theater.P]
   (h:z.Reach s x) (surcharge_le:z.kit.surcharge≤z.N)
   {α:Type} {d:Desk z.theater.P α} {f:α→z.Song r}
   (tag: ∀i v,z.Hears d (s i) (fun a=>f a v))
   (soft: ∀a v,z.Soft x (f a v)):
   d.H f/z.stage.E r≤1/z.n:=by
 refine seating d.ctx f _ (fun v=> ?_)
 apply (h.still surcharge_le (fun i=>tag i v) (fun a=>soft a v)).trans
 rw [par,mul_assoc,mul_one_div_cancel (show (z.n:ℝ)≠0 from z.stage.n_pos.ne'),mul_one,
   mul_comm z.rods]
 refine mul_le_mul_of_nonneg_right ((pow_le_pow_of_le_one ?_ ?_ (by decide)).trans
   (z.seat_floor v)) z.rods_pos.le
 · exact z.dial.eps_pos.le
 · exact (one_le_inv₀ z.dial.eps_pos).mp
     ((one_le_pow₀ ((by norm_num:(1:ℝ)≤1000000).trans z.dial.M_large)).trans z.dial.M_eps')
end Scenery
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
namespace Theater
variable (T:Theater S v α) (base:Log S L α)
variable {ts:Multiset (Test S L α)} {p:Tape S L α}
def Passes (ts:Multiset (Test S L α)) (u:Log S L α):=
 ∀t∈ ts,Pass (T.showAt u).profile t
lemma enter (held: ∀t∈ ts,(t:Test S L α).Held T.c)
  (i:Impl v ts p) (d:Apart base.1 p)
  (b:ℝ) (paid:T.cost (base.1+p)≤b):
  T.Reach base b (T.Passes ts):=by
 let w:Log S L α:=⟨_,base.2.add i.physical⟩
 refine ⟨w,(le_self_add:base.1≤w.1),?_,paid,fun u le _ m=>
  i.pass m (le_add_self.trans le) (held _ m)⟩
 intro q phys hq
 change _≤T.cost (base.1+p+q)
 rw [add_right_comm base.1 p]
 refine i.mono (W:=T.showAt ⟨_,base.2.add phys⟩) ?_ held
 change Apart (base.1+q) p
 refine (apart_add.mpr ⟨d.symm,hq.mono_left ?_⟩).symm
 exact fun _ h=>⟨used_mono le_add_self h,disjoint_right.mp d h⟩
variable {base}
lemma pay_pass (held: ∀t∈ ts,(t:Test S L α).Held T.c)
  (i:Impl v ts p) (d:Apart base.1 p)
  (pass: ∀u,base≤u→T.Passes ts u):
  T.cost (base.1+p)≤T.cost base.1:=by
 induction i generalizing base with
 | zero=>simp
 | @single t p z P=>
  have h:=pass ⟨_,base.2.add P.physical⟩ (le_self_add:base.1≤base.1+p) t (by simp)
  unfold cost
  simpa only [fee,mul_zero,add_zero,EReal.coe_zero] using!
    P.buy (W:=T.showAt base) (apart_add.mp d).1 (held t (by simp))
     (show Accept t 0 0 by simp [Accept])
     (by unfold Near depth;simpa [Pass] using! h)
 | @add _ a _ _ i _ g l r=>
  obtain ⟨d₁,d₂⟩:=apart_add.mp d
  rw [←add_assoc]
  simp only [Multiset.mem_add,or_imp,forall_and] at held
  refine le_trans (r (base:=⟨_,base.2.add i.physical⟩) held.2
    (apart_add.mpr ⟨d₂.symm,g.symm⟩).symm ?_) (l held.1 d₁ ?_)
  · exact fun u lu _ m=>pass u
     ((le_self_add:base.1≤base.1+a).trans lu) _ (Multiset.mem_add.mpr (.inr m))
  · exact fun u lu _ m=>pass u lu _ (Multiset.mem_add.mpr (.inl m))
lemma exit (held: ∀t∈ ts,(t:Test S L α).Held T.c)
   {b P q} (h:T.Reach base b (fun u=>T.Passes ts u∧P u))
   (cmd:T.Cmd base P q):
   ∃p,Impl v ts p∧Apart base.1 p∧T.cost (base.1+(p+q))≤b:=by
 obtain ⟨t,l,k,paid,out⟩:=h
 obtain ⟨p,i,d⟩:=implement_fresh v ts (used_fin t.1)
 refine ⟨p,i,d.mono_left (used_mono l),
   (k _ (i.physical.add cmd.physical) ?_).trans ?_⟩
 · rw [used_add,disjoint_union_right]
   exact ⟨d.mono_left sdiff_subset,
     disjoint_left.mpr fun _ hx hy=>hx.2 (cmd.footprint hy)⟩
 · rw [←add_assoc]
   let u:Log S L α:=⟨_,t.2.add i.physical⟩
   have lu:t≤u:=(le_self_add:t.1≤u.1)
   exact (cmd.install u (l.trans lu) (fun _ le=>(out _ (lu.trans le)).2)).trans
     ((T.pay_pass (base:=t) held i d (fun _ le=>(out _ le).1)).trans paid)
lemma Rehearsal.free {T:Theater S v α} (R:T.Rehearsal) (B:Block R.J)
  (phys:Physical p) (d:Disjoint (used p \ used R.J.seed) (used B.tape)):
  T.cost (B.tape+p)=T.cost (R.J.seed+p):=by
 rw [add_comm _ p,add_comm _ p]
 simpa only [atLog,copy_id] using! B.free (R.atLog ⟨_,phys⟩) d
end Theater
end OAI.NumberTheory.EllipticRank.Apex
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
variable {K α β:Type} [Field K] [NumberField K] {p:Nat.Primes} {v:FinEmb K p}
 {C:Config.Costs S K}
 {ts:Multiset (Test S (Cp p) α)} {us:Multiset (Test S (Cp p) β)}
 {c:Config S K α} {d:Config S K β}
 {t:Tape S (Cp p) α} {u:Tape S (Cp p) β}
namespace Pool
variable (P:Pool C v) [Finite α] [Nonempty α]
lemma add_test (hc:Valid c ts)
  {t:Test S (Cp p) α} (ht:t.Held c)
  (a b:ℝ) (ok:Accept t a b) (near:Near (worst v c ts) t a b):
  P.price c (ts+{t})≤P.price c ts+fee t.F t.U a b:=
 P.le_fee (valid_test hc ht) hc (fun E=>quote_test E (intV v) hc ht ok near)
lemma add_sensor (hc:Valid c ts)
  (z:Sensor K α) {x} (hx:Interior z x) (hr:c.Holds (S.core x) z.read)
  (F:Frame S)
  (hm:Slabs (worst v c ts x) (readWord S v z) F (z.lo x) (z.hi x) (z.tent x)):
  P.price (c+Config.sensor z) ts=P.price c ts:=by
 obtain ⟨t,j⟩:=implement v ts
 apply P.eq_tape (valid_add hc (Config.good_sensor.mpr hx.size.le)) hc j j
 intro E
 have model:=j.theory (W:=j.site E hc) (intV v) le_rfl hc
 apply World.install_sensor (W:=j.site E hc) (F:=F) (intV v) hx hr
 exact fun i l r a h=>(model.le x _).trans (hm i l r a h)
lemma add_shift (hc:Valid c ts)
  {z} (hz:z∈c.sensors)
  {x} (hx:Interior z x) (hr:c.Holds (S.core x) z.read)
  {d:ℝ} (hd:0≤d) (hy:Interior (slide z d) x):
  P.price (c+Config.sensor (slide z d)) ts≤
    P.price c ts+d*max 0 (Real.log ((slide z d).hi x/(slide z d).lo x)):=by
 obtain ⟨t,j⟩:=implement v ts
 exact P.le_tape (valid_add hc (Config.good_sensor.mpr hy.size.le)) hc j j
  (fun E=>World.shift_sensor (W:=j.site E hc) (intV v) hz hx hr hd hy)
lemma bit (F:Frame S) (d ε:ℝ) (hd:0<d) (he:0< ε):
  ∃T, ∀{α:Type} [Finite α] [Nonempty α]
   {c:Config S K α} {ts},Valid c ts→
   ∀{x} {z:α→Bool},c.Holds (S.core x) z→
   Quiet F d ε T (worst v c ts x) z→
   P.price (c+Config.record (S.core (x+d)) z) ts≤P.price c ts+ ε:=by
 obtain ⟨T,h⟩:=copy_bit (intV v) F d ε hd he
 refine ⟨T, ?_⟩
 intro α _ _ c ts hc x z hz q
 obtain ⟨t,j⟩:=implement v ts
 apply P.le_tape (valid_add hc Config.good_record) hc j j
 intro E
 have model:=j.theory (W:=j.site E hc) (intV v) le_rfl hc
 exact h (j.site E hc) hz (fun i m=>(model.le x _).trans (q i m))
def arena:Spectrum.Arena C v:={
 cost:=P.price
 N c ts:=worst v c ts
 compact:=compact _ _
 stable:=stable _ _
 base:=P.base
 prod hc _ _:=P.prod hc
 pull:=P.pull
 mono:=P.mono
 free:=P.free
 convex:=P.convex
 move:=P.move
 copy:=P.copy
 mask_zero:=P.mask_zero
 model _ _ _ _ _:=((worst_theory v _ _).model _).map _
 extend:=by
  intro α β _ _ _ _ c ts _ m f _ x w _ d us _
  exact ((worst_theory v _ _).restrict (d:=d) (us:=us) m f).le x w
 transport _:=(worst_theory v _ _).transport
 wall _:=(worst_theory v _ _).wall
 test _:=(worst_theory v _ _).test
,add_test:=P.add_test
 sensor _:=(worst_theory v _ _).sensor
,add_sensor:=P.add_sensor
,add_shift_sensor:=P.add_shift
 copy_bit:=P.bit }
end Pool
theorem arena (a:Agree C v):Nonempty (Spectrum.Arena C v):=
 (pool a).map Pool.arena
end OAI.NumberTheory.RankCircuits.Virtual
end
end
end
