import Conjectures.Bsd.ClosureErVerbatimHxArchiveW28Reserve.V033
/- SPDX-License-Identifier: Apache-2.0
  Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2. -/
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostEq → pEq33, AlmostLE → pLe33
open OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog renaming models_push → mP3
open OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog renaming models_empty → mE3
open OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog renaming empty → eP3
open OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog renaming rep_read → rP3
open OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog renaming push → pP3
open OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog renaming rep_readType → rT3
open OAI.NumberTheory.RankCircuits.NSA.ShelfModel renaming Stage → sG3
open OAI.NumberTheory.RankCircuits.NSA.ShelfModel renaming Sample → sS3
open OAI.NumberTheory.RankCircuits.NSA.G31
namespace OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.Growth
section
variable {F:Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
variable {g x y z a b c d m n w v:F}
private theorem big32 (p:Much g 1 x) (a:AlmostEq v x y):Much g 1 y:=by
 intro h
 have e:Much v (x-y) 1:=a
 have f:Grow g (x-y) 1:=Grow.of_abs_le e.abs_lt.le
 exact p (by simpa only [sub_add_cancel] using f.add h)
private theorem div32 (p:Much g 1 x) (k:Grow g a 1):Much g (a/x) 1:=by
 intro h
 have f:=h.mul (Grow.refl x)
 rw [one_mul,div_mul_cancel₀ _ p.nonzero] at f
 exact p (f.trans k)
private theorem error32 (p:Much g 1 x) (k:Grow g a 1) :
  Much g (x*(9*((a+1)/(x*x)))) 1∧Much g (9*((a+1)/(x*x))) 1:=by
 have o:=Grow.refl (g:=g) (1:F)
 have n:Grow g 9 1:=by
  convert Grow.nsmul (g:=g) (1:F) 9 using 1 <;> norm_num
 have m:=n.mul (k.add o)
 rw [one_mul] at m
 have v:=div32 p m
 have w:=div32 p v.grow
 have q:=p.nonzero
 constructor
 ·convert v using 1 <;> field_simp
 ·convert w using 1 <;> field_simp
private theorem ratio32 (p:Much g 1 x) (k:Grow g a 1) (u:0 < x) (e:x*(y-z)≤a) :
  AlmostLE g y z:=bound31 (div32 p k) ((le_div_iff₀' u).mpr e)
private theorem still33 (e:AlmostLE g a b) (i:AlmostLE g b c)
  (j:AlmostLE g b d) (k:c+d+x*(2*x)≤a+b):Much g x 1:=by
 have p:Much g (max (a-b) 0) 1:=e
 have q:Much g (max (b-c) 0) 1:=i
 have r:Much g (max (b-d) 0) 1:=j
 have z:Much g (x*x) 1:=by
  refine Grow.trans_much (Grow.of_abs_le ?_) ((p.add q).add r)
  rw [abs_of_nonneg (mul_self_nonneg _)]
  apply le_trans _ (le_abs_self _)
  nlinarith only [k,le_max_left (a-b) 0,le_max_left (b-c) 0,
   le_max_left (b-d) 0,mul_self_nonneg x]
 intro h
 exact z (by simpa only [one_mul] using h.mul h)
private theorem best33 (u:Much g 1 x) (p:0 < x)
  (h:AlmostLE g (x*y - (a*m+m^2)) (x*z - (a*n+n^2)))
  (l:AlmostLE g z y) (d:Grow g a 1) (dm:Grow g m 1) (dn:Grow g n 1) :
  AlmostEq g z y:=by
 have r:Much g (max ((x*y-(a*m+m^2))-(x*z-(a*n+n^2))) 0) 1:=h
 have bm:Grow g (a*m+m^2) 1:=by
  simpa only [one_mul,pow_two] using (d.mul dm).add (dm.mul dm)
 have bn:Grow g (a*n+n^2) 1:=by
  simpa only [one_mul,pow_two] using (d.mul dn).add (dn.mul dn)
 have bd:Grow g (-(a*n+n^2)) 1 :=
  Grow.trans (Grow.of_abs_le (abs_neg _).le) bn
 refine close31 l (ratio32 u ((r.grow.add bm).add bd) p ?_)
 linarith only [le_max_left ((x*y-(a*m+m^2))-(x*z-(a*n+n^2))) 0]
private theorem toll33 (p:AlmostEq g a (x+c*m)) (h:Much g (v+w) 1)
  (hc:0≤c) (hc':c≤1) (s:x≤y+w) (t:y≤x+v)
  (dm:m≤n+v) (dn:n≤m+w) (pv:0≤v) (pw:0≤w) :
  AlmostEq g a (y+c*n):=by
 refine chain31 p (Grow.trans_much (Grow.of_abs_le ?_) h)
 apply le_trans _ (le_abs_self _)
 apply abs_le.mpr
 constructor <;> linarith only [s,t,mul_le_mul_of_nonneg_left dm hc,
  mul_le_mul_of_nonneg_left dn hc,mul_le_of_le_one_left pv hc',mul_le_of_le_one_left pw hc']
end
end OAI.NumberTheory.RankCircuits.NSA
namespace OAI.NumberTheory.RankCircuits.NSA
section
variable {A:Sort*} {B:A → Type*} {C: ∀ a,B a → Type*}
 {S T U:Space} [Law A S] [∀ a,Law (B a) T] [∀ a b,Law (C a b) U]
private theorem app31 {f: ∀ i x,C i x} {u: ∀ i,B i} (hf:Legal f) (hu:Legal u) :
  Legal (fun i=>f i (u i)) :=
 legal_fun fun _ _ h=>(hf.map h).app (hu.map h)
end
section
variable {A:Sort*} {B:Type*} {C:B → Type*}
 {S T U:Space} [Law A S] [Law B T] [∀ b,Law (C b) U]
private theorem comp31 {f: ∀ x,C x} {u:A → B} (hf:Legal f) (hu:Legal u) :
  Legal (fun i=>f (u i)) :=
 legal_fun fun _ _ h=>hf.map (hu.map h)
end
section
variable {A:Type*} {B:Type*} {C:A → B → Type*}
 {S T U:Space} [Law A S] [Law B T] [∀ a b,Law (C a b) U]
private theorem flip31 {f: ∀ i j,C i j} (hf:Legal f):Legal (fun j i=>f i j) :=
 legal_fun fun _ _ h=>plot_fun fun _ r _ k=>(hf.map k).app (h.reindex r)
end
private theorem cp33 {α:Sort*} {β:Type*} {S T:Space}
  [Law α S] [Law β T] {x:β} (h:Legal x):Legal (fun _:α=>x) :=
 legal_fun fun _ _ _=>h.plot
end OAI.NumberTheory.RankCircuits.NSA
noncomputable section
namespace OAI.NumberTheory.RankCircuits.SQ
open NSA
open scoped Classical
variable {G:Scale} {I:NSA.Obj.{0}} [HFinite I] [Nonempty I] [Testable I]
private theorem ac32 (x:G.R):avg (fun _:I=>x)=x :=
 rexpect_const (HDist.unif I) x
section
variable {f g:I → G.R}
private theorem am32 (p:Legal f) (q:Legal g) (e: ∀ i,f i≤g i) :
  avg f≤avg g:=reval_mono (HDist.measure (HDist.unif I)) p q e
private theorem aa32 (p:Legal f) (q:Legal g) :
  avg f + avg g=avg (fun i=>f i + g i):=(reval_add (HDist.measure (HDist.unif I)) p q).symm
private theorem as32 (p:Legal f) (q:Legal g) :
  avg f - avg g=avg (fun i=>f i - g i):=(reval_sub (HDist.measure (HDist.unif I)) p q).symm
private theorem ak32 (c:G.R) (p:Legal f) :
  c * avg f=avg (fun i=>c * f i):=(reval_mul (HDist.measure (HDist.unif I)) c p).symm
private theorem pl32 (p:Legal f) (q:Legal g):Legal (fun i=>f i + g i) :=
 app31 (comp31 (Scale.legal_add (G:=G)) p) q
private theorem ml32 (c:G.R) (p:Legal f):Legal (fun i=>c * f i) :=
 comp31 ((Scale.legal_mul (G:=G)).app (legal_all c)) p
private theorem sl33 (p:Legal f) (q:Legal g):Legal (fun i=>f i - g i) :=
 app31 (comp31 (Scale.legal_sub (G:=G)) p) q
private theorem c33 (x:G.R):Legal (fun _:I=>x):=cp33 (legal_all _)
private theorem gap33 {v u:I → G.R} (p:Legal f) (q:Legal g)
  (r:Legal v) (s:Legal u) (a b:G.R)
  (h: ∀ i,a*(f i-g i)≤b*(v i+1-u i)) :
  a*(avg f-avg g)≤b*(avg v+1-avg u):=by
 have c:=c33 (I:=I) (1:G.R)
 have e:=am32 (ml32 a (sl33 p q)) (ml32 b (sl33 (pl32 r c) s)) h
 rwa [← ak32 a (sl33 p q),← ak32 b (sl33 (pl32 r c) s),← as32 p q,
  ← as32 (pl32 r c) s,← aa32 r c,ac32] at e
private theorem shift33 (p:Legal f) (q:Legal g) (c:G.R)
  (h: ∀ i,f i=g i + c):avg f=avg g + c:=by
 have e:=aa32 q (c33 (I:=I) c)
 rw [ac32] at e
 exact (congrArg avg (funext h)).trans e.symm
private theorem same33 {s:Scale} (p:Legal f) (a:G.R)
  (h: ∀ i,s.Tiny (f i - a).val):s.Tiny (avg f - a).val:=by
 obtain ⟨i,u⟩:= p.exists_max
 obtain ⟨j,l⟩:= p.exists_min
 have x:=am32 p (c33 (f i)) u
 have y:=am32 (c33 (f j)) p l
 rw [ac32] at x y
 refine close31 (g:=s.v) (x:=(avg f).val) (y:=a.val) ?_ ?_
 ·exact bound31 (h i) (by rw [Scale.R.val_sub]; exact sub_le_sub_right (Scale.R.val_le.mpr x) _)
 ·exact bound31 (h j).neg (by
   rw [Scale.R.val_sub,neg_sub]
   exact sub_le_sub_left (Scale.R.val_le.mpr y) _)
end
end OAI.NumberTheory.RankCircuits.SQ
end
namespace OAI.NumberTheory.RankCircuits.SQ
open NSA HX HX.Obj
variable {G:Scale} {κH:HX.Sig G} {H:HX G κH} {I:NSA.Obj.{0}} {V:H.Obj}
private theorem lt33 {A:I → V.Sub} (ha:Legal A) (c:G.R) (M:V.Sub) :
  Legal (fun i=>toll c (A i) M) :=
 legal_fun fun _ _ h=>((((legal_toll (H:=H)).app (legal_all V)).app
  (legal_all c)).map (ha.map h)).app (legal_all M).plot
end OAI.NumberTheory.RankCircuits.SQ
namespace OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.Growth
section
variable {F:Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
variable {g x y z a b c d m n w v:F}
private theorem mass32 {l:F} (a:Grow l x 1) (b:Grow g x 1)
  (e:AlmostEq l x y):Grow g y 1:=by
 have r:Much l (x-y) 1:=e
 have s:=r.abs_lt.le
 have j:=Grow.of_abs_le (g:=g) s
 have n:Grow g (-(x-y)) 1:=Grow.trans (Grow.of_abs_le (abs_neg _).le) j
 simpa only [← sub_eq_add_neg,sub_sub_cancel] using b.add n
end
end OAI.NumberTheory.RankCircuits.NSA
namespace OAI.NumberTheory.RankCircuits.SQ
open NSA Growth HX HX.Obj
open scoped Classical
private theorem tinySum33 {G s:Scale} {I:NSA.Obj.{0}} [G.Small I] [s.Small I] [Nonempty I]
  {f:I → G.R} (hf:Legal f) (nn: ∀ i,0≤f i) (b: ∀ i,s.Tiny (f i)) :
  s.Tiny (Scale.sum f):=by
 letI:=G.small_hFinite I
 letI:Testable I:=Scale.Small.testable G I
 obtain ⟨i,p⟩:= hf.exists_max
 have v:=Scale.sum_mono hf (show Legal (fun _:I=>f i) from
  legal_fun fun _ _ _=>(legal_all _).plot) p
 rw [Scale.sum_const,mul_comm] at v
 have m:s.Mod (G.res (hcard I)).val:=mass32 (G.small_mod I) (s.small_mod I)
  (Scale.res_approx (G.small_mod I))
 refine Grow.trans_much (Grow.of_abs_le ?_) ((b i).mul_mod m)
 rw [abs_of_nonneg (Scale.R.val_le.mpr (Scale.sum_nonneg hf nn))]
 exact (Scale.R.val_le.mpr v).trans (le_abs_self _)
end OAI.NumberTheory.RankCircuits.SQ
noncomputable section
namespace OAI.NumberTheory.RankCircuits
-- Unit OAI.NumberTheory.RankCircuits.SQ.Correction.Wheel
section
namespace SQ.Correction
open Growth NSA Tally HX
open scoped Classical
open Square Square.Curve
open HX.Obj
open scoped HX.Sizes
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {κH:HX.Sig G} {H:HX G κH} {t:Roof G} {W:Curve C H t} {q:Correction t}
variable {X Y Z:C.Obj} {X' Y' Z':HPrime->H.Obj}
variable {P:q.Port H}
set_option synthInstance.maxSize 2048 in
def Shiftable {I:NSA.Obj.{0}} {V:H.Obj}
  (turn:I->V.Aut) (i:I):Prop:=
 ∃ (f:I->I) (v:I->G.R),
  Legal f∧Function.Bijective f∧Legal v ∧
  ∀ j,(turn (f j)=turn i*turn j∧v (f j)≤v j+1) ∨
   v (f j)+(G.res G.v)^2≤v j+1
set_option synthInstance.maxSize 2048 in
structure Wheel (P:q.Port H) where
 turn:q.samples->P.total.Aut
 legal₀:Legal turn
 transmits (M:P.total.Sub) :
  (∀ i,Shiftable turn i->t.h.Tiny (((turn i).hom.image M).leak M)) →
  ∀ i,t.h.Tiny (((turn i).hom.image M).leak M)
namespace Wheel
set_option synthInstance.maxSize 2048 in
instance:Law (Wheel P) ((spaceOf q.samples).hom H.zoneSpace):=Law.pull turn
set_option synthInstance.maxSize 2048 in
instance:AllLegal (Wheel P):=⟨fun w=>w.legal₀⟩
set_option synthInstance.maxSize 2048 in
theorem legal_turn:Legal (@turn G _ H t q):=
 legal_fun fun _ _ hA =>
 plot_fun fun _ r1 _ hw =>
  hw
set_option synthInstance.maxSize 2048 in
theorem legal_mk:Legal (@mk G _ H t q):=
 legal_fun fun _ _ hA =>
 plot_fun fun _ r1 _ hw =>
 plot_fun fun _ r2 _ hl =>
 plot_fun fun _ r3 _ he =>
  ((hw.reindex r2).reindex r3)
variable (w:Wheel P)
set_option synthInstance.maxSize 2048 in
def orbit (A:P.total.Sub) (i:q.samples):P.total.Sub:=(w.turn i).hom.image A
set_option synthInstance.maxSize 2048 in
def price (A:P.total.Sub):=penalty q.c (w.orbit A)
set_option synthInstance.maxSize 2048 in
def cost (A M:P.total.Sub):=expected q.c (w.orbit A) M
set_option synthInstance.maxSize 2048 in
theorem legal_orbit:Legal (@orbit G _ H t q):=by
 refine legal_fun fun _ R hR=>plot_fun fun _ a v hv =>
  plot_fun fun _ b _ hA=>plot_fun fun J c _ hi => ?_
 have hR':=((hR.reindex a).reindex b).reindex c
 have hV:=((legal_turn (H:=H) (q:=q)).map hR').app ((hv.reindex b).reindex c)
 have hT:=(((HX.Obj.legal_pi (C:=H)).app (legal_all q.Idx)).app
  (legal_all (inferInstance:G.Small q.Idx))).map
  ((Port.legal_atPrime (q:=q) (H:=H)).map hR')
 have hF:=(((HX.Obj.Iso.legal_hom (C:=H)).map hT).app hT).app (hV.app hi)
 exact ((((HX.Hom.legal_image (C:=H)).map hT).app hT).app hF).app (hA.reindex c)
private theorem orbitLegal (A:P.total.Sub):Legal (w.orbit A):=
 ((((legal_orbit (q:=q) (H:=H)).app (legal_all P)).app (legal_all w)).app (legal_all A))
private theorem tinyBound {s:Scale} {x y:G.R} (hy:s.Tiny y.val)
  (h: |x| ≤ y):s.Tiny x.val:=by
 intro e
 apply hy
 apply OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.trans e
 apply OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.of_abs_le
 exact (Scale.R.val_le.mpr h).trans (le_abs_self _)
private theorem gapBound {s:Scale} {x y z:G.R} (he:s.Tiny z.val) (h:x≤y+z) :
  pLe33 s.v x y:=by
 refine tinyBound (x:=max (x-y) 0) (y:=|z|) (s:=s) (Scale.Tiny.abs he) ?_
 rw [abs_of_nonneg (le_max_right ..)]
 exact max_le ((sub_le_iff_le_add'.mpr h).trans (le_abs_self _)) (abs_nonneg _)
private theorem selfResiduePos (G:Scale):0 < G.res G.v:=by
 have v:G.Mod G.v:=Scale.le_def.mp le_rfl
 refine zero_lt_one.trans_le ?_
 rw [← Scale.res_one (G:=G)]
 apply (Scale.res_le_iff G.mod_one v).mpr
 change G.Tiny (max (1-G.v) 0)
 rw [max_eq_right (sub_nonpos.mpr (one_le_two.trans G.two_le))]
 exact G.tiny_zero
private lemma posR (G:Scale):0<(G.res G.v).val:=selfResiduePos G
private lemma nnR {x:G.R}(p:0≤x):0≤x.val:=p
private lemma loR {x:G.R}(p:x≤1):x.val≤1:=p
private lemma addR {x y z:G.R}(p:x≤y+z):x.val≤y.val+z.val:=p
private theorem port33:Legal (@Port.total G t q _ H):=
 comp31 (u:=@Port.atPrime G t q _ H) (((HX.Obj.legal_pi (C:=H)).app (legal_all q.Idx)).app
  (legal_all (inferInstance:G.Small q.Idx))) (Port.legal_atPrime (q:=q) (H:=H))
set_option synthInstance.maxSize 2048 in
theorem legal_price:Legal (@price G _ H t q):=by
 refine legal_fun fun _ _ hp=>plot_fun fun _ a _ hw=>plot_fun fun _ b _ hx => ?_
 have h:=(hp.reindex a).reindex b
 have f:=(((legal_orbit (q:=q) (H:=H)).map h).app (hw.reindex b)).app hx
 exact ((((((legal_penalty (H:=H) (I:=q.samples)).map (port33.map h)).app (legal_all (inferInstance:HFinite q.samples)).plot).app (legal_all (inferInstance:Nonempty q.samples)).plot).app (legal_all (inferInstance:Testable (HP.Hist G q.samples))).plot).app (legal_all q.c).plot).app f
set_option synthInstance.maxSize 2048 in
theorem legal_cost:Legal (@cost G _ H t q):=by
 refine legal_fun fun _ _ hp=>plot_fun fun _ a _ hw=>plot_fun fun _ b _ hx => ?_
 have h:=(hp.reindex a).reindex b
 have f:=(((legal_orbit (q:=q) (H:=H)).map h).app (hw.reindex b)).app hx
 exact (((((legal_expected (H:=H) (I:=q.samples)).map (port33.map h)).app (legal_all (inferInstance:HFinite q.samples)).plot).app (legal_all (inferInstance:Nonempty q.samples)).plot).app (legal_all q.c).plot).app f
variable (A B M N:P.total.Sub)
set_option synthInstance.maxSize 2048 in
@[simp] theorem dim_orbit (i:q.samples):(w.orbit M i).dim=M.dim:=
 (w.turn i).dim_image M
set_option synthInstance.maxSize 2048 in
@[simp] theorem leak_orbit (i:q.samples) :
  (w.orbit M i).leak (w.orbit N i)=M.leak N:=
 (w.turn i).leak_image M N
set_option synthInstance.maxSize 2048 in
theorem turn_leak_symm (i:q.samples):M.leak (w.orbit M i)=(w.orbit M i).leak M:=by
 rw [Sub.leak_eq,Sub.leak_eq,sup_comm,dim_orbit]
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 700000 in
theorem cost_orbit (i:q.samples) (hi:Shiftable w.turn i) :
  pLe33 (t.h.v) (G.res G.v*w.cost A (w.orbit M i)) (G.res G.v*w.cost A M):=by
 obtain ⟨f,v,lf,hf,lv,e⟩:= hi
 have gap :
   (G.res G.v)^2*(w.cost A (w.orbit M i) - w.cost A M) ≤
    P.total.dim*(avg v+1 - avg (fun j=>v (f j))):=by
  unfold cost expected
  have x:=lt33 (w.orbitLegal A) q.c (w.orbit M i)
  have y:=lt33 (w.orbitLegal A) q.c M
  rw [← avg_bij (fun j=>toll q.c (w.orbit A j) (w.orbit M i)) f hf x lf]
  have a:=comp31 (u:=f) x lf
  have c:=comp31 (u:=f) lv lf
  refine gap33 a y lv c ((G.res G.v)^2) P.total.dim ?_
  intro j
  have eq:toll q.c (w.orbit (w.orbit A j) i) (w.orbit M i) =
    toll q.c (w.orbit A j) M:=by simp [toll]
  rw [← eq]
  rcases e j with ⟨k,b⟩ | b
  ·rw [show w.orbit A (f j)=w.orbit (w.orbit A j) i by simp [orbit,k]]
   rw [sub_self,mul_zero]
   exact mul_nonneg P.total.dim_nonneg (sub_nonneg.mpr b)
  ·let U:=w.orbit A (f j)
   let V:=w.orbit (w.orbit A j) i
   have l:U.leak V≤P.total.dim:=by exact (sub_le_self _ (U⊓V).dim_nonneg).trans U.dim_le
   have r:=(sub_le_iff_le_add.mpr (toll_leak q.c U V (w.orbit M i))).trans l
   refine (mul_le_mul_of_nonneg_left r (sq_nonneg (G.res G.v))).trans ?_
   rw [mul_comm]
   exact mul_le_mul_of_nonneg_left (le_sub_iff_add_le'.mpr b) P.total.dim_nonneg
 rw [avg_bij v f hf lv lf,add_sub_cancel_left,mul_one] at gap
 have key :
   G.res G.v*(G.res G.v*w.cost A (w.orbit M i) - G.res G.v*w.cost A M) ≤
   P.total.dim:=by
    rw [← mul_sub,← mul_assoc,← pow_two]
    exact gap
 have m:G.Mod G.v:=Scale.le_def.mp le_rfl
 have p:=big32 (Scale.lt_def.mp t.gaps.2.2) (Scale.res_approx m)
 exact ratio32 p (P.mod_total.mono t.gaps.2.1.le) (posR G)
  (by simpa only [Scale.R.val_mul,Scale.R.val_sub] using Scale.R.val_le.mpr key)
set_option synthInstance.maxSize 2048 in
theorem price_floor:q.c*A.dim≤w.price A:=by
 refine le_trans ?_ (penalty_floor q.nn q.le_one (w.orbit A) (w.orbitLegal A))
 simp only [dim_orbit,ac32,le_refl]
set_option synthInstance.maxSize 2048 in
theorem price_le_cost:pLe33 (t.h.v) (w.price A) (w.cost A M):=by
 unfold price cost
 exact gapBound (s:=t.h) (x:=penalty q.c (w.orbit A)) (y:=expected q.c (w.orbit A) M)
  (z:=HP.error P.total.dim) P.tiny_error (penalty_le q.c (w.orbit A) (w.orbitLegal A) M)
set_option synthInstance.maxSize 2048 in
def Still (s:Scale) (M:P.total.Sub):Prop:=
 ∀ i,s.Tiny ((w.orbit M i).leak M)
set_option synthInstance.maxSize 2048 in
theorem still_bot (s:Scale):w.Still s ⊥:= by
 intro i
 simp [orbit]
 exact s.tiny_zero
set_option synthInstance.maxSize 2048 in
theorem still_top (s:Scale):w.Still s ⊤:= by
 intro i
 rw [Sub.leak_top]
 exact s.tiny_zero
namespace Still
variable {w M N} {s:Scale}
set_option synthInstance.maxSize 2048 in
theorem mono {s':Scale} (hm:w.Still s M) (h:s'≤s):w.Still s' M:=by
 intro i
 exact (hm i).mono h
set_option synthInstance.maxSize 2048 in
theorem inf (hm:w.Still s M) (hn:w.Still s N):w.Still s (M⊓N):=by
 intro i
 rw [orbit,Iso.image_inf]
 change s.Tiny ((w.orbit M i⊓w.orbit N i).leak (M⊓N))
 apply tinyBound (s:=s) (y:=(w.orbit M i).leak M+(w.orbit N i).leak N)
  ((hm i).add (hn i))
 rw [abs_of_nonneg (Sub.leak_nonneg ..)]
 exact Sub.leak_inf_le _ _ _ _
set_option synthInstance.maxSize 2048 in
theorem sup (hm:w.Still s M) (hn:w.Still s N):w.Still s (M⊔N):=by
 intro i
 rw [orbit,Hom.image_sup]
 change s.Tiny ((w.orbit M i⊔w.orbit N i).leak (M⊔N))
 apply tinyBound (s:=s) (y:=(w.orbit M i).leak M+(w.orbit N i).leak N)
  ((hm i).add (hn i))
 rw [abs_of_nonneg (Sub.leak_nonneg ..)]
 exact Sub.leak_sup_le _ _ _ _
set_option synthInstance.maxSize 2048 in
theorem congr (hm:w.Still s M) (h:s.Tiny (M.delta N)):w.Still s N:=by
 intro i
 unfold Sub.delta at h
 apply tinyBound (s:=s) (y:=(w.orbit M i).leak M+(M.leak N+N.leak M))
  ((hm i).add h)
 rw [abs_of_nonneg (Sub.leak_nonneg ..)]
 linarith only [(w.orbit N i).leak_triangle (w.orbit M i) N,
  w.leak_orbit N M i,(w.orbit M i).leak_triangle M N]
set_option synthInstance.maxSize 2048 in
theorem orbit_leak (hm:w.Still s M) (i:q.samples) :
  pEq33 (s.v) ((w.orbit A i).leak M) (A.leak M):=by
 refine tinyBound (s:=s) (x:=(w.orbit A i).leak M - A.leak M)
  (y:=(w.orbit M i).leak M) (hm i) (abs_le.mpr ?_)
 constructor <;> linarith only [w.leak_orbit A M i,w.turn_leak_symm M i,
  (w.orbit A i).leak_triangle M (w.orbit M i),
  (w.orbit A i).leak_triangle (w.orbit M i) M]
set_option synthInstance.maxSize 2048 in
theorem cost_eq (hm:w.Still s M):pEq33 (s.v) (w.cost A M) (toll q.c A M):=by
 refine same33 (s:=s) (lt33 (w.orbitLegal A) q.c M) (toll q.c A M) ?_
 intro i
 unfold toll
 change s.Tiny (((w.orbit A i).leak M+q.c*M.dim).val - (A.leak M+q.c*M.dim).val)
 rw [Scale.R.val_add,Scale.R.val_add,add_sub_add_right_eq_sub]
 exact hm.orbit_leak A i
set_option synthInstance.maxSize 2048 in
theorem price_le (hm:w.Still s M) (hs:s≤t.h) :
  pLe33 (s.v) (w.price A) (toll q.c A M):=by
 have u:t.h.Tiny (max (w.price A - w.cost A M) 0).val:=w.price_le_cost A M
 have e:s.Tiny (w.cost A M - toll q.c A M).val:=hm.cost_eq A
 refine gapBound (s:=s) (x:=w.price A) (y:=toll q.c A M)
  (z:=max (w.price A - w.cost A M) 0+(w.cost A M - toll q.c A M)) ((u.mono hs).add e) ?_
 linarith only [le_max_left (w.price A - w.cost A M) 0]
set_option synthInstance.maxSize 2048 in
theorem price_eq (hm:w.Still s M) (hs:s≤t.h) :
  pEq33 (s.v) (w.price M) (q.c*M.dim):=by
 have upper:=hm.price_le M hs
 rw [toll,Sub.leak_self,zero_add] at upper
 change s.Tiny (max ((w.price M).val - (q.c*M.dim).val) 0) at upper
 rw [max_eq_left (sub_nonneg.mpr (Scale.R.val_le.mpr (w.price_floor M)))] at upper
 exact upper
end Still
set_option synthInstance.maxSize 2048 in
structure Best (A M:P.total.Sub):Prop where
 still:w.Still t.h M
 price_eq:pEq33 (t.h.v) (w.price A) (toll q.c A M)
variable {w A M N}
set_option synthInstance.maxSize 2048 in
theorem Still.best (ha:w.Still t.h A):w.Best A A:=by
 refine ⟨ha, ?_⟩
 rw [toll,Sub.leak_self,zero_add]
 exact ha.price_eq le_rfl
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 700000 in
theorem Best.congr (hm:w.Best A M) (h:t.h.Tiny (M.delta N)):w.Best A N:=by
 refine ⟨hm.still.congr h, ?_⟩
 have p:=hm.price_eq
 unfold toll at p ⊢
 unfold Sub.delta at h
 simp only [Scale.R.val_add,Scale.R.val_mul] at p h ⊢
 exact toll33 (x:=(A.leak M).val) (y:=(A.leak N).val) (m:=M.dim.val) (n:=N.dim.val)
  (v:=(M.leak N).val) (w:=(N.leak M).val) (c:=q.c.val) p h
  (nnR q.nn) (loR q.le_one)
  (addR (A.leak_triangle N M)) (addR (A.leak_triangle M N))
  (addR (M.dim_le_add_leak N)) (addR (N.dim_le_add_leak M))
  (nnR (M.leak_nonneg N)) (nnR (N.leak_nonneg M))
end Wheel
end SQ.Correction
end
-- Unit OAI.NumberTheory.RankCircuits.SQ.Correction.Pin
section
namespace SQ.Correction
open Growth NSA Tally HX
open scoped Classical
open Square Square.Curve
open HX.Obj
open scoped HX.Sizes
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {κH:HX.Sig G} {H:HX G κH} {t:Roof G} {W:Curve C H t} {q:Correction t}
variable {X Y Z:C.Obj} {X' Y' Z':HPrime->H.Obj}
namespace Wheel
variable {P:q.Port H}
variable (w:Wheel P)
variable (d e:G.R) (A B M N:P.total.Sub)
set_option synthInstance.maxSize 2048 in
def obj (d:G.R) (A M:P.total.Sub):=
 G.res G.v*w.cost A M - (d*M.dim+M.dim^2)
set_option synthInstance.maxSize 2048 in
theorem legal_obj:Legal (@obj G _ H t q):=by
 refine legal_fun fun _ _ hp=>plot_fun fun _ a _ hw=>plot_fun fun _ b _ hd =>
  plot_fun fun _ c _ hx=>plot_fun fun _ e _ hm => ?_
 have h:=(((hp.reindex a).reindex b).reindex c).reindex e
 have l:=((Sub.legal_dim (C:=H)).map (port33.map h)).app hm
 have v:=((((legal_cost (q:=q) (H:=H)).map h).app
  (((hw.reindex b).reindex c).reindex e)).app (hx.reindex e)).app hm
 have u:=((Scale.legal_mul (G:=G)).map (legal_all (G.res G.v)).plot).app v
 have z:=((Scale.legal_mul (G:=G)).map ((hd.reindex c).reindex e)).app l
 exact ((Scale.legal_sub (G:=G)).map u).app
  (((Scale.legal_add (G:=G)).map z).app ((Scale.legal_pow 2).map l))
private theorem lm33:Legal (fun (A:P.total.Sub) b=>HP.mask (w.orbit A) b):=
 comp31 (((HP.legal_mask (C:=H)).app (legal_all q.samples)).app (legal_all P.total))
  (((legal_orbit (q:=q) (H:=H)).app (legal_all P)).app (legal_all w))
private theorem li33:Legal w.obj:=
 ((legal_obj (H:=H) (q:=q)).app (legal_all P)).app (legal_all w)
private theorem lb33:Legal (fun b=>w.obj d A (HP.mask (w.orbit A) b)):=
 comp31 (((li33 w).app (legal_all d)).app (legal_all A)) ((lm33 w).app (legal_all A))
private theorem lx33 (c:G.R):Legal (fun b=>expected c (w.orbit A) (HP.mask (w.orbit A) b)):=
 comp31 ((((((legal_expected (H:=H) (I:=q.samples)).app (legal_all P.total)).app
  (legal_all (inferInstance:HFinite q.samples))).app (legal_all (inferInstance:Nonempty q.samples))).app
   (legal_all c)).app (w.orbitLegal A)) ((lm33 w).app (legal_all A))
set_option synthInstance.maxSize 2048 in
def Pinned (d:G.R) (A M:P.total.Sub):Prop:=
 ∀ N,pLe33 (t.h.v) (w.obj d A M) (w.obj d A N)
set_option synthInstance.maxSize 2048 in
theorem cost_submod (h:A≤B) :
  w.cost A (M⊓N)+w.cost B (M⊔N)≤w.cost A M+w.cost B N:=by
 unfold cost expected
 have x:=lt33 (w.orbitLegal A) q.c
 have y:=lt33 (w.orbitLegal B) q.c
 rw [aa32 (x (M⊓N)) (y (M⊔N)),aa32 (x M) (y N)]
 refine am32 (pl32 (x _) (y _)) (pl32 (x _) (y _)) ?_
 intro i
 have h':w.orbit A i≤w.orbit B i:=(w.turn i).hom.image_mono h
 simpa only [Hom.id_stop,Hom.id_pass,inf_eq_left.mpr h',sup_eq_right.mpr h']
  using toll_grade q.c (Hom.id _) (w.orbit A i) (w.orbit B i) M N
set_option synthInstance.maxSize 2048 in
theorem obj_submod (h:A≤B) :
  w.obj d A (M⊓N)+w.obj e B (M⊔N) +
   M.leak N*(e-d+2*N.leak M)≤w.obj d A M+w.obj e B N:=by
 have g:0≤G.res G.v:=(selfResiduePos G).le
 unfold obj Sub.leak
 rw [inf_comm N]
 have u:=mul_le_mul_of_nonneg_left (w.cost_submod A B M N h) g
 have v:=M.dim_inf_add_sup N
 rw [show (M⊔N).dim=M.dim+N.dim - (M⊓N).dim by linarith only [v]]
 linarith only [u]
namespace Pinned
variable {w d e A B M N}
set_option synthInstance.maxSize 2048 in
theorem ordered (hm:w.Pinned d A M) (hn:w.Pinned e B N)
  (h:A≤B) (hd:d+1≤e):t.h.Tiny (M.leak N):=by
 let x:=w.obj d A M - w.obj d A (M⊓N)
 let y:=w.obj e B N - w.obj e B (M⊔N)
 have r:t.h.Tiny (max x 0).val:=hm (M⊓N)
 have s:t.h.Tiny (max y 0).val:=hn (M⊔N)
 refine tinyBound (s:=t.h) (x:=M.leak N) (y:=max x 0+max y 0) (r.add s) ?_
 rw [abs_of_nonneg (M.leak_nonneg N)]
 have o:1≤e-d+2*N.leak M:=by linarith only [hd,N.leak_nonneg M]
 apply le_trans (le_mul_of_one_le_right (M.leak_nonneg N) o)
 apply le_trans _ (add_le_add (le_max_left x 0) (le_max_left y 0))
 unfold x y
 linarith only [w.obj_submod d e A B M N h]
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 700000 in
theorem still (hm:w.Pinned d A M):w.Still t.h M:=by
 refine w.transmits M ?_
 intro i hi
 change t.h.Tiny ((w.orbit M i).leak M)
 have e:pLe33 (t.h.v) (w.obj d A (w.orbit M i)) (w.obj d A M):=by
  simp only [obj,dim_orbit]
  exact move31 (w.cost_orbit A M i hi) (by simp only [Scale.R.val_sub,Scale.R.val_mul,sub_sub_sub_cancel_right,le_refl])
 have k:=w.obj_submod d d A A (w.orbit M i) M le_rfl
 rw [sub_self,zero_add,w.turn_leak_symm M i] at k
 have u:=Scale.R.val_le.mpr k
 simp only [Scale.R.val_add,Scale.R.val_mul,Scale.R.val_ofNat] at u
 exact still33 (x:=((w.orbit M i).leak M).val) e (hm (w.orbit M i⊓M))
  (hm (w.orbit M i⊔M)) u
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 700000 in
theorem best (hm:w.Pinned d A M) (hd:t.h.Mod d):w.Best A M:=by
 refine ⟨hm.still, ?_⟩
 obtain ⟨N,e⟩:= exists_penalty q.c (w.orbit A) (w.orbitLegal A)
 change w.price A=w.cost A N at e
 have p:=hm N
 unfold obj at p
 simp only [Scale.R.val_sub,Scale.R.val_add,Scale.R.val_pow,Scale.R.val_mul] at p
 have m:G.Mod G.v:=Scale.le_def.mp le_rfl
 have u:=big32 (Scale.lt_def.mp t.gaps.2.2) (Scale.res_approx m)
 have dm (V:P.total.Sub):t.h.Mod V.dim:=
  mod31 (P.mod_total.mono t.gaps.2.1.le) (nnR V.dim_nonneg)
   (Scale.R.val_le.mpr V.dim_le)
 have l:=w.price_le_cost A M
 rw [e] at l ⊢
 exact chain31 (best33 (m:=M.dim.val) (n:=N.dim.val) u (posR G) p l hd (dm M) (dm N))
  (hm.still.cost_eq A)
end Pinned
set_option synthInstance.maxSize 2048 in
private theorem tangent (c:G.R) (hc:G.res G.v*(q.c-c)=d+2*N.dim) :
  w.obj d A M+(M.dim-N.dim)^2 =
   G.res G.v*expected c (w.orbit A) M+N.dim^2:=by
 unfold obj cost expected
 have e:=shift33 (lt33 (w.orbitLegal A) q.c M) (lt33 (w.orbitLegal A) c M)
  ((q.c-c)*M.dim) (by intro i; unfold toll; ring)
 rw [e]
 linarith only [congrArg (·*M.dim) hc]
set_option synthInstance.maxSize 2048 in
theorem pinned_of_mask (h: ∀ b,w.obj d A M≤w.obj d A (HP.mask (w.orbit A) b)) :
  w.Pinned d A M:=by
 intro N
 have g:0 < G.res G.v:=selfResiduePos G
 let c:=q.c - (d+2*N.dim) / G.res G.v
 have hc:G.res G.v*(q.c-c)=d+2*N.dim:=by
  unfold c
  rw [sub_sub_cancel,mul_div_cancel₀ _ g.ne']
 obtain ⟨b,e⟩:= (low_spec (f:=fun b=>expected c (w.orbit A)
  (HP.mask (w.orbit A) b)) (w.lx33 A c)).1
 let K:=HP.mask (w.orbit A) b
 have ek:expected c (w.orbit A) K=penalty c (w.orbit A):=e
 have k:w.obj d A K≤w.obj d A N+G.res G.v*HP.error P.total.dim:=by
  have hK:=w.tangent d A K N c hc
  have hN:=w.tangent d A N N c hc
  rw [ek] at hK
  rw [sub_self,zero_pow (by decide:2 ≠ 0),add_zero] at hN
  have hb:=penalty_le c (w.orbit A) (w.orbitLegal A) N
  linarith only [hK,hN,sq_nonneg (K.dim - N.dim),
   mul_le_mul_of_nonneg_left hb g.le]
 have j:w.obj d A M≤w.obj d A K:=h b
 refine gapBound (s:=t.h) (z:=G.res G.v*HP.error P.total.dim) ?_ (j.trans k)
 have m:G.Mod G.v:=Scale.le_def.mp le_rfl
 have p:=big32 (Scale.lt_def.mp t.gaps.2.2) (Scale.res_approx m)
 unfold HP.error HP.size
 rw [pow_two,Scale.res_mul m m]
 exact (error32 p (P.mod_total.mono t.gaps.2.1.le)).1
set_option synthInstance.maxSize 2048 in
theorem exists_pinned: ∃ M,w.Pinned d A M:=by
 have lf:=w.lb33 d A
 obtain ⟨b,h⟩:= lf.exists_min
 exact ⟨_,w.pinned_of_mask d A _ h⟩
set_option synthInstance.maxSize 2048 in
theorem exists_best: ∃ M,w.Best A M:=by
 obtain ⟨M,h⟩:= w.exists_pinned 0 A
 exact ⟨M,h.best t.h.mod_zero⟩
variable {I:NSA.Obj.{0}}
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 700000 in
theorem choose_pinned [Testable I] (d:I->G.R) (A:I->P.total.Sub)
  (ld:Legal d) (la:Legal A) :
  ∃ M:I->P.total.Sub,Legal M∧∀ i,w.Pinned (d i) (A i) (M i):=by
 have lm:=comp31 (lm33 w) la
 have lv:=app31 (u:=A) (comp31 (u:=d) (li33 w) ld) la
 have lf:Legal (fun i b=>w.obj (d i) (A i) (HP.mask (w.orbit (A i)) b)):=
  legal_fun fun _ _ g=>plot_fun fun _ r _ v =>
   (lv.map (g.reindex r)).app ((lm.map (g.reindex r)).app v)
 obtain ⟨b,lb,h⟩:= lf.choose_min
  (show Legal (fun _:I=>HP.Token G q.samples) from cp33 (legal_all _))
 exact ⟨fun i=>HP.mask (w.orbit (A i)) (b i),
  app31 lm lb,fun i=>w.pinned_of_mask _ _ _ (h i)⟩
end Wheel
set_option synthInstance.maxSize 2048 in
theorem close_tail {V:H.Obj} {s:Scale} {I:NSA.Obj.{0}}
  [G.Small I] [s.Small I] [Preorder I]
  (lo:Legal (fun i j:I=>i≤j))
  (A:I->V.Sub) (la:Legal A)
  (h: ∀ i j,i≤j->s.Tiny ((A j).leak (A i))) :
  ∃ B:I->V.Sub,Legal B∧Antitone B∧∀ i,s.Tiny ((A i).delta (B i)):=by
 let K i j:=if i≤j then A j else ⊥
 have lk:Legal K:=legal_fun fun _ _ hx=>plot_fun fun _ r _ hy =>
  plot_ite ((lo.map (hx.reindex r)).app hy) (la.map hy) (legal_all (⊥: V.Sub)).plot
 have lj:=(((Sub.legal_join (C:=H)).app (legal_all I)).app (legal_all
  (inferInstance:G.Small I))).app (legal_all V)
 refine ⟨fun i=>Sub.join (K i),comp31 lj lk,?_,fun i => ?_⟩
 ·intro i j hij
  refine Sub.join_mono (U:=K j) (V:=K i) (fun k=>?_) (lk.app (legal_all j))
  unfold K
  by_cases hj:j≤k
  ·simp [hj,hij.trans hj]
  ·simp [hj]
 ·have h₀:(A i).leak (Sub.join (K i))=0:=by
   apply Sub.leak_eq_zero.mpr
   exact le_trans (by simp [K]) (Sub.le_join (K i) i)
  have h₁:s.Tiny (Scale.sum (fun j=>(K i j).leak (A i))):=by
   letI:Nonempty I:=⟨i⟩
   have ll:=((Sub.legal_leak (C:=H)).app (legal_all V))
   have lc:Legal (fun j=>(K i j).leak (A i)):=
    legal_fun fun _ _ u=>(ll.map ((lk.app (legal_all i)).map u)).app (la.app (legal_all i)).plot
   refine tinySum33 lc (fun _=>Sub.leak_nonneg ..) ?_
   intro j
   unfold K
   split
   ·exact h _ _ ‹_›
   ·rw [Sub.bot_leak]; exact s.tiny_zero
  unfold Sub.delta
  rw [h₀,zero_add]
  apply Wheel.tinyBound (s:=s) (y:=Scale.sum (fun j=>(K i j).leak (A i))) h₁
  rw [abs_of_nonneg (Sub.leak_nonneg ..)]
  exact Sub.join_leak (K i) (A i) (lk.app (legal_all i))
set_option synthInstance.maxSize 2048 in
theorem Wheel.schedule {P:q.Port H} (w:Wheel P)
  {I:NSA.Obj.{0}} [PartialOrder I] [G.Small I] [t.h.Small I]
  (lo:Legal (fun i j:I=>i≤j))
  (d:I->G.R) (ld:Legal d)
  (md: ∀ i,t.h.Mod (d i)) (hd: ∀ i j,i < j->d j+1≤d i)
  (A:I->P.total.Sub) (la:Legal A) (ha:Antitone A) :
  ∃ M:I->P.total.Sub,Legal M∧Antitone M∧∀ i,w.Best (A i) (M i):=by
 letI:Testable I:=Scale.Small.testable G I
 obtain ⟨N,ln,hn⟩:= w.choose_pinned d A ld la
 have h: ∀ i j,i≤j->t.h.Tiny ((N j).leak (N i)):=by
  intro i j hij
  rcases hij.eq_or_lt with rfl | lt
  ·rw [Sub.leak_self]; exact t.h.tiny_zero
  ·exact (hn j).ordered (hn i) (ha hij) (hd i j lt)
 obtain ⟨M,lm,hm,e⟩:= close_tail lo N ln h
 exact ⟨M,lm,hm,fun i=>((hn i).best (md i)).congr (e i)⟩
end SQ.Correction
end
-- Unit OAI.NumberTheory.RankCircuits.SQ.Correction
-- Unit OAI.NumberTheory.RankCircuits.SQ.Sampling.Bits
section
namespace SQ.Sampling
variable {A B:Type*} [CommRing A] [CommRing B]
set_option synthInstance.maxSize 2048 in
def bits (n:ℕ):List A → Set A
 | []=>{x | ∃ j:ℕ,j≤n∧(j:A)=x}
 | a :: l=>{x | ∃ y∈bits n l, ∃ z∈bits n l,y + a*z=x}
set_option synthInstance.maxSize 2048 in
theorem bits_zero (n:ℕ) (l:List A):0∈bits n l:=by
 induction l with
 | nil=>rw [bits]; exact ⟨0,Nat.zero_le _,by simp⟩
 | cons _ _ ih=>rw [bits]; exact ⟨0,ih,0,ih,by simp⟩
set_option synthInstance.maxSize 2048 in
theorem bits_map_lift (f:A →+* B) (n:ℕ) (l:List A) {x}
  (h:x∈bits n (l.map f)): ∃ y∈bits n l,f y=x:=by
 induction l generalizing x with
 | nil =>
  rw [List.map_nil,bits] at h
  obtain ⟨m,b,rfl⟩:= h
  rw [bits]
  exact ⟨m,⟨m,b,rfl⟩,map_natCast _ _⟩
 | cons a l ih =>
  rw [List.map_cons,bits] at h
  obtain ⟨_,p,_,q,rfl⟩:= h
  obtain ⟨y,u,rfl⟩:= ih p
  obtain ⟨z,v,rfl⟩:= ih q
  rw [bits]
  exact ⟨_,⟨y,u,z,v,rfl⟩,by simp⟩
set_option synthInstance.maxSize 2048 in
private theorem nat_bits (k:ℕ) :
  ∃ l:List A,l.length=k ∧ ∀ n:ℕ,n < 2 ^ (2 ^ k) → (n:A)∈bits 1 l:=by
 induction k with
 | zero =>
  refine ⟨[],rfl,fun n h => ?_⟩
  simp at h; rw [bits]; exact ⟨n,by omega,rfl⟩
 | succ k ih =>
  obtain ⟨l,e,h⟩:= ih
  let m:ℕ:=2 ^ (2 ^ k)
  refine ⟨m :: l,by simp [e],fun n b => ?_⟩
  have bm:n < m * m:=by simpa [m,pow_succ,pow_mul,pow_two] using b
  have mp:0 < m:=by unfold m; positivity
  rw [bits]
  exact ⟨_,h (n % m) (Nat.mod_lt n mp),_,h (n/m) ((Nat.div_lt_iff_lt_mul mp).mpr bm),
   by rw [← Nat.cast_mul, ← Nat.cast_add,Nat.mod_add_div]⟩
open Finset
set_option synthInstance.maxSize 2048 in
private theorem powers (k:ℕ) (g:A) (d:List A) :
  ∃ l:List A,l.length=d.length + k ∧
   ∀ c:ℕ → A,(∀ i,c i∈bits 1 d) →
    ∑ i∈range (2^k),c i * g^i∈bits 1 l:=by
 induction k with
 | zero=>exact ⟨d,rfl,fun c h=>by simpa using h 0⟩
 | succ k ih =>
  obtain ⟨l,e,h⟩:= ih
  refine ⟨g ^ (2^k) :: l,by simp [e,Nat.add_assoc],fun c f => ?_⟩
  rw [bits,pow_succ,Nat.mul_two,sum_range_add]
  refine ⟨_,h _ f,_,h (fun i=>c (2^k+i)) (fun i=>f _),?_⟩
  rw [mul_sum]
  congr 1; refine sum_congr rfl (fun i _ => ?_)
  rw [pow_add]; ring
set_option synthInstance.maxSize 2048 in
def Full (l:List A):= ∀ x,x∈bits 1 l
set_option synthInstance.maxSize 2048 in
theorem field_full (F:Type*) [Field F] [Finite F] (k:ℕ)
  (bound:Nat.card F≤2 ^ (2 ^ k)) :
  ∃ l:List F,l.length=2*k∧Full l:=by
 let:=Fintype.ofFinite F
 rw [Nat.card_eq_fintype_card] at bound
 let p:=ringChar F
 obtain ⟨_,pp,_⟩:= FiniteField.card F p
 have:Fact p.Prime:=⟨pp⟩
 let:Algebra (ZMod p) F:=(ZMod.castHom dvd_rfl F).toAlgebra
 let b:=Field.powerBasisOfFiniteOfSeparable (ZMod p) F
 have ps:p≤2 ^ (2 ^ k):=by
  refine le_trans ?_ bound
  simpa [ZMod.card] using Fintype.card_le_of_injective _ (algebraMap (ZMod p) F).injective
 have small:b.dim≤2^k:=by
  rw [Module.card_eq_pow_finrank (K:=ZMod p),ZMod.card,b.finrank] at bound
  exact (pow_le_pow_iff_right₀ (by decide:1 < (2:ℕ))).mp
   ((Nat.pow_le_pow_left pp.two_le _).trans bound)
 obtain ⟨d,e,h⟩:= nat_bits (A:=F) k
 obtain ⟨l,len,pow⟩:= powers k b.gen d
 refine ⟨l,by omega,fun x => ?_⟩
 let c (i:ℕ):ZMod p:=if hi:i < b.dim then b.basis.repr x ⟨i,hi⟩ else 0
 have eq: ∑ i∈range (2^k),algebraMap _ F (c i) * b.gen ^ i=x:=by
  rw [← sum_subset (range_mono small), ← Fin.sum_univ_eq_sum_range]
  ·simpa [c,b.basis_eq_pow,Algebra.smul_def] using b.basis.sum_repr x
  ·intro i _ hi
   rw [mem_range] at hi
   simp [c,hi]
 rw [← eq]
 apply pow
 intro i
 rw [← ZMod.natCast_zmod_val (c i),map_natCast]
 exact h _ (lt_of_lt_of_le (c i).val_lt ps)
end SQ.Sampling
end
-- Unit OAI.NumberTheory.RankCircuits.SQ.Sampling.Panel
section
namespace SQ.Sampling
open NSA Growth NSA.Transfer
set_option synthInstance.maxSize 2048 in
private theorem widen {A:Type} [CommRing A] {l:List A} {n t v:ℕ} (h:(1+t)*n≤v)
  {x y} (p:x∈bits n l) (q:y∈bits n l) :
  x + t*y∈bits v l:=by
 induction l generalizing x y with
 | nil =>
  rw [bits] at *
  obtain ⟨i,r,rfl⟩:= p
  obtain ⟨j,s,rfl⟩:= q
  exact ⟨i+t*j,by nlinarith,by push_cast; rfl⟩
 | cons a l ih =>
  rw [bits] at p q ⊢
  obtain ⟨_,b,_,c,rfl⟩:= p
  obtain ⟨_,d,_,e,rfl⟩:= q
  exact ⟨_,ih b d,_,ih c e,by ring⟩
set_option synthInstance.maxSize 2048 in
structure Surface where
 R:Type
 [ring:CommRing R]
 colors:List Rˣ
set_option synthInstance.maxSize 2048 in
instance (s:Surface):CommRing s.R:=s.ring
set_option synthInstance.maxSize 2048 in
abbrev Panel:=Hy Surface
namespace Panel
variable (p:Panel)
set_option synthInstance.maxSize 2048 in
def hue:Obj:=Prog.readType _ (fun s:(Sigma (fun _:Unit=>Surface))=>s.2.R) (pP3 _ (fun _:Unit=>Surface) (fixed (Surface)) eP3 (p))
set_option synthInstance.maxSize 2048 in
instance:Add p.hue:=⟨fun x y=>Prog.read _ (fun s:(Sigma (fun s:(Sigma (fun s:(Sigma (fun _:Unit=>Surface))=>s.2.R))=>s.1.2.R))=>s.1.1.2.R) (fun s:(Sigma (fun s:(Sigma (fun s:(Sigma (fun _:Unit=>Surface))=>s.2.R))=>s.1.2.R))=>s.1.2 + s.2) (pP3 _ (fun s:(Sigma (fun s:(Sigma (fun _:Unit=>Surface))=>s.2.R))=>s.1.2.R) (p.hue) (pP3 _ (fun s:(Sigma (fun _:Unit=>Surface))=>s.2.R) (p.hue) (pP3 _ (fun _:Unit=>Surface) (fixed (Surface)) eP3 (p)) (x)) (y)) (p.hue) (by
   obtain ⟨r0,y0,h0⟩:= (rep_std sG3.first (Surface)).exists_rep (p)
   have u1:=mP3 _ (fun _:Unit=>Surface) (fixed (Surface)) eP3 (p) _ y0 mE3 h0
   obtain ⟨r1,y1,h1⟩:= (rT3 _ (fun s:(Sigma (fun _:Unit=>Surface))=>s.2.R) _ _ u1).exists_rep (x)
   have u2:=mP3 _ (fun s:(Sigma (fun _:Unit=>Surface))=>s.2.R) (p.hue) _ (x) _ y1 (u1.reidx r1) h1
   obtain ⟨r2,y2,h2⟩:= ((rT3 _ (fun s:(Sigma (fun _:Unit=>Surface))=>s.2.R) _ _ u1).reidx r1).exists_rep (y)
   have u3:=mP3 _ (fun s:(Sigma (fun s:(Sigma (fun _:Unit=>Surface))=>s.2.R))=>s.1.2.R) (p.hue) _ (y) _ y2 (u2.reidx r2) h2
   exact Prog.fits _ _ _ _ _ _ u3 (((rT3 _ (fun s:(Sigma (fun _:Unit=>Surface))=>s.2.R) _ _ u1).reidx r1).reidx r2))⟩
set_option synthInstance.maxSize 2048 in
instance:Mul p.hue:=⟨fun x y=>Prog.read _ (fun s:(Sigma (fun s:(Sigma (fun s:(Sigma (fun _:Unit=>Surface))=>s.2.R))=>s.1.2.R))=>s.1.1.2.R) (fun s:(Sigma (fun s:(Sigma (fun s:(Sigma (fun _:Unit=>Surface))=>s.2.R))=>s.1.2.R))=>s.1.2 * s.2) (pP3 _ (fun s:(Sigma (fun s:(Sigma (fun _:Unit=>Surface))=>s.2.R))=>s.1.2.R) (p.hue) (pP3 _ (fun s:(Sigma (fun _:Unit=>Surface))=>s.2.R) (p.hue) (pP3 _ (fun _:Unit=>Surface) (fixed (Surface)) eP3 (p)) (x)) (y)) (p.hue) (by
   obtain ⟨r0,y0,h0⟩:= (rep_std sG3.first (Surface)).exists_rep (p)
   have u1:=mP3 _ (fun _:Unit=>Surface) (fixed (Surface)) eP3 (p) _ y0 mE3 h0
   obtain ⟨r1,y1,h1⟩:= (rT3 _ (fun s:(Sigma (fun _:Unit=>Surface))=>s.2.R) _ _ u1).exists_rep (x)
   have u2:=mP3 _ (fun s:(Sigma (fun _:Unit=>Surface))=>s.2.R) (p.hue) _ (x) _ y1 (u1.reidx r1) h1
   obtain ⟨r2,y2,h2⟩:= ((rT3 _ (fun s:(Sigma (fun _:Unit=>Surface))=>s.2.R) _ _ u1).reidx r1).exists_rep (y)
   have u3:=mP3 _ (fun s:(Sigma (fun s:(Sigma (fun _:Unit=>Surface))=>s.2.R))=>s.1.2.R) (p.hue) _ (y) _ y2 (u2.reidx r2) h2
   exact Prog.fits _ _ _ _ _ _ u3 (((rT3 _ (fun s:(Sigma (fun _:Unit=>Surface))=>s.2.R) _ _ u1).reidx r1).reidx r2))⟩
set_option synthInstance.maxSize 2048 in
instance:Sub p.hue:=⟨fun x y=>Prog.read _ (fun s:(Sigma (fun s:(Sigma (fun s:(Sigma (fun _:Unit=>Surface))=>s.2.R))=>s.1.2.R))=>s.1.1.2.R) (fun s:(Sigma (fun s:(Sigma (fun s:(Sigma (fun _:Unit=>Surface))=>s.2.R))=>s.1.2.R))=>s.1.2 - s.2) (pP3 _ (fun s:(Sigma (fun s:(Sigma (fun _:Unit=>Surface))=>s.2.R))=>s.1.2.R) (p.hue) (pP3 _ (fun s:(Sigma (fun _:Unit=>Surface))=>s.2.R) (p.hue) (pP3 _ (fun _:Unit=>Surface) (fixed (Surface)) eP3 (p)) (x)) (y)) (p.hue) (by
   obtain ⟨r0,y0,h0⟩:= (rep_std sG3.first (Surface)).exists_rep (p)
   have u1:=mP3 _ (fun _:Unit=>Surface) (fixed (Surface)) eP3 (p) _ y0 mE3 h0
   obtain ⟨r1,y1,h1⟩:= (rT3 _ (fun s:(Sigma (fun _:Unit=>Surface))=>s.2.R) _ _ u1).exists_rep (x)
   have u2:=mP3 _ (fun s:(Sigma (fun _:Unit=>Surface))=>s.2.R) (p.hue) _ (x) _ y1 (u1.reidx r1) h1
   obtain ⟨r2,y2,h2⟩:= ((rT3 _ (fun s:(Sigma (fun _:Unit=>Surface))=>s.2.R) _ _ u1).reidx r1).exists_rep (y)
   have u3:=mP3 _ (fun s:(Sigma (fun s:(Sigma (fun _:Unit=>Surface))=>s.2.R))=>s.1.2.R) (p.hue) _ (y) _ y2 (u2.reidx r2) h2
   exact Prog.fits _ _ _ _ _ _ u3 (((rT3 _ (fun s:(Sigma (fun _:Unit=>Surface))=>s.2.R) _ _ u1).reidx r1).reidx r2))⟩
set_option synthInstance.maxSize 2048 in
instance:One p.hue:=⟨Prog.read _ (fun s:(Sigma (fun _:Unit=>Surface))=>s.2.R) (fun _:(Sigma (fun _:Unit=>Surface))=>1) (pP3 _ (fun _:Unit=>Surface) (fixed (Surface)) eP3 (p)) (p.hue) (by
  obtain ⟨r0,y0,h0⟩:= (rep_std sG3.first (Surface)).exists_rep (p)
  have u1:=mP3 _ (fun _:Unit=>Surface) (fixed (Surface)) eP3 (p) _ y0 mE3 h0
  exact Prog.fits _ _ _ _ _ _ u1 (rT3 _ (fun s:(Sigma (fun _:Unit=>Surface))=>s.2.R) _ _ u1))⟩
set_option synthInstance.maxSize 2048 in
instance:Zero p.hue:=⟨Prog.read _ (fun s:(Sigma (fun _:Unit=>Surface))=>s.2.R) (fun _:(Sigma (fun _:Unit=>Surface))=>0) (pP3 _ (fun _:Unit=>Surface) (fixed (Surface)) eP3 (p)) (p.hue) (by
  obtain ⟨r0,y0,h0⟩:= (rep_std sG3.first (Surface)).exists_rep (p)
  have u1:=mP3 _ (fun _:Unit=>Surface) (fixed (Surface)) eP3 (p) _ y0 mE3 h0
  exact Prog.fits _ _ _ _ _ _ u1 (rT3 _ (fun s:(Sigma (fun _:Unit=>Surface))=>s.2.R) _ _ u1))⟩
set_option synthInstance.maxSize 2048 in
def nat (k:(NSA.fixed Nat)):p.hue:=Prog.read _ (fun s:(Sigma (fun _:(Sigma (fun _:Unit=>Surface))=>Nat))=>s.1.2.R) (fun s:(Sigma (fun _:(Sigma (fun _:Unit=>Surface))=>Nat))=>(s.2:s.1.2.R)) (pP3 _ (fun _:(Sigma (fun _:Unit=>Surface))=>Nat) (fixed (Nat)) (pP3 _ (fun _:Unit=>Surface) (fixed (Surface)) eP3 (p)) (k)) (p.hue) (by
  obtain ⟨r0,y0,h0⟩:= (rep_std sG3.first (Surface)).exists_rep (p)
  have u1:=mP3 _ (fun _:Unit=>Surface) (fixed (Surface)) eP3 (p) _ y0 mE3 h0
  obtain ⟨r1,y1,h1⟩:= (rep_std r0.stage (Nat)).exists_rep (k)
  have u2:=mP3 _ (fun _:(Sigma (fun _:Unit=>Surface))=>Nat) (fixed (Nat)) _ (k) _ y1 (u1.reidx r1) h1
  exact Prog.fits _ _ _ _ _ _ u2 ((rT3 _ (fun s:(Sigma (fun _:Unit=>Surface))=>s.2.R) _ _ u1).reidx r1))
set_option synthInstance.maxSize 2048 in
def unit (x:p.hue):=Prog.readProp _ (fun s:(Sigma (fun s:(Sigma (fun _:Unit=>Surface))=>s.2.R))=>IsUnit s.2) (pP3 _ (fun s:(Sigma (fun _:Unit=>Surface))=>s.2.R) (p.hue) (pP3 _ (fun _:Unit=>Surface) (fixed (Surface)) eP3 (p)) (x))
set_option synthInstance.maxSize 2048 in
def d:(NSA.fixed Nat):=Prog.read _ (fun _:(Sigma (fun _:Unit=>Surface))=>Nat) (fun s:(Sigma (fun _:Unit=>Surface))=>s.2.colors.length) (pP3 _ (fun _:Unit=>Surface) (fixed (Surface)) eP3 (p)) (fixed Nat) (by
  obtain ⟨r0,y0,h0⟩:= (rep_std sG3.first (Surface)).exists_rep (p)
  have u1:=mP3 _ (fun _:Unit=>Surface) (fixed (Surface)) eP3 (p) _ y0 mE3 h0
  exact Prog.fits _ _ _ _ _ _ u1 (rep_std r0.stage (Nat)))
private theorem repPanelD {j:sG3} {s:sS3 → Surface}
  (h:Rep j p s):Rep j p.d (fun i=>(s i).colors.length):=by
 have u:=mP3 Unit (fun _=>Surface) (fixed Surface) eP3 p _ s
  mE3 h
 unfold d
 exact rP3 _ (fun _=>Nat) (fun a:Sigma (fun _:Unit=>Surface) =>
  a.2.colors.length) _ _ _ _ u
private theorem repPanelFin {j:sG3} {s:sS3 → Surface}
  (h:Rep j p s):Rep j (HFin p.d) (fun i=>Fin (s i).colors.length):=by
 have u:=mP3 Unit (fun _=>Nat) (fixed Nat) eP3 p.d _ _
  mE3 (repPanelD p h)
 exact rT3 _ (fun a:Sigma (fun _:Unit=>Nat)=>Fin a.2) _ _ u
set_option synthInstance.maxSize 2048 in
def color (i:HFin p.d):p.hue:=Prog.read _ (fun s:(Sigma (fun s:(Sigma (fun _:Unit=>Surface))=>Fin s.2.colors.length))=>s.1.2.R) (fun s:(Sigma (fun s:(Sigma (fun _:Unit=>Surface))=>Fin s.2.colors.length))=>(s.1.2.colors[s.2.val]:s.1.2.R)) (pP3 _ (fun s:(Sigma (fun _:Unit=>Surface))=>Fin s.2.colors.length) (HFin p.d) (pP3 _ (fun _:Unit=>Surface) (fixed (Surface)) eP3 (p)) (i)) (p.hue) (by
  obtain ⟨r0,y0,h0⟩:= (rep_std sG3.first (Surface)).exists_rep (p)
  have u1:=mP3 _ (fun _:Unit=>Surface) (fixed (Surface)) eP3 (p) _ y0 mE3 h0
  obtain ⟨r1,y1,h1⟩:= (repPanelFin p h0).exists_rep (i)
  have u2:=mP3 _ (fun s:(Sigma (fun _:Unit=>Surface))=>Fin s.2.colors.length) (HFin p.d) _ (i) _ y1 (u1.reidx r1) h1
  exact Prog.fits _ _ _ _ _ _ u2 ((rT3 _ (fun s:(Sigma (fun _:Unit=>Surface))=>s.2.R) _ _ u1).reidx r1))
set_option synthInstance.maxSize 2048 in
def m:=2*p.d + 4
set_option synthInstance.maxSize 2048 in
def vivid:=Prog.readProp _ (fun s:(Sigma (fun _:Unit=>Surface))=>Full (s.2.colors.map Units.val)) (pP3 _ (fun _:Unit=>Surface) (fixed (Surface)) eP3 (p))
set_option synthInstance.maxSize 2048 in
def ready (j:(NSA.fixed Nat)) (x:p.hue) :=
 Prog.readProp _ (fun s:(Sigma (fun _:(Sigma (fun _:(Sigma (fun s:(Sigma (fun _:Unit=>Surface))=>s.2.R))=>Nat))=>Nat))=>s.1.1.2∈bits (s.1.2^s.2) ((s.1.1.1.2.colors.drop s.2).map Units.val)) (pP3 _ (fun _:(Sigma (fun _:(Sigma (fun s:(Sigma (fun _:Unit=>Surface))=>s.2.R))=>Nat))=>Nat) (fixed (Nat)) (pP3 _ (fun _:(Sigma (fun s:(Sigma (fun _:Unit=>Surface))=>s.2.R))=>Nat) (fixed (Nat)) (pP3 _ (fun s:(Sigma (fun _:Unit=>Surface))=>s.2.R) (p.hue) (pP3 _ (fun _:Unit=>Surface) (fixed (Surface)) eP3 (p)) (x)) (p.m)) (j))
private theorem repHueAt {j:sG3} {s:sS3 → Surface}
  (h:Rep j p s):Rep j p.hue (fun i=>(s i).R):=by
 have u:=mP3 Unit (fun _=>Surface) (fixed Surface) eP3 p _ _ mE3 h
 exact rT3 _ (fun a:Sigma (fun _:Unit=>Surface)=>a.2.R) _ _ u
private theorem truth32 {j:sG3} {x:Hy Prop}
  {s:sS3 → Prop} (h:Rep j x s):Tr j (Truth x) s:=by
 have e:Truth x ↔ x=std True :=
  ⟨fun u=>truth_ext (iff_of_true u ((truth_std True).mpr trivial)),
   fun t=>t.symm ▸ (truth_std True).mpr trivial⟩
 exact e.trans ((h.eq_iff (rep_std j True)).trans (by simp))
private theorem repBoundLE {j:sG3} {x y:Hy Nat}
  {s t:sS3 → Nat} (hx:Rep j x s) (hy:Rep j y t) :
  Tr j (x≤y) (fun i=>s i≤t i):=truth32 (Lift.rep_map₂ (· ≤ ·) hx hy)
private theorem repBoundPow {j:sG3} {x y:Hy Nat}
  {s t:sS3 → Nat} (hx:Rep j x s) (hy:Rep j y t) :
  Rep j (x^y) (fun i=>s i ^ t i):=Lift.rep_map₂ (· ^ ·) hx hy
private theorem repReadyAt {j:sG3} {s:sS3 → Surface}
  {x:p.hue} {a:Hy Nat} {u: ∀ i,(s i).R} {m t:sS3 → Nat}
  (hp:Rep j p s) (hx:Rep j x u) (hm:Rep j p.m m) (ha:Rep j a t) :
  Tr j (p.ready a x) (fun i=>u i∈bits (m i ^ t i)
   (((s i).colors.drop (t i)).map Units.val)):=by
 have u1:=mP3 _ (fun _:Unit=>Surface) (fixed (Surface)) eP3 (p) _ _ mE3 hp
 have u2:=mP3 _ (fun s:(Sigma (fun _:Unit=>Surface))=>s.2.R) (p.hue) _ (x) _ _ u1 hx
 have u3:=mP3 _ (fun _:(Sigma (fun s:(Sigma (fun _:Unit=>Surface))=>s.2.R))=>Nat) (fixed (Nat)) _ (p.m) _ _ u2 hm
 have u4:=mP3 _ (fun _:(Sigma (fun _:(Sigma (fun s:(Sigma (fun _:Unit=>Surface))=>s.2.R))=>Nat))=>Nat) (fixed (Nat)) _ (a) _ _ u3 ha
 exact Prog.tr_readProp _ (fun s:(Sigma (fun _:(Sigma (fun _:(Sigma (fun s:(Sigma (fun _:Unit=>Surface))=>s.2.R))=>Nat))=>Nat))=>s.1.1.2∈bits (s.1.2 ^ s.2) ((s.1.1.1.2.colors.drop s.2).map Units.val)) _ _ u4
private theorem repVividAt {j:sG3} {s:sS3 → Surface} (hp:Rep j p s) :
  Tr j p.vivid (fun i=>Full ((s i).colors.map Units.val)):=by
 have u1:=mP3 _ (fun _:Unit=>Surface) (fixed (Surface)) eP3 (p) _ _ mE3 hp
 exact Prog.tr_readProp _ (fun s:(Sigma (fun _:Unit=>Surface))=>Full (s.2.colors.map Units.val)) _ _ u1
private theorem repNumeralAt {j:sG3} {s:sS3 → Surface}
  {n:Hy Nat} {t:sS3 → Nat} (hp:Rep j p s) (hn:Rep j n t) :
  Rep j (p.nat n) (fun i=>(t i:(s i).R)):=by
 have u1:=mP3 _ (fun _:Unit=>Surface) (fixed (Surface)) eP3 (p) _ _ mE3 hp
 have u2:=mP3 _ (fun _:(Sigma (fun _:Unit=>Surface))=>Nat) (fixed (Nat)) _ (n) _ _ u1 hn
 exact rP3 _ (fun s:(Sigma (fun _:(Sigma (fun _:Unit=>Surface))=>Nat))=>s.1.2.R) (fun s:(Sigma (fun _:(Sigma (fun _:Unit=>Surface))=>Nat))=>(s.2:s.1.2.R)) _ _ _ _ u2
set_option synthInstance.maxSize 2048 in
theorem start (v:p.vivid) (x):p.ready 0 x:=by
 obtain ⟨r,s,hp⟩:= (rep_std sG3.first Surface).exists_rep p
 obtain ⟨q,t,hx⟩:= (repHueAt p hp).exists_rep x
 obtain ⟨u,m,hm⟩:= (rep_std q.stage Nat).exists_rep p.m
 have a:=(hp.reidx q).reidx u
 have b:=hx.reidx u
 apply (repReadyAt p a b hm (rep_std u.stage (0:Nat))).mpr
 refine ((repVividAt p a).mp v).mono ?_
 intro i hi
 simpa using hi (t (u i))
set_option synthInstance.maxSize 2048 in
theorem finish {x} (h:p.ready p.d x) :
  ∃ n:(NSA.fixed Nat),n≤p.m ^ p.d∧p.nat n=x:=by
 obtain ⟨r,s,hp⟩:= (rep_std sG3.first Surface).exists_rep p
 obtain ⟨q,t,hx⟩:= (repHueAt p hp).exists_rep x
 obtain ⟨u,m,hm⟩:= (rep_std q.stage Nat).exists_rep p.m
 have a:=(hp.reidx q).reidx u
 have b:=hx.reidx u
 have d:=repPanelD p a
 have e:=repBoundPow hm d
 have f:=tr_ex (fixed Nat) (fun _=>Nat) (fun n=>n≤p.m ^ p.d∧p.nat n=x)
  (fun i n=>n≤m i ^ (s (q (u i))).colors.length ∧
   (n:(s (q (u i))).R)=t (u i)) (rep_std u.stage Nat) (by
   intro n w y hy
   exact tr_and _ _ _ _ (repBoundLE hy (e.reidx w))
    ((repNumeralAt p (a.reidx w) hy).eq_iff (b.reidx w)))
 refine f.mpr (((repReadyAt p a b hm d).mp h).mono ?_)
 intro i hi
 rw [List.drop_length,List.map_nil,bits] at hi
 exact hi
set_option synthInstance.maxSize 2048 in
abbrev State:=NSA.ProdObj (fixed ℕ) p.hue
private theorem repNatAddAt {j:sG3} {x y:Hy Nat}
  {s t:sS3 → Nat} (hx:Rep j x s) (hy:Rep j y t) :
  Rep j (x+y) (fun i=>s i + t i):=Lift.rep_map₂ (· + ·) hx hy
private theorem repFinAt {j:sG3} {n:Hy Nat}
  {s:sS3 → Nat} (h:Rep j n s) :
  Rep j (HFin n) (fun i=>Fin (s i)):=by
 have u:=mP3 Unit (fun _=>Nat) (fixed Nat) eP3 n _ _ mE3 h
 exact rT3 _ (fun a:Sigma (fun _:Unit=>Nat)=>Fin a.2) _ _ u
private theorem repArrAt {j:sG3} {A B:Obj.{0}}
  {s t:sS3 → Type} (ha:Rep j A s) (hb:Rep j B t) :
  Rep j (Arr A B) (fun i=>s i → t i):=by
 have u1:=mP3 _ (fun _:Unit=>Type) (fixed (Type)) eP3 (A) _ _ mE3 ha
 have u2:=mP3 _ (fun _:(Sigma (fun _:Unit=>Type))=>Type) (fixed (Type)) _ (B) _ _ u1 hb
 exact rT3 _ (fun s:(Sigma (fun _:(Sigma (fun _:Unit=>Type))=>Type))=>s.1.2 → s.2) _ _ u2
private theorem repEvalAt {j:sG3} {A B:Obj.{0}} {f:Arr A B} {x:A}
  {s t:sS3 → Type} {g: ∀ i,s i → t i} {u: ∀ i,s i}
  (ha:Rep j A s) (hb:Rep j B t) (hf:Rep j f g) (hx:Rep j x u) :
  Rep j (ieval f x) (fun i=>g i (u i)):=by
 have u1:=mP3 _ (fun _:Unit=>Type) (fixed (Type)) eP3 (A) _ _ mE3 ha
 have u2:=mP3 _ (fun _:(Sigma (fun _:Unit=>Type))=>Type) (fixed (Type)) _ (B) _ _ u1 hb
 have u3:=mP3 _ (fun s:(Sigma (fun _:(Sigma (fun _:Unit=>Type))=>Type))=>s.1.2 → s.2) (Arr A B) _ (f) _ _ u2 hf
 have u4:=mP3 _ (fun s:(Sigma (fun s:(Sigma (fun _:(Sigma (fun _:Unit=>Type))=>Type))=>s.1.2 → s.2))=>s.1.1.2) (A) _ (x) _ _ u3 hx
 exact rP3 _ (fun s:(Sigma (fun s:(Sigma (fun s:(Sigma (fun _:(Sigma (fun _:Unit=>Type))=>Type))=>s.1.2 → s.2))=>s.1.1.2))=>s.1.1.2) (fun s:(Sigma (fun s:(Sigma (fun s:(Sigma (fun _:(Sigma (fun _:Unit=>Type))=>Type))=>s.1.2 → s.2))=>s.1.1.2))=>s.1.2 s.2) _ _ _ _ u4
private theorem repColorAt {j:sG3} {s:sS3 → Surface}
  {a:HFin p.d} {t: ∀ i,Fin (s i).colors.length}
  (hp:Rep j p s) (ha:Rep j a t) :
  Rep j (p.color a) (fun i=>((s i).colors[(t i).val]:(s i).R)):=by
 have u1:=mP3 _ (fun _:Unit=>Surface) (fixed (Surface)) eP3 (p) _ _ mE3 hp
 have u2:=mP3 _ (fun s:(Sigma (fun _:Unit=>Surface))=>Fin s.2.colors.length) (HFin p.d) _ (a) _ _ u1 ha
 exact rP3 _ (fun s:(Sigma (fun s:(Sigma (fun _:Unit=>Surface))=>Fin s.2.colors.length))=>s.1.2.R) (fun s:(Sigma (fun s:(Sigma (fun _:Unit=>Surface))=>Fin s.2.colors.length))=>(s.1.2.colors[s.2.val]:s.1.2.R)) _ _ _ _ u2
private theorem repValAt {j:sG3} {n:Hy Nat}
  {s:sS3 → Nat} {x:HFin n} {u: ∀ i,Fin (s i)}
  (hn:Rep j n s) (hx:Rep j x u):Rep j (hval x) (fun i=>(u i).val):=by
 have u1:=mP3 _ (fun _:Unit=>Nat) (fixed (Nat)) eP3 (n) _ _ mE3 hn
 have u2:=mP3 _ (fun s:(Sigma (fun _:Unit=>Nat))=>Fin s.2) (HFin n) _ (x) _ _ u1 hx
 exact rP3 _ (fun _:(Sigma (fun s:(Sigma (fun _:Unit=>Nat))=>Fin s.2))=>Nat) (fun s:(Sigma (fun s:(Sigma (fun _:Unit=>Nat))=>Fin s.2))=>s.2.val) _ _ _ _ u2
private theorem repHueMul33 {j:sG3} {s:sS3 → Surface}
  {x y:p.hue} {a b: ∀ i,(s i).R} (hp:Rep j p s) (hx:Rep j x a) (hy:Rep j y b) :
  Rep j (x * y) (fun i=>a i * b i):=by
 have u1:=mP3 _ (fun _:Unit=>Surface) (fixed (Surface)) eP3 (p) _ _ mE3 hp
 have u2:=mP3 _ (fun s:(Sigma (fun _:Unit=>Surface))=>s.2.R) (p.hue) _ (x) _ _ u1 hx
 have u3:=mP3 _ (fun s:(Sigma (fun s:(Sigma (fun _:Unit=>Surface))=>s.2.R))=>s.1.2.R) (p.hue) _ (y) _ _ u2 hy
 exact rP3 _ (fun s:(Sigma (fun s:(Sigma (fun s:(Sigma (fun _:Unit=>Surface))=>s.2.R))=>s.1.2.R))=>s.1.1.2.R) (fun s:(Sigma (fun s:(Sigma (fun s:(Sigma (fun _:Unit=>Surface))=>s.2.R))=>s.1.2.R))=>s.1.2 * s.2) _ _ _ _ u3
private theorem repHueAdd33 {j:sG3} {s:sS3 → Surface}
  {x y:p.hue} {a b: ∀ i,(s i).R} (hp:Rep j p s) (hx:Rep j x a) (hy:Rep j y b) :
  Rep j (x + y) (fun i=>a i + b i):=by
 have u1:=mP3 _ (fun _:Unit=>Surface) (fixed (Surface)) eP3 (p) _ _ mE3 hp
 have u2:=mP3 _ (fun s:(Sigma (fun _:Unit=>Surface))=>s.2.R) (p.hue) _ (x) _ _ u1 hx
 have u3:=mP3 _ (fun s:(Sigma (fun s:(Sigma (fun _:Unit=>Surface))=>s.2.R))=>s.1.2.R) (p.hue) _ (y) _ _ u2 hy
 exact rP3 _ (fun s:(Sigma (fun s:(Sigma (fun s:(Sigma (fun _:Unit=>Surface))=>s.2.R))=>s.1.2.R))=>s.1.1.2.R) (fun s:(Sigma (fun s:(Sigma (fun s:(Sigma (fun _:Unit=>Surface))=>s.2.R))=>s.1.2.R))=>s.1.2 + s.2) _ _ _ _ u3
private theorem repProd33 {j:sG3} {A B:Obj.{0}}
  {s t:sS3 → Type} (ha:Rep j A s) (hb:Rep j B t) :
  Rep j (ProdObj A B) (fun i=>s i × t i):=by
 have u1:=mP3 _ (fun _:Unit=>Type) (fixed (Type)) eP3 (A) _ _ mE3 ha
 have u2:=mP3 _ (fun _:(Sigma (fun _:Unit=>Type))=>Type) (fixed (Type)) _ (B) _ _ u1 hb
 exact rT3 _ (fun s:(Sigma (fun _:(Sigma (fun _:Unit=>Type))=>Type))=>s.1.2 × s.2) _ _ u2
private theorem repA33 {j:sG3} {A B:Obj.{0}} {x:ProdObj A B}
  {s t:sS3 → Type} {a: ∀ i,s i × t i}
  (ha:Rep j A s) (hb:Rep j B t) (hx:Rep j x a) :
  Rep j (ifst x) (fun i=>(a i).1):=by
 have u1:=mP3 _ (fun _:Unit=>Type) (fixed (Type)) eP3 (A) _ _ mE3 ha
 have u2:=mP3 _ (fun _:(Sigma (fun _:Unit=>Type))=>Type) (fixed (Type)) _ (B) _ _ u1 hb
 have u3:=mP3 _ (fun s:(Sigma (fun _:(Sigma (fun _:Unit=>Type))=>Type))=>s.1.2 × s.2) (ProdObj A B) _ (x) _ _ u2 hx
 exact rP3 _ (fun s:(Sigma (fun s:(Sigma (fun _:(Sigma (fun _:Unit=>Type))=>Type))=>s.1.2 × s.2))=>s.1.1.2) (fun s:(Sigma (fun s:(Sigma (fun _:(Sigma (fun _:Unit=>Type))=>Type))=>s.1.2 × s.2))=>s.2.1) _ _ _ _ u3
private theorem repB33 {j:sG3} {A B:Obj.{0}} {x:ProdObj A B}
  {s t:sS3 → Type} {a: ∀ i,s i × t i}
  (ha:Rep j A s) (hb:Rep j B t) (hx:Rep j x a) :
  Rep j (isnd x) (fun i=>(a i).2):=by
 have u1:=mP3 _ (fun _:Unit=>Type) (fixed (Type)) eP3 (A) _ _ mE3 ha
 have u2:=mP3 _ (fun _:(Sigma (fun _:Unit=>Type))=>Type) (fixed (Type)) _ (B) _ _ u1 hb
 have u3:=mP3 _ (fun s:(Sigma (fun _:(Sigma (fun _:Unit=>Type))=>Type))=>s.1.2 × s.2) (ProdObj A B) _ (x) _ _ u2 hx
 exact rP3 _ (fun s:(Sigma (fun s:(Sigma (fun _:(Sigma (fun _:Unit=>Type))=>Type))=>s.1.2 × s.2))=>s.1.2) (fun s:(Sigma (fun s:(Sigma (fun _:(Sigma (fun _:Unit=>Type))=>Type))=>s.1.2 × s.2))=>s.2.2) _ _ _ _ u3
private theorem transition33 (p:Surface) :
  let m:=2*p.colors.length+4
  let ok (s:ℕ × p.R):=s.2∈bits (m ^ s.1) ((p.colors.drop s.1).map Units.val)
  ∃ f:ℕ × p.R → Fin m → ℕ × p.R, ∀ s,s.1 < p.colors.length → ok s →
   ∃ (i:Fin p.colors.length) (a b:p.R),a + (p.colors[i.val]:p.R) * b=s.2 ∧
    ∀ t,(f s t).1=s.1 + 1∧ok (f s t)∧a + t.val * b=(f s t).2:=by
 let m:=2*p.colors.length+4
 let ok (s:ℕ × p.R):=s.2∈bits (m ^ s.1) ((p.colors.drop s.1).map Units.val)
 let condition (s:ℕ × p.R) (g:Fin m → ℕ × p.R) :=
  s.1 < p.colors.length → ok s →
   ∃ (i:Fin p.colors.length) (a b:p.R),a + (p.colors[i.val]:p.R) * b=s.2 ∧
    ∀ t,(g t).1=s.1 + 1∧ok (g t)∧a + t.val * b=(g t).2
 change ∃ f:ℕ × p.R → Fin m → ℕ × p.R, ∀ s,condition s (f s)
 refine Classical.skolem.mp ?_
 unfold condition ok
 rintro ⟨j,x⟩
 by_cases hj:j < p.colors.length
 ·dsimp only
  by_cases h:x∈bits ((2*p.colors.length+4)^j) ((p.colors.drop j).map Units.val)
  ·rw [List.drop_eq_getElem_cons hj,List.map_cons,bits] at h
   obtain ⟨a,c,b,e,rfl⟩:= h
   exact ⟨fun t=>(j+1,a+t.val*b),fun _ _ =>
    ⟨⟨j,hj⟩,_,_,rfl,fun t =>
     ⟨rfl,widen (by dsimp only; rw [pow_succ,mul_comm]; gcongr; have:=t.isLt; omega) c e,rfl⟩⟩⟩
  ·exact ⟨fun _=>(j,x),fun _ h'=>(h h').elim⟩
 ·exact ⟨fun _=>(j,x),fun hj'=>(hj hj').elim⟩
set_option synthInstance.maxSize 2048 in
theorem transition :
  ∃ f:NSA.Arr p.State (NSA.Arr (HFin p.m) p.State),
   ∀ (s:p.State),ifst s < p.d → p.ready (ifst s) (isnd s) →
    ∃ i a b,a + p.color i * b=isnd s ∧
    ∀ t,ifst (f s t)=ifst s + 1∧p.ready (ifst (f s t)) (isnd (f s t)) ∧
     a + p.nat (hval t) * b=isnd (f s t):=by
 obtain ⟨r,s,h⟩:= (rep_std sG3.first Surface).exists_rep p
 have d:=repPanelD p h
 have c:=repHueAt p h
 have N:=rep_std r.stage Nat
 have w:=repProd33 N c
 have m:Rep r.stage p.m (fun i=>2*(s i).colors.length+4) :=
  repNatAddAt (Lift.rep_map₂ (· * ·) (rep_std r.stage (2:Nat)) d) (rep_std r.stage (4:Nat))
 have e:=repFinAt m
 have u:=repArrAt e w
 obtain ⟨f,hf⟩:= (repArrAt w u).exists_represented (fun i=>(transition33 (s i)).choose)
 refine ⟨f,?_⟩
 intro x hx hy
 obtain ⟨q,v,hv⟩:= w.exists_rep x
 have a:=repA33 (N.reidx q) (c.reidx q) hv
 have b:=repB33 (N.reidx q) (c.reidx q) hv
 have l:=(truth32 (Lift.rep_map₂ (· < ·) a (d.reidx q))).mp hx
 have t:=(repReadyAt p (h.reidx q) b (m.reidx q) a).mp hy
 obtain ⟨z,_,hz⟩:= NSA.reindex_of_eventually (l.and t)
 have k:=(h.reidx q).reidx z
 have g:=repHueAt p k
 have H:=fun j=>(transition33 (s (q (z j)))).choose_spec (v (z j)) (hz j).1 (hz j).2
 obtain ⟨i,hi⟩:= (repPanelFin p k).exists_represented (fun j=>(H j).choose)
 obtain ⟨y,hy'⟩:= g.exists_represented (fun j=>(H j).choose_spec.choose)
 obtain ⟨o,ho⟩:= g.exists_represented (fun j=>(H j).choose_spec.choose_spec.choose)
 have E:=fun j=>(H j).choose_spec.choose_spec.choose_spec
 refine ⟨i,y,o,?_,?_⟩
 ·exact ((repHueAdd33 p k hy' (repHueMul33 p k (repColorAt p k hi) ho)).eq_iff
   (b.reidx z)).mpr (Filter.Eventually.of_forall fun j=>(E j).1)
 ·intro j
  have K:=(m.reidx q).reidx z
  obtain ⟨r',T,hj⟩:= (repFinAt K).exists_rep j
  have W:=((w.reidx q).reidx z).reidx r'
  have f':=repEvalAt (w.reidx q) (u.reidx q) (hf.reidx q) hv
  have v':=repEvalAt (repFinAt (K.reidx r')) W ((f'.reidx z).reidx r') hj
  have p':=k.reidx r'
  have n':=rep_std r'.stage Nat
  have c':=repHueAt p p'
  have a':=repA33 n' c' v'
  have b':=repB33 n' c' v'
  have u':=repNatAddAt ((a.reidx z).reidx r') (rep_std r'.stage (1:Nat))
  have w':=repNumeralAt p p' (repValAt (K.reidx r') hj)
  have l':=repHueAdd33 p p' (hy'.reidx r') (repHueMul33 p p' w' (ho.reidx r'))
  exact (tr_and _ _ _ _ (a'.eq_iff u') (tr_and _ _ _ _
   (repReadyAt p p' b' (K.reidx r') a') (l'.eq_iff b'))).mpr
   (Filter.Eventually.of_forall fun j'=>(E (r' j')).2 (T j'))
end Panel
end SQ.Sampling
end
-- Unit OAI.NumberTheory.RankCircuits.SQ.Sampling.Reduced
section
namespace SQ.Sampling
section Pi
variable {I:Type*} {F:I → Type*} [∀ i,Field (F i)]
variable {k:ℕ}
set_option synthInstance.maxSize 2048 in
private theorem mixer (tag:I → ℕ) (th: ∀ i,tag i < 2^k)
  (d:List (∀ i,F i))
  (seed: ∀ (j:ℕ) (x: ∀ i,F i),
   ∃ y∈bits 1 d, ∀ i,tag i=j → y i=x i) :
  ∃ l:List (∀ i,F i),l.length=d.length + k∧Full l:=by
 induction k generalizing tag d with
 | zero =>
  refine ⟨d,rfl,fun x => ?_⟩
  obtain ⟨y,h,e⟩:= seed 0 x
  simpa [show y=x from funext fun i=>e i (by simpa using th i)] using h
 | succ k ih =>
  let a (i):F i:=if tag i % 2=0 then 0 else 1
  have small (i):tag i / 2 < 2^k:=(Nat.div_lt_iff_lt_mul (by decide)).mpr (th i)
  obtain ⟨l,dl,h⟩:= ih (fun i=>tag i / 2) small (a::d) (by
   intro j x
   obtain ⟨y,p,f⟩:= seed (2*j) x
   obtain ⟨z,q,g⟩:= seed (2*j+1) (x-y)
   rw [bits]
   refine ⟨_,⟨_,p,_,q,rfl⟩,fun i hi => ?_⟩
   by_cases e:tag i % 2=0
   ·simpa [a,e] using f i (by omega)
   ·simp [a,e,g i (by omega)])
  simp at dl
  exact ⟨_,by omega,h⟩
set_option synthInstance.maxSize 2048 in
private theorem product_full [Finite I] [∀ i,Finite (F i)]
  (bound:Nat.card (∀ i,F i)≤2 ^ (2^k)) :
  ∃ l:List (∀ i,F i),l.length=3*k∧Full l:=by
 classical
 let:=Fintype.ofFinite I
 have size:Fintype.card I≤2^k:=by
  apply (pow_le_pow_iff_right₀ (by decide:1 < (2:ℕ))).mp
  refine le_trans ?_ bound
  rw [Nat.card_pi,← Finset.card_univ, ← Finset.prod_const]
  exact Finset.prod_le_prod (fun i _=>by
   let:=Fintype.ofFinite (F i)
   rw [Nat.card_eq_fintype_card]
   exact Fintype.one_lt_card)
 let tag (i:I):=((Fintype.equivFin I) i).val
 have th (i):tag i < 2^k:=lt_of_lt_of_le (Fin.isLt _) size
 have inj:Function.Injective tag:=Fin.val_injective.comp (Fintype.equivFin I).injective
 have bd (i):Nat.card (F i)≤2 ^ (2^k) :=
  (Nat.card_le_card_of_surjective (fun x=>x i)
   (fun y=>⟨Pi.single i y,Pi.single_eq_same ..⟩)).trans bound
 choose b len full using fun i=>field_full (F i) k (bd i)
 let d:=List.ofFn (fun j:Fin (2*k)=>fun i=>(b i)[j.val]'(by rw [len]; exact j.isLt))
 have row (i):d.map (Pi.evalRingHom F i)=b i:=by
  refine List.ext_getElem (by simp [d,len]) (fun j _ _ => ?_)
  simp only [d,List.getElem_map,List.getElem_ofFn]; rfl
 obtain ⟨l,dl,h⟩:= mixer tag th d (by
  intro j x
  by_cases e: ∃ i,tag i=j
  ·obtain ⟨i,rfl⟩:= e
   have f:=full i (x i)
   rw [← row] at f
   obtain ⟨y,p,q⟩:= bits_map_lift _ _ _ f
   exact ⟨_,p,fun i' t=>by obtain rfl:=inj t; exact q⟩
  ·exact ⟨_,bits_zero _ _,fun i t=>False.elim (e ⟨_,t⟩)⟩)
 simp only [d,List.length_ofFn] at dl
 exact ⟨_,by omega,h⟩
end Pi
variable {A B:Type*} [CommRing A] [CommRing B]
set_option synthInstance.maxSize 2048 in
def Covers (f:A →+* B) (l:List A) :=
 ∀ x, ∃ y∈bits 1 l,f y=x
set_option synthInstance.maxSize 2048 in
theorem lift_cover (f:A →+* B) (s:Function.Surjective f)
  {l:List B} (g:Full l) :
  ∃ d,d.length=l.length∧Covers f d:=by
 choose p t using s
 refine ⟨l.map p,by simp,fun x=>bits_map_lift f _ _ ?_⟩
 simpa [List.map_map,Function.comp_def,t] using g x
set_option synthInstance.maxSize 2048 in
variable (A) in
theorem reduced_full [Finite A] [IsReduced A] (k:ℕ) (bound:Nat.card A≤2 ^ (2^k)) :
  ∃ l:List A,l.length=3*k∧Full l:=by
 let (i:MaximalSpectrum A):=Ideal.Quotient.field i.asIdeal
 have (i:MaximalSpectrum A):Finite (A ⧸ i.asIdeal) :=
  Finite.of_surjective _ Ideal.Quotient.mk_surjective
 let f:=(IsArtinianRing.equivPi A).toRingEquiv
 obtain ⟨l,len,h⟩:= product_full (le_trans (Nat.card_le_card_of_surjective f f.surjective) bound)
 obtain ⟨d,ld,q⟩:= lift_cover (f:A →+* _) f.surjective h
 refine ⟨_,ld.trans len,fun x => ?_⟩
 obtain ⟨y,p,e⟩:= q (f x)
 exact (f.injective e) ▸ p
end SQ.Sampling
end
-- Unit OAI.NumberTheory.RankCircuits.SQ.Units
section
namespace SQ
open Square Module Real NumberField
open scoped Classical
set_option synthInstance.maxSize 2048 in
theorem two_units {R:Type*} [CommRing R] [Finite R] (h:IsUnit (2:R)) (a:R) :
  ∃ u v:Rˣ,(u:R) + (v:R)=a:=by
 obtain ⟨n,m,lt,e⟩: ∃ n m:ℕ,n < m∧(a-1)^n=(a-1)^m:=by
  obtain ⟨i,j,ne,e⟩:= Finite.exists_ne_map_eq_of_infinite (fun i:ℕ=>(a-1)^i)
  rcases lt_or_gt_of_ne ne with lt|lt
  ·exact ⟨_,_,lt,e⟩
  ·exact ⟨_,_,lt,e.symm⟩
 let u:=2 * (a-1) ^ (m-n) - 1
 have both:IsUnit (u * (a-u)):=by
  by_contra hu
  obtain ⟨I,hI,hx⟩:= exists_max_ideal_of_mem_nonunits hu
  let q:=Ideal.Quotient.mk I
  have eq:q (u*(a-u))=0:=Ideal.Quotient.eq_zero_iff_mem.mpr hx
  have en:=congrArg q e
  simp only [u,map_mul,map_sub,map_one,map_pow,map_ofNat] at eq en
  by_cases hz:q a=1
  ·have:(2:R ⧸ I) ≠ 0:=by simpa only [map_ofNat] using (h.map q).ne_zero
   rw [hz,sub_self,zero_pow (by omega)] at eq
   apply this
   linear_combination -eq
  ·have he:(q a-1) ^ (m-n)=1:=by
    apply mul_right_cancel₀ (pow_ne_zero n (sub_ne_zero.mpr hz))
    rw [← pow_add,Nat.sub_add_cancel lt.le,one_mul,en]
   apply hz; rw [he] at eq; linear_combination eq
 obtain ⟨hu,hv⟩:= (Commute.all _ _).isUnit_mul_iff.mp both
 exact ⟨hu.unit,hv.unit,by simp⟩
variable (K:Type) [Field K] [NumberField K]
set_option synthInstance.maxSize 2048 in
abbrev Trunc (N:ℕ):=𝓞 K ⧸ Ideal.span {(N:𝓞 K)}
set_option synthInstance.maxSize 2048 in
abbrev trunc (N:ℕ):𝓞 K →+* Trunc K N:=Ideal.Quotient.mk _
set_option synthInstance.maxSize 2048 in
theorem finite_trunc {N:ℕ} (h:0 < N):Finite (Trunc K N):=by
 apply Ideal.finiteQuotientOfFreeOfNeBot
 rw [Ne,Ideal.span_singleton_eq_bot]
 exact_mod_cast h.ne'
set_option synthInstance.maxSize 2048 in
omit [NumberField K] in
theorem trunc_zero (N:ℕ):trunc K N N=0 :=
 Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
set_option synthInstance.maxSize 2048 in
theorem trunc_lift (k:Kit K) {N:ℕ} (hN:0 < N) (a:Trunc K N) :
  ∃ b:𝓞 K,trunc K N b=a ∧
   house (b:K)≤log (finrank ℚ K) + k.cost + log N:=by
 obtain ⟨x,rfl⟩:= Ideal.Quotient.mk_surjective a
 let f:=k.b.equivFun
 let y:=f.symm fun j=>f x j / (N:ℤ)
 refine ⟨x - N • y, ?_, ?_⟩
 ·rw [nsmul_eq_mul,map_sub,map_mul,trunc_zero,zero_mul,sub_zero]
 ·have hd:(1:ℝ)≤finrank ℚ K:=by exact_mod_cast Module.finrank_pos
  have hn:(1:ℝ)≤N:=by exact_mod_cast hN
  refine house_le.mpr ⟨add_nonneg (add_nonneg (log_nonneg hd) k.nonneg) (log_nonneg hn),
   fun σ => ?_⟩
  rw [exp_add,exp_add,exp_log (by linarith),exp_log (by linarith),mul_assoc]
  apply k.arch_size
  intro j
  have e:f (x - N • y) j=f x j % N:=by
   rw [map_sub,map_nsmul,Pi.sub_apply,Pi.smul_apply,nsmul_eq_mul,
     LinearEquiv.apply_symm_apply]
   exact (sub_eq_iff_eq_add.mpr (Int.emod_add_mul_ediv ..).symm)
  have n:(0:ℤ) < N:=by exact_mod_cast hN
  rw [← k.b.equivFun_apply,e]
  exact_mod_cast (abs_of_nonneg (Int.emod_nonneg _ n.ne')).le.trans (Int.emod_lt_of_pos _ n).le
set_option synthInstance.maxSize 2048 in
def Agrees (N:ℕ) (a b:K):Prop :=
 ∃ t:K,IsIntegral ℤ t∧a-b=(N:K)*t
set_option synthInstance.maxSize 2048 in
omit [NumberField K] in
theorem agrees_quo {N:ℕ} {x y:𝓞 K} (h:trunc K N x=trunc K N y) :
  Agrees K N x y:=by
 have h0:trunc K N (x-y)=0:=by rw [map_sub,h,sub_self]
 obtain ⟨t,e⟩:= Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0)
 refine ⟨t,t.2,?_⟩
 simpa using congrArg (fun z:𝓞 K=>(z:K)) e
end SQ
end
-- Unit OAI.NumberTheory.RankCircuits.SQ.Sampling.Principal
section
namespace SQ.Sampling
variable {A:Type*} [CommRing A]
set_option synthInstance.maxSize 2048 in
private theorem nildepth [Finite A] (r:A) (nil:r∈nilradical A)
  (m:ℕ) (bound:Nat.card A≤2^m):r^m=0:=by
 classical
 let:=Fintype.ofFinite A
 let J (j:ℕ):=Ideal.span {r^j}
 have step (j:ℕ) (ne:r^j ≠ 0) :
   2 * Nat.card (J (j+1))≤Nat.card (J j):=by
  have le:J (j+1)≤J j:=Ideal.span_singleton_le_span_singleton.mpr ⟨r,pow_succ _ _⟩
  have out:r^j ∉ J (j+1):=by
   intro hx
   obtain ⟨b,e⟩:= Ideal.mem_span_singleton.mp hx
   rw [pow_succ,mul_assoc] at e
   have unit:=(mem_nilradical.mp (Ideal.mul_mem_right b _ nil)).isUnit_one_sub
   exact ne (unit.mul_left_cancel (by linear_combination e))
  have lt:Nat.card (J (j+1)) < Nat.card (J j):=by
   simp only [Nat.card_eq_fintype_card]
   refine Fintype.card_lt_of_injective_of_notMem (Set.inclusion le)
    (Set.inclusion_injective le)
    (b:=⟨r^j,Ideal.mem_span_singleton.mpr dvd_rfl⟩) ?_
   rintro ⟨⟨x,h⟩,e⟩
   cases e
   exact out h
  have dv:Nat.card (J (j+1)) ∣ Nat.card (J j) :=
   AddSubgroup.card_dvd_of_le (show (J (j+1)).toAddSubgroup≤(J j).toAddSubgroup from le)
  have q:=Nat.le_of_dvd (Nat.sub_pos_of_lt lt) (Nat.dvd_sub dv dvd_rfl)
  omega
 by_contra ne
 have grow (j:ℕ) (nz:r^j ≠ 0) :
   2^j * Nat.card (J j)≤Nat.card A:=by
  induction j with
  | zero=>rw [pow_zero,one_mul]; exact Nat.card_le_card_of_injective _ Subtype.val_injective
  | succ j ih =>
   have old:r^j ≠ 0:=by intro h; exact nz (by rw [pow_succ,h,zero_mul])
   rw [pow_succ,mul_assoc]
   exact (Nat.mul_le_mul_left _ (step j old)).trans (ih old)
 have final:2≤Nat.card (J m) :=
  (by have:0 < Nat.card (J (m+1)):=Nat.card_pos; have:=step m ne; omega)
 exact (not_lt_of_ge ((grow m ne).trans bound)) (by nlinarith [pow_pos (show 0 < 2 by decide) m])
set_option synthInstance.maxSize 2048 in
theorem principal_full [Finite A] [IsPrincipalIdealRing A] (k:ℕ)
  (bound:Nat.card A≤2 ^ (2^k)) :
  ∃ l:List A,l.length=4*k∧Full l:=by
 let N:=nilradical A
 let r:=Submodule.IsPrincipal.generator N
 have span:Ideal.span {r}=N:=Submodule.IsPrincipal.span_singleton_generator N
 have nil:r∈N:=span ▸ Ideal.mem_span_singleton.mpr dvd_rfl
 let f:=Ideal.Quotient.mk N
 have sur:Function.Surjective f:=Ideal.Quotient.mk_surjective
 have:IsReduced (A ⧸ nilradical A) :=
  (Ideal.isRadical_iff_quotient_reduced _).mp (Ideal.radical_isRadical _)
 have:=Finite.of_surjective f sur
 obtain ⟨l,len,h⟩:= reduced_full (A ⧸ nilradical A) k
  ((Nat.card_le_card_of_surjective f sur).trans bound)
 have stage (j:ℕ) :
   ∃ d:List A,d.length=3*k + j ∧
    ∀ x, ∃ y∈bits 1 d,r^(2^j) ∣ x - y:=by
  induction j with
  | zero =>
   obtain ⟨d,e,a⟩:= lift_cover f sur h
   refine ⟨d,by omega,fun x => ?_⟩
   obtain ⟨y,p,t⟩:= a (f x)
   exact ⟨_,p,by rw [pow_zero,pow_one, ← Ideal.mem_span_singleton,span]; exact Ideal.Quotient.eq.mp t.symm⟩
  | succ j ih =>
   obtain ⟨d,e,a⟩:= ih
   refine ⟨r^(2^j) :: d,by simp [e,Nat.add_assoc],fun x => ?_⟩
   obtain ⟨_,p,u,g⟩:= a x
   obtain ⟨_,q,v,t⟩:= a u
   rw [bits,pow_succ,pow_mul]
   exact ⟨_,⟨_,p,_,q,rfl⟩,v,by linear_combination g + r^(2^j) * t⟩
 obtain ⟨d,e,a⟩:= stage k
 refine ⟨d,by omega,fun x => ?_⟩
 obtain ⟨y,p,t⟩:= a x
 rw [nildepth r nil _ bound,zero_dvd_iff,sub_eq_zero] at t
 exact t.symm ▸ p
set_option synthInstance.maxSize 2048 in
private theorem to_units [Finite A] (two:IsUnit (2:A)) (l:List A) :
  ∃ d:List Aˣ,d.length=2*l.length∧bits 1 l ⊆ bits 1 (d.map Units.val):=by
 induction l with
 | nil=>exact ⟨[],rfl,fun _ h=>h⟩
 | cons a l ih =>
  obtain ⟨d,len,h⟩:= ih
  obtain ⟨u,v,e⟩:= two_units two a
  refine ⟨u::v::d,by simp [len]; omega, ?_⟩
  rw [bits,List.map_cons,List.map_cons,bits,bits]
  rintro _ ⟨y,p,z,q,rfl⟩
  exact ⟨_,⟨_,h p,_,h q,rfl⟩,z,⟨_,h q,_,bits_zero _ _,by simp⟩, by rw [← e]; ring⟩
set_option synthInstance.maxSize 2048 in
theorem unit_full [Finite A] [IsPrincipalIdealRing A] (two:IsUnit (2:A)) (k:ℕ)
  (bound:Nat.card A≤2 ^ (2^k)) :
  ∃ l:List Aˣ,l.length=8*k∧Full (l.map Units.val):=by
 obtain ⟨b,e,p⟩:= principal_full k bound
 obtain ⟨l,g,h⟩:= to_units two b
 exact ⟨_,by omega,fun x=>h (p x)⟩
end SQ.Sampling
end
-- Unit OAI.NumberTheory.RankCircuits.SQ.Sampling.Window
section
namespace SQ.Sampling
open Square NumberField Real Module
open scoped Classical
set_option synthInstance.maxSize 2048 in
private theorem quot_principal {R:Type} [CommRing R] [IsDedekindDomain R]
  {I:Ideal R} (h:I ≠ 0):IsPrincipalIdealRing (R ⧸ I):=by
 constructor
 intro J
 have le:I≤Ideal.comap (Ideal.Quotient.mk I) J :=
  Ideal.map_le_iff_le_comap.mp (by rw [Ideal.map_quotient_self]; exact bot_le)
 obtain ⟨a,ha⟩:= IsDedekindDomain.exists_sup_span_eq le h
 refine ⟨Ideal.Quotient.mk I a, ?_⟩
 rw [← Ideal.map_comap_of_surjective (Ideal.Quotient.mk I)
  Ideal.Quotient.mk_surjective J, ← ha,
  Ideal.map_sup,Ideal.map_quotient_self,bot_sup_eq,Ideal.map_span,Set.image_singleton]
variable (K:Type) [Field K] [NumberField K] {I:Type} [Finite I]
set_option synthInstance.maxSize 2048 in
omit [NumberField K] in
private theorem nut {a N:ℕ} (h:Nat.Coprime a N) :
  IsUnit (a:Trunc K N):=by
 have c:IsCoprime (a:Trunc K N) (N:Trunc K N):=by
  simpa using h.isCoprime.map (Int.castRingHom (Trunc K N))
 have z:(N:Trunc K N)=0:=by simpa using trunc_zero K N
 exact isCoprime_zero_right.mp (z ▸ c)
set_option synthInstance.maxSize 2048 in
private theorem card_window {k:ℕ} {N:I → ℕ} (z: ∀ i,0 < N i)
  (bound: ∀ i,Nat.card I * (finrank ℚ K * log (N i))≤(2:ℝ)^k * log 2) :
  Nat.card (∀ i,Trunc K (N i))≤2 ^ (2 ^ k):=by
 let:=Fintype.ofFinite I
 let (i:I):=finite_trunc K (z i)
 refine (Nat.cast_le (α:=ℝ)).mp ?_
 rw [← log_le_log_iff (by exact_mod_cast Nat.card_pos) (by positivity),Nat.card_pi]
 have card (i):Nat.card (Trunc K (N i))=N i ^ finrank ℚ K:=by
  rw [← RingOfIntegers.rank]
  refine Eq.trans ?_ (Ideal.absNorm_span_natCast (S:=𝓞 K) (N i))
  rw [Ideal.absNorm_apply]
  rfl
 simp_rw [card,Nat.cast_prod,Nat.cast_pow,Nat.cast_ofNat]
 rw [log_prod (by intro i _; specialize z i; positivity)]
 simp_rw [log_pow,Nat.cast_pow,Nat.cast_ofNat]
 cases isEmpty_or_nonempty I
 ·simp only [Finset.univ_eq_empty,Finset.sum_empty]
  exact mul_nonneg (by positivity) (log_nonneg (by norm_num))
 refine le_of_mul_le_mul_left ?_ (show 0 < (Nat.card I:ℝ) by exact_mod_cast Nat.card_pos)
 rw [Finset.mul_sum]
 simpa [Nat.card_eq_fintype_card] using Finset.sum_le_sum (s:=Finset.univ) fun i _=>bound i
set_option synthInstance.maxSize 2048 in
theorem window (b:Kit K) {k:ℕ} {N:I → ℕ} (z: ∀ i,0 < N i)
  (bound: ∀ i,Nat.card I * (finrank ℚ K * log (N i))≤(2:ℝ)^k * log 2)
  (clean: ∀ i a,0 < a → a < 2*(8*k)+4 → Nat.Coprime a (N i)) :
  ∃ p:Surface, ∃ f:p.R → I → K,p.colors.length=8*k ∧
   Full (p.colors.map Units.val) ∧
   (∀ a:ℕ,0 < a → a < 2*p.colors.length + 4 → IsUnit (a:p.R)) ∧
   (∀ a i,IsIntegral ℤ (f a i)) ∧
   (∀ a i,house (f a i)≤log (finrank ℚ K) + b.cost + log (N i)) ∧
   (∀ i,Agrees K (N i) (f 1 i) 1) ∧
   (∀ a d i,Agrees K (N i) (f (a+d) i) (f a i + f d i)) ∧
   (∀ a d i,Agrees K (N i) (f (a*d) i) (f a i * f d i)) ∧
   (∀ x:K,IsIntegral ℤ x → ∃ a, ∀ i,Agrees K (N i) x (f a i)):=by
 let (i:I):=finite_trunc K (z i)
 let R:= ∀ i,Trunc K (N i)
 have u (a:ℕ) (h:0 < a) (g:a < 2*(8*k)+4):IsUnit (a:R):=by
  refine Pi.isUnit_iff.mpr fun i => ?_
  simpa [R] using nut K (clean i a h g)
 have two:IsUnit (2:R):=by simpa using u 2 (by decide) (by omega)
 have:IsPrincipalIdealRing R:=by
  refine isPrincipalIdealRing_pi_iff.mpr fun i=>quot_principal ?_
  change (Ideal.span {_}:Ideal (𝓞 K)) ≠ ⊥
  rw [Ne,Ideal.span_singleton_eq_bot]
  exact_mod_cast (z i).ne'
 obtain ⟨l,len,all⟩:= unit_full two k (card_window K z bound)
 choose w e fee using fun (a:R) i=>trunc_lift K b (z i) (a i)
 refine ⟨⟨R,l⟩, fun a i=>w a i,len,all, ?_,fun a i=>(w a i).2,fee,fun i => ?_,
  fun (a d:R) i => ?_,fun (a d:R) i => ?_, ?_⟩
 ·simpa only [len] using u
 ·apply agrees_quo (y:=1)
  rw [map_one,e]; rfl
 ·apply agrees_quo (y:=w a i + w d i)
  rw [map_add,e,e,e]; rfl
 ·apply agrees_quo (y:=w a i * w d i)
  rw [map_mul,e,e,e]; rfl
 ·intro x hx
  let v:𝓞 K:=⟨x,hx⟩
  exact ⟨fun i=>trunc K (N i) v,fun i=>agrees_quo K (x:=v) (e (fun j=>trunc K (N j) v) i).symm⟩
end SQ.Sampling
end
-- Unit OAI.NumberTheory.RankCircuits.SQ.Sampling.Register
section
namespace SQ.Sampling.Panel
open NSA NSA.Transfer Square Filter ShelfModel
open scoped Classical
private abbrev a33 (k:NF)(n:Hy Nat)(a b:k.K):Prop:=
 Prog.readProp _ (fun s:(Sigma (fun s:(Sigma (fun s:(Sigma (fun _:(Sigma (fun _:Unit=>StationField))=>Nat))=>s.1.2.K))=>s.1.1.2.K))=>Agrees s.1.1.1.2.K s.1.1.2 s.1.2 s.2) (pP3 _ (fun s:(Sigma (fun s:(Sigma (fun _:(Sigma (fun _:Unit=>StationField))=>Nat))=>s.1.2.K))=>s.1.1.2.K) (k.K) (pP3 _ (fun s:(Sigma (fun _:(Sigma (fun _:Unit=>StationField))=>Nat))=>s.1.2.K) (k.K) (pP3 _ (fun _:(Sigma (fun _:Unit=>StationField))=>Nat) (fixed (Nat)) (pP3 _ (fun _:Unit=>StationField) (fixed (StationField)) eP3 (k)) n) (a)) (b))
private abbrev dn33 (n:Hy Nat)(v:Hy Real)(p:HPrime):Hy Nat:=
 p.nat ^ P743Read.map₃ (fun (n:ℕ) (l x:ℝ)=>⌈x*n/l⌉₊) n p.log v
section
variable {j:sG3}{k:NF}{u:sS3 → StationField}
 {a b:k.K}{x y:∀ i,(u i).K}{n:Hy Nat}{m:sS3 → Nat}
private theorem wh33 (h:Rep j k u) (p:Rep j a x):Tr j (NF.Whole a) (fun i=>IsIntegral ℤ (x i)):=by
 have t:=mP3 Unit (fun _=>StationField) (fixed StationField) eP3 k _ u mE3 h
 have r:=mP3 _ (fun e:Sigma (fun _:Unit=>StationField)=>e.2.K) k.K _ a _ x t p
 have l:=Prog.tr_readProp _ (fun e:Sigma (fun v:Sigma (fun _:Unit=>StationField)=>v.2.K)=>IsIntegral ℤ e.2) _ _ r
 exact l
private theorem ag33 (h:Rep j k u)(l:Rep j n m)(w:Rep j a x)(z:Rep j b y):
 Tr j (a33 k n a b) (fun i=>Agrees (u i).K (m i) (x i) (y i)):=by
 have e:=mP3 _ (fun _:Unit=>StationField) _ _ _ _ _ mE3 h
 have d:=mP3 _ (fun _=>Nat) _ _ _ _ _ e l
 have f:=mP3 _ (fun s=>s.1.2.K) _ _ _ _ _ d w
 have g:=mP3 _ (fun s=>s.1.1.2.K) _ _ _ _ _ f z
 exact Prog.tr_readProp _ (fun s=>Agrees s.1.1.1.2.K s.1.1.2 s.1.2 s.2) _ _ g
private theorem dnRep {p:IPred (fixed Nat.Primes)}{q:sS3→Nat.Primes→Prop}
 {i:ISub p}{z:∀ j,Subtype (q j)}{v:Hy Real}{w:sS3→Real}
 (h:Rep j n m)(l:Rep j v w)(d:Rep j p q)(e:Rep j i z):
 Rep j (dn33 n v (ival i)) (fun t=>(z t).1.val ^ ⌈w t*m t/Real.log (z t).1.val⌉₊):=by
 have r:=rep_ival (rep_std j Nat.Primes) d e
 have a:=Lift.rep_map (fun x:Nat.Primes=>x.val) r
 have b:=Lift.rep_map Real.log (Lift.rep_map (fun i:Nat=>(i:Real)) a)
 exact Lift.rep_map₂ (· ^ ·) a (P743Read.mapRep₃ (fun (n:ℕ) (l x:ℝ)=>⌈x*n/l⌉₊) h b l)
private theorem dgRep (h:Rep j k u):Rep j k.dg (fun i=>(Module.finrank ℚ (u i).K:ℝ)):=
 Lift.rep_map (fun z:StationField=>(Module.finrank ℚ z.K:ℝ)) h
private theorem un33 {p:Panel}{s:sS3→Surface}{x:p.hue}{y:∀ i,(s i).R}
 (h:Rep j p s)(l:Rep j x y):Tr j (p.unit x) (fun i=>IsUnit (y i)):=by
 have e:=mP3 _ (fun _:Unit=>Surface) _ _ _ _ _ mE3 h
 exact Prog.tr_readProp _ (fun s=>IsUnit s.2) _ _ (mP3 _ (fun t=>t.2.R) _ _ _ _ _ e l)
private theorem one33 {p:Panel}{s:sS3→Surface}(h:Rep j p s):
 Rep j (1:p.hue) (fun i=>(1:(s i).R)):=by
 have e:=mP3 _ (fun _:Unit=>Surface) _ _ _ _ _ mE3 h
 exact rP3 _ (fun t=>t.2.R) (fun _=>1) _ _ _ _ e
end
private theorem get33 (k:NF)(w:k.kits)(p:IPred (fixed Nat.Primes))(n b:Hy Nat)(v:Hy Real)
 (bd:∀ i:ISub p,(hcard (ISub p))*(k.dg*hlog (dn33 n v (ival i)))≤(2:Hy Real)^b*std (Real.log 2))
 (far:∀ i:ISub p,2*(8*b)+4≤HPrime.nat (ival i))(fin:HFinite (ISub p)):
 ∃ r:Panel,∃ f:NSA.Arr r.hue (NSA.Arr (ISub p) k.K),r.d=8*b ∧ r.vivid ∧
 (∀ a:Hy Nat,0<a → a<r.m → r.unit (r.nat a)) ∧
 (∀ a i,NF.Whole (f a i)) ∧
 (∀ a i,NF.home (f a i)≤hlog k.dg+k.kitCost w+hlog (dn33 n v (ival i))) ∧
 (∀ i,a33 k (dn33 n v (ival i)) (f 1 i) 1) ∧
 (∀ a d i,a33 k (dn33 n v (ival i)) (f (a+d) i) (f a i+f d i)) ∧
 (∀ a d i,a33 k (dn33 n v (ival i)) (f (a*d) i) (f a i*f d i)) ∧
 (∀ x:k.K,NF.Whole x → ∃ a,∀ i,a33 k (dn33 n v (ival i)) x (f a i)):=by
 obtain ⟨j,K,h⟩:=exists_rep_hy k
 obtain ⟨r,W,c⟩:=(NF.rep_kits h).exists_rep w
 obtain ⟨s,N,l⟩:=(rep_std r.stage Nat).exists_rep n
 obtain ⟨t,B,d⟩:=(rep_std s.stage Nat).exists_rep b
 obtain ⟨a,V,e⟩:=(rep_std t.stage Real).exists_rep v
 obtain ⟨z,P,g⟩:=(rep_arr (rep_std a.stage Nat.Primes) (rep_std a.stage Prop)).exists_rep p
 have h:=((((h.reidx r).reidx s).reidx t).reidx a).reidx z
 have c:=(((c.reidx s).reidx t).reidx a).reidx z
 have l:=((l.reidx t).reidx a).reidx z
 have d:=(d.reidx a).reidx z
 have e:=e.reidx z
 have H:=rep_isubtype (rep_std z.stage Nat.Primes) g
 have F:=(rep_finite H).mp fin.out
 have y:=Lift.rep_map₂ (· * ·) (Lift.rep_map₂ (· ^ ·) (rep_std z.stage (2:Real)) d) (rep_std z.stage (Real.log 2))
 have o:=Lift.rep_map₂ (· * ·) (rep_std z.stage (8:Nat)) d
 have f:=Lift.rep_map₂ (· + ·) (Lift.rep_map₂ (· * ·) (rep_std z.stage (2:Nat)) o) (rep_std z.stage (4:Nat))
 let M (i:sS3)(x:Subtype (P i)):=x.1.val ^ ⌈V (z i)*N (t (a (z i)))/Real.log x.1.val⌉₊
 let R:=fun i=>K (r (s (t (a (z i)))))
 let b':=fun i=>B (a (z i))
 have L:=(tr_all _ _ _ (fun i x=>2*(8*b' i)+4≤x.1.val) H
  (fun _ u _ m=>truth32 (Lift.rep_map₂ (· ≤ ·) (f.reidx u)
   (Lift.rep_map (fun x:Nat.Primes=>x.val) (rep_ival (rep_std _ Nat.Primes) (g.reidx u) m))))).mp far
 have A:=Lift.rep_map (fun i:Nat=>(i:Real)) (rep_hcard H)
 have D:=dgRep h
 have T:=(tr_all _ _ _ (fun i x=>Nat.card (Subtype (P i))*(Module.finrank ℚ (R i).K*Real.log (M i x))≤
   (2:Real)^b' i*Real.log 2) H (fun _ u _ m=>truth32 (Lift.rep_map₂ (· ≤ ·)
    (Lift.rep_map₂ (· * ·) (A.reidx u) (Lift.rep_map₂ (· * ·) (D.reidx u)
     (Lift.rep_map Real.log (Lift.rep_map (fun j:Nat=>(j:Real)) (dnRep (l.reidx u) (e.reidx u) (g.reidx u) m))))) (y.reidx u)))).mp bd
 obtain ⟨u,_,Q⟩:=NSA.reindex_of_eventually (F.and (L.and T))
 have Y:=fun i:sS3=>
  letI:= (Q i).1
  window (R (u i)).K (W (s (t (a (z (u i)))))) (N:=M (u i)) (k:=b' (u i))
   (fun q=>pow_pos q.1.property.pos _) (Q i).2.2 fun x a ha lt=>
    Nat.Coprime.pow_right _ (x.1.property.coprime_iff_not_dvd.mpr
     (Nat.not_dvd_of_pos_of_lt ha (lt.trans_le ((Q i).2.1 x)))).symm
 obtain ⟨q,hq⟩:=(rep_std u.stage Surface).exists_represented (fun i=>(Y i).choose)
 have C:=repHueAt q hq
 have H:=H.reidx u
 have h:=h.reidx u
 have l:=l.reidx u
 have g:=g.reidx u
 have e:=e.reidx u
 have K:=NF.rep_K h
 have A:=rep_arr H K
 obtain ⟨f,hf⟩:=(rep_arr C A).exists_represented (fun i=>(Y i).choose_spec.choose)
 have E:=fun i=>(Y i).choose_spec.choose_spec
 have hd:=repPanelD q hq
 have b1:=fun i=>(E i).2.2.2
 have b2:=fun i=>(b1 i).2.2
 have U:=Lift.rep_map₂ (· + ·) (Lift.rep_map Real.log (D.reidx u)) (NF.rep_kitCost h (c.reidx u))
 have main (x y:hue q)(i:ISub p):NF.Whole (f x i) ∧
   NF.home (f x i)≤hlog k.dg+k.kitCost w+hlog (dn33 n v (ival i)) ∧
   a33 k (dn33 n v (ival i)) (f 1 i) 1 ∧
   a33 k (dn33 n v (ival i)) (f (x+y) i) (f x i+f y i) ∧
   a33 k (dn33 n v (ival i)) (f (x*y) i) (f x i*f y i):=by
  obtain ⟨r,X,hx⟩:=C.exists_rep x
  obtain ⟨s,Yx,hy⟩:=(C.reidx r).exists_rep y
  obtain ⟨t,I,hi⟩:=((H.reidx r).reidx s).exists_rep i
  let G:=fun j=>r (s (t j))
  have hh:=((h.reidx r).reidx s).reidx t
  have hp:=((hq.reidx r).reidx s).reidx t
  have hb:=((H.reidx r).reidx s).reidx t
  have D:=dnRep (((l.reidx r).reidx s).reidx t) (((e.reidx r).reidx s).reidx t)
   (((g.reidx r).reidx s).reidx t) hi
  have qh:=repHueAt q hp
  have F:=((hf.reidx r).reidx s).reidx t
  have hx:=(hx.reidx s).reidx t
  have hy:=hy.reidx t
  have V:=NF.rep_K hh
  have ev {a:hue q}{w:∀ j,((Y (G j)).choose).R}(m:Rep t.stage a w):=
   rep_ieval hb V (rep_ieval qh (rep_arr hb V) F m) hi
  have X1:=ev hx
  have Y1:=ev hy
  have m:=Lift.rep_map₂ (· + ·) (((U.reidx r).reidx s).reidx t)
   (Lift.rep_map Real.log (Lift.rep_map (fun i:Nat=>(i:Real)) D))
  exact ⟨(wh33 hh X1).mpr (.of_forall fun j=>(b1 (G j)).1 _ _),
   (truth32 (Lift.rep_map₂ (· ≤ ·) (NF.rep_home hh X1) m)).mpr (.of_forall fun j=>(b1 (G j)).2.1 _ _),
   (ag33 hh D (ev (one33 hp)) (NF.rep_fieldOne hh)).mpr (.of_forall fun j=>(b2 (G j)).1 _),
   (ag33 hh D (ev (repHueAdd33 q hp hx hy)) (NF.rep_fieldAdd hh X1 Y1)).mpr
    (.of_forall fun j=>(b2 (G j)).2.1 _ _ _),
   (ag33 hh D (ev (repHueMul33 q hp hx hy)) (NF.rep_fieldMul hh X1 Y1)).mpr
    (.of_forall fun j=>(b2 (G j)).2.2.1 _ _ _)⟩
 refine ⟨q,f,(hd.eq_iff (o.reidx u)).mpr (.of_forall fun i=>(E i).1),
  (repVividAt q hq).mpr (.of_forall fun i=>(E i).2.1),?_,
  fun a i=>(main a a i).1,fun a i=>(main a a i).2.1,fun i=>(main 1 1 i).2.2.1,
  fun a b i=>(main a b i).2.2.2.1,fun a b i=>(main a b i).2.2.2.2,?_⟩
 ·intro a ha ht
  obtain ⟨r,X,hx⟩:=(rep_std u.stage Nat).exists_rep a
  have d:=Lift.rep_map₂ (· + ·) (Lift.rep_map₂ (· * ·) (rep_std u.stage (2:Nat)) hd) (rep_std u.stage (4:Nat))
  have i:=(truth32 (Lift.rep_map₂ (· < ·) (rep_std r.stage (0:Nat)) hx)).mp ha
  have j:=(truth32 (Lift.rep_map₂ (· < ·) hx (d.reidx r))).mp ht
  exact (un33 (hq.reidx r) (repNumeralAt q (hq.reidx r) hx)).mpr
   ((i.and j).mono fun i l=>(E (r i)).2.2.1 _ l.1 l.2)
 ·intro x hx
  obtain ⟨r,X,hx'⟩:=K.exists_rep x
  obtain ⟨s,_,V⟩:=NSA.reindex_of_eventually ((wh33 (h.reidx r) hx').mp hx)
  have D:=fun i=>(b2 (r (s i))).2.2.2 _ (V i)
  obtain ⟨a,ha⟩:=((C.reidx r).reidx s).exists_represented (fun i=>(D i).choose)
  have m:=rep_ieval ((C.reidx r).reidx s) ((A.reidx r).reidx s) ((hf.reidx r).reidx s) ha
  refine ⟨a,fun i=>?_⟩
  obtain ⟨t,I,hi⟩:=((H.reidx r).reidx s).exists_rep i
  have d:=dnRep (((l.reidx r).reidx s).reidx t) (((e.reidx r).reidx s).reidx t)
   (((g.reidx r).reidx s).reidx t) hi
  have hh:=((h.reidx r).reidx s).reidx t
  have o:=rep_ieval (((H.reidx r).reidx s).reidx t) (NF.rep_K hh) (m.reidx t) hi
  exact (ag33 hh d ((hx'.reidx s).reidx t) o).mpr (.of_forall fun i=>(D (t i)).choose_spec _)
end SQ.Sampling.Panel
end
section
namespace SQ.Setup
open Growth NSA NSA.Transfer Tally HX HX.Obj Square Square.Curve
open scoped Classical
variable {z:Station} (k:Setup z)
set_option synthInstance.maxSize 2048 in
def depth (p:HPrime):(NSA.fixed Nat):=z.step p k.J.v
set_option synthInstance.maxSize 2048 in
def modulus (p:HPrime):(NSA.fixed Nat):=p.nat ^ k.depth p
private theorem powPos33 {x:Hy Nat} (p:0 < x) (n:Hy Nat):0 < x ^ n:=by
 obtain ⟨j,s,u,h,k⟩:= pair_rep_hy x n
 have z:=rep_std j (0:Nat)
 have a:=(Sampling.Panel.truth32 (Lift.rep_map₂ (· < ·) z h)).mp p
 exact (Sampling.Panel.truth32 (Lift.rep_map₂ (· < ·) z (Lift.rep_map₂ (· ^ ·) h k))).mpr
  (a.mono fun _ e=>pow_pos e _)
private theorem logPow33 (x:Hy Real) (n:Hy Nat) :
  hlog (x^n)=(n:Hy Real) * hlog x:=by
 obtain ⟨j,s,u,h,k⟩:= pair_rep_hy x n
 have a:=Lift.rep_map Real.log (Lift.rep_map₂ (· ^ ·) h k)
 have b:=Lift.rep_map₂ (· * ·) (Lift.rep_map (fun i:Nat=>(i:Real)) k) (Lift.rep_map Real.log h)
 exact (a.eq_iff b).mpr (Filter.Eventually.of_forall fun _=>Real.log_pow _ _)
private theorem credit33 {x y:Hy Real} {v:Hy Real} {g:Scale}
  (u:Growth.AlmostEq v x y) (y':g.Mod y):g.Mod x:=by
 have p:Growth.Much v (x-y) 1:=u
 have q:g.Mod (x-y):=Growth.Grow.of_abs_le p.abs_lt.le
 simpa only [sub_add_cancel] using q.add y'
set_option synthInstance.maxSize 2048 in
theorem depth_lower (p:HPrime):k.J.v≤z.fare p (k.depth p) :=
 (z.fare_step p _).1
set_option synthInstance.maxSize 2048 in
theorem depth_mod {p:HPrime} (hp:z.Has p):k.J.Mod (z.fare p (k.depth p)):=by
 unfold depth
 have u:=z.step_sharp hp (show 0≤k.J.v from zero_le_two.trans k.J.two_le)
 exact credit33 u (Scale.le_def.mp le_rfl)
set_option synthInstance.maxSize 2048 in
def agrees (p:HPrime) (a b:z.k.K):Prop :=
 Prog.readProp _ (fun s:(Sigma (fun s:(Sigma (fun s:(Sigma (fun _:(Sigma (fun _:Unit=>StationField))=>Nat))=>s.1.2.K))=>s.1.1.2.K))=>Agrees s.1.1.1.2.K s.1.1.2 s.1.2 s.2) (pP3 _ (fun s:(Sigma (fun s:(Sigma (fun _:(Sigma (fun _:Unit=>StationField))=>Nat))=>s.1.2.K))=>s.1.1.2.K) (z.k.K) (pP3 _ (fun s:(Sigma (fun _:(Sigma (fun _:Unit=>StationField))=>Nat))=>s.1.2.K) (z.k.K) (pP3 _ (fun _:(Sigma (fun _:Unit=>StationField))=>Nat) (fixed (Nat)) (pP3 _ (fun _:Unit=>StationField) (fixed (StationField)) eP3 (z.k)) (k.modulus p)) (a)) (b))
set_option synthInstance.maxSize 2048 in
abbrev Idx:=ISub (HFinset.pred k.remote)
set_option synthInstance.maxSize 2048 in
instance:k.R.Small k.Idx:=Scale.light_small _ _
set_option synthInstance.maxSize 2048 in
instance:HFinite k.Idx:=k.R.small_hFinite _
set_option synthInstance.maxSize 2048 in
abbrev dialN (i:k.Idx):=k.modulus (ival i)
set_option synthInstance.maxSize 2048 in
theorem modulus_log (p:HPrime):hlog (k.modulus p) / z.n=z.fare p (k.depth p):=by
 unfold modulus Params.fare
 rw [hintCast_hnatCast,hnatCast_hpow,logPow33]
 rfl
open Sampling
set_option synthInstance.maxSize 2048 in
theorem idx_card:(hcard k.Idx:(NSA.fixed Real))≤k.R.v^2 + 1:=by
 rw [show hcard k.Idx=HFinset.card k.remote by
  exact HFinset.hcard_sub k.remote]
 exact k.remote_card
set_option synthInstance.maxSize 2048 in
private theorem aux {n d r:ℝ} (a:1≤n) (b:1≤d) (c:1≤r) :
  ∃ k:ℕ,(0:ℝ)≤k ∧
   (k:ℝ)≤(Real.log n + Real.log d + 5*Real.log r) / Real.log 2 + 1 ∧
   n*d*r^5≤2^k:=by
 have hn:0 < n:=by linarith
 have hd:0 < d:=by linarith
 have hr:0 < r:=by linarith
 have t:=Real.log_pos (by norm_num:(1:ℝ)<2)
 refine ⟨_,Nat.cast_nonneg _,(Nat.ceil_lt_add_one ?_).le, ?_⟩
 ·have:=Real.log_nonneg a
  have:=Real.log_nonneg b
  have:=Real.log_nonneg c
  positivity
 ·rw [← Real.log_le_log_iff (by positivity) (by positivity),
   Real.log_mul (by positivity) (by positivity),
   Real.log_mul hn.ne' hd.ne',Real.log_pow,Real.log_pow, ← div_le_iff₀ t]
  push_cast
  exact Nat.le_ceil _
private theorem budget33 {n d r:Hy Real} (hn:1≤n) (hd:1≤d) (hr:1≤r) :
  ∃ k:Hy Nat,0≤(k:Hy Real) ∧
   (k:Hy Real)≤(hlog n + hlog d + 5*hlog r) / std (Real.log 2) + 1 ∧
   n*d*r^5≤(2:Hy Real)^k:=by
 obtain ⟨j,a,b,p,q⟩:= pair_rep_hy n d
 obtain ⟨e,t,m⟩:= (rep_std j Real).exists_rep r
 have h:=p.reidx e
 have l:=q.reidx e
 have u:=rep_std e.stage (1:Real)
 have g:=Lift.rep_map₂ (· + ·) (Lift.rep_map Real.log h) (Lift.rep_map Real.log l)
 have f:=Lift.rep_map₂ (· * ·) (rep_std e.stage (5:Real)) (Lift.rep_map Real.log m)
 have v:=Lift.rep_map₂ (· + ·) (Lift.rep_map₂ (· / ·) (Lift.rep_map₂ (· + ·) g f)
  (rep_std e.stage (Real.log 2))) u
 have w:=Lift.rep_map₂ (· * ·) (Lift.rep_map₂ (· * ·) h l) (Lift.rep_map (fun x:Real=>x^5) m)
 have ha:=(Sampling.Panel.truth32 (Lift.rep_map₂ (· ≤ ·) u h)).mp hn
 have hb:=(Sampling.Panel.truth32 (Lift.rep_map₂ (· ≤ ·) u l)).mp hd
 have hc:=(Sampling.Panel.truth32 (Lift.rep_map₂ (· ≤ ·) u m)).mp hr
 let k (i:sS3):=if H:1≤a (e i)∧1≤b (e i)∧1≤t i then
  (aux H.1 H.2.1 H.2.2).choose else 0
 obtain ⟨y,hy⟩:= (rep_std e.stage Nat).exists_represented k
 have c:=Lift.rep_map (fun z:Nat=>(z:Real)) hy
 have z:=Lift.rep_map₂ (· ^ ·) (rep_std e.stage (2:Real)) hy
 refine ⟨y,(tr_and _ _ _ _ (Sampling.Panel.truth32 (Lift.rep_map₂ (· ≤ ·) (rep_std e.stage (0:Real)) c))
  (tr_and _ _ _ _ (Sampling.Panel.truth32 (Lift.rep_map₂ (· ≤ ·) c v))
   (Sampling.Panel.truth32 (Lift.rep_map₂ (· ≤ ·) w z)))).mpr ?_⟩
 filter_upwards [ha,hb,hc] with i a' b' c'
 dsimp only [k]
 rw [dif_pos (And.intro a' (And.intro b' c'))]
 exact (aux a' b' c').choose_spec
private theorem far33 {s v:Scale} (p:s < v) {x:Hy Real} (h:s.Mod x):x≤v.v:=by
 by_contra! e
 apply (Scale.lt_def.mp p)
 exact mod31 h (zero_le_two.trans v.two_le) e.le
private theorem allow33 {r n d a L u B:Hy Real} (hr:2≤r)
  (hn:0 < n) (hd:1≤d) (hp:0≤a) (hu:a≤r^2+1)
  (hb:n*d*r^5≤B) (ht:0 < L) (he:u/n≤r*L) :
  a*(d*u)≤B*L:=by
 have p:=zero_le_two.trans hr
 have f:=zero_le_one.trans hd
 have g:a≤r^4:=by nlinarith only [hr,hu,sq_nonneg (r^2-2),sq_nonneg (r-2)]
 calc
  _≤a*(d*(r*L*n)):=mul_le_mul_of_nonneg_left
   (mul_le_mul_of_nonneg_left ((div_le_iff₀ hn).mp he) f) hp
  _≤r^4*(d*(r*L*n)):=mul_le_mul_of_nonneg_right g
   (mul_nonneg f (mul_nonneg (mul_nonneg p ht.le) hn.le))
  _=n*d*r^5*L:=by ring
  _≤B*L:=mul_le_mul_of_nonneg_right hb ht.le
private theorem scalar33 {u r h s G j:Scale} {n t a b x:Hy Real}
  (p:0 < n) (q:1≤t) (v:Growth.Much s.v (t^4) n) (gu:u < r)
  (gr:r < h) (gh:h < G) (gs:G≤s) (ma:u.Mod a) (mb:j.Mod (b/n))
  (z:0≤x) (e:x≤a + b):j.Mod (x/n):=by
 have k:Growth.Much s.v 1 n:=Growth.Grow.trans_much
  (Growth.Grow.of_abs_le (by rw [abs_one]; exact (one_le_pow₀ q).trans (le_abs_self _))) v
 have w:=div32 k (ma.mono (((gu.trans gr).trans gh).le.trans gs))
 have c:j.Mod (a/n):=Growth.Grow.of_abs_le w.abs_lt.le
 refine mod31 (c.add mb) (div_nonneg z p.le) ?_
 rw [← add_div]
 exact div_le_div_of_nonneg_right e p.le
set_option synthInstance.maxSize 2048 in
private theorem budget :
  ∃ b:(NSA.fixed Nat),k.g.Mod b∧z.n * z.k.dg * k.R.v^5≤(2:(NSA.fixed Real))^b:=by
 have d:1≤z.k.dg:=NF.dg_ge _
 have r:1≤k.R.v:=one_le_two.trans k.R.two_le
 have n:(1:(NSA.fixed Real))≤z.n:=by
  have v:=OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much.abs_lt z.bounds.1
  have w:=OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much.abs_lt z.bounds.2
  rw [abs_one,abs_of_nonneg (trop_hnatCast _)] at v
  rw [abs_pow,abs_of_nonneg (trop_hnatCast _),abs_of_nonneg (trop_hnatCast _)] at w
  exact (one_le_pow₀ v.le).trans w.le
 have: ∃ b:(NSA.fixed Nat),
   0≤(b:(NSA.fixed Real)) ∧
   (b:(NSA.fixed Real))≤(hlog z.n + hlog z.k.dg + 5*hlog k.R.v) / std (Real.log 2) + 1 ∧
   z.n * z.k.dg * k.R.v^5≤(2:(NSA.fixed Real))^b:=by
  exact budget33 n d r
 obtain ⟨b,h,g,m⟩:= this
 have c:k.g.Mod 5:=by simpa only [std_ofNat] using k.g.mod_std 5
 have d:k.g.Mod (std (Real.log 2))⁻¹:=by
  rw [← std_inv]
  exact k.g.mod_std _
 have u:=(((k.logn.add k.logdg).add (c.mul k.logR)).mul d).add k.g.mod_one
 rw [div_eq_mul_inv] at g
 obtain ⟨j,hj⟩:= Scale.mod_iff.mp u
 exact ⟨b,Scale.mod_iff.mpr ⟨j,(abs_of_nonneg h).le.trans
  (g.trans ((le_abs_self _).trans hj))⟩,m⟩
set_option synthInstance.maxSize 2048 in
private theorem fill (b:(NSA.fixed Nat)) (small:k.g.Mod b)
  (big:z.n * z.k.dg * k.R.v^5≤(2:(NSA.fixed Real))^b) :
  ∃ p:SQ.Sampling.Panel, ∃ f:NSA.Arr p.hue (NSA.Arr k.Idx z.k.K),p.d=8*b ∧
   p.vivid ∧
   (∀ a:(NSA.fixed Nat),0 < a → a < p.m → p.unit (p.nat a)) ∧
   (∀ a i,NF.Whole (f a i)) ∧
   (∀ a i,NF.home (f a i)≤hlog z.k.dg + z.k.kitCost z.kit + hlog (k.dialN i)) ∧
   (∀ i,k.agrees (ival i) (f 1 i) 1) ∧
   (∀ a d i,k.agrees (ival i) (f (a+d) i) (f a i + f d i)) ∧
   (∀ a d i,k.agrees (ival i) (f (a*d) i) (f a i * f d i)) ∧
   (∀ x:z.k.K,NF.Whole x → ∃ a, ∀ i,k.agrees (ival i) x (f a i)):=by
 have pos: ∀ i,0 < k.dialN i:=by
  exact fun i=>powPos33 (HPrime.nat_pos (ival i)) _
 have remote (i:k.Idx):k.Remote (ival i):=mem_remote.mp (HFinset.mem_pred.mp (ival_mem i))
 have bound: ∀ i,(hcard k.Idx) * (z.k.dg * hlog (k.dialN i)) ≤
   (2:(NSA.fixed Real))^b * std (Real.log 2):=by
  intro i
  unfold dialN
  have nn:0≤(hcard k.Idx:(NSA.fixed Real)):=trop_hnatCast _
  have lt:0 < (std (Real.log 2):(NSA.fixed Real)) :=
   std_lt.mpr (Real.log_pos (by norm_num:(1:ℝ)<2))
  refine allow33 k.R.two_le z.on_n.1 (NF.dg_ge _) nn k.idx_card big lt ?_
  rw [k.modulus_log]
  apply (div_le_iff₀ lt).mp
  rw [div_eq_mul_inv]
  have d:k.J.Mod (std (Real.log 2))⁻¹:=by
   rw [← std_inv]
   exact k.J.mod_std _
  exact far33 k.gaps_J.2.2.2.1 ((k.depth_mod (remote i).has).mul d)
 have far: ∀ i:k.Idx,2*(8*b)+4≤HPrime.nat (ival i):=by
  intro i
  have h:2*(8*(b:(NSA.fixed Real)))+4≤HPrime.num (ival i):=by
   have a:k.g.Mod 2:=by simpa only [std_ofNat] using k.g.mod_std 2
   have c:k.g.Mod 8:=by simpa only [std_ofNat] using k.g.mod_std 8
   have d:k.g.Mod 4:=by simpa only [std_ofNat] using k.g.mod_std 4
   have j:=(k.gaps_g.2.2.1.trans k.gaps_g.2.2.2.1).trans k.gaps_R.2.2.1
   have e:=(far33 j (((a.mul (c.mul small)).add d).pow 2)).trans (remote i).1
   nlinarith only [e,HPrime.num_pos (ival i)]
  apply (hnatCast_le (α:=Real)).mp
  rw [hnatCast_add,hnatCast_mul,hnatCast_mul,hnatCast_ofNat,hnatCast_ofNat,hnatCast_ofNat]
  exact h
 have fin:HFinite k.Idx:=inferInstance
 exact SQ.Sampling.Panel.get33 z.k z.kit (HFinset.pred k.remote) z.n b k.J.v bound far fin
set_option synthInstance.maxSize 2048 in
structure Register where
 panel:SQ.Sampling.Panel
 lift:NSA.Arr panel.hue (NSA.Arr k.Idx z.k.K)
 small:k.g.Mod panel.d
 vivid:panel.vivid
 clean (a:(NSA.fixed Nat)):0 < a → a < panel.m → panel.unit (panel.nat a)
 whole (a i):NF.Whole (lift a i)
 height (a i):k.J.Mod (NF.home (lift a i) / z.n)
 one (i):k.agrees (ival i) (lift 1 i) 1
 add (a d i):k.agrees (ival i) (lift (a+d) i) (lift a i + lift d i)
 mul (a d i):k.agrees (ival i) (lift (a*d) i) (lift a i * lift d i)
 capture (x:z.k.K):NF.Whole x → ∃ a, ∀ i,k.agrees (ival i) x (lift a i)
set_option synthInstance.maxSize 2048 in
theorem registered:Nonempty k.Register:=by
 obtain ⟨b,sm,big⟩:= budget k
 obtain ⟨p,f,len,v,c,w,h,o,a,m,t⟩:= fill k b sm big
 refine ⟨p,f,?_,v,c,w,?_,o,a,m,t⟩
 ·have e:(p.d:(NSA.fixed Real))=8*b:=by rw [len,hnatCast_mul,hnatCast_ofNat]
  rw [e]
  have h8:k.g.Mod 8:=by
   have h:=k.g.mod_std 8
   simpa only [std_ofNat] using h
  exact h8.mul sm
 ·intro x i
  have r:k.Remote (ival i):=mem_remote.mp (HFinset.mem_pred.mp (ival_mem i))
  unfold dialN at h
  have y:=OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much.abs_lt z.bounds.1
  rw [abs_one,abs_of_nonneg (trop_hnatCast _)] at y
  have a:z.u < z.r:=lt_of_not_ge fun e=>z.gaps.2.1 (z.gaps.2.2.2.1.mono e)
  have l:=(k.gaps_g.2.2.1.trans k.gaps_g.2.2.2.1).trans k.gaps_g.2.2.2.2
  have b:=k.depth_mod r.has
  rw [← k.modulus_log] at b
  exact scalar33 z.on_n.1 y.le z.bounds.2 a z.gaps.2.2.2.2.1 z.gaps.2.2.2.2.2
   z.sharp_ge ((k.logdg.mono l.le).add z.fits.kit) b (Params.home_nonneg _) (h x i)
set_option synthInstance.maxSize 2048 in
def reg:k.Register:=Classical.choice k.registered
end SQ.Setup
end
-- Unit OAI.NumberTheory.RankCircuits.SQ.Sampling.Walk
section
namespace SQ.Sampling
namespace Panel
open NSA Growth NSA.Transfer
variable (p:Panel) (G:Scale)
set_option synthInstance.maxSize 2048 in
def steps (G:Scale):(NSA.fixed Nat):=Prog.read _ (fun _:(Sigma (fun _:Unit=>Real))=>Nat) (fun s:(Sigma (fun _:Unit=>Real)) => ⌈s.2^2⌉₊+1) (pP3 _ (fun _:Unit=>Real) (fixed (Real)) eP3 (G.v)) (fixed Nat) (by
  obtain ⟨r0,y0,h0⟩:= (rep_std sG3.first (Real)).exists_rep (G.v)
  have u1:=mP3 _ (fun _:Unit=>Real) (fixed (Real)) eP3 (G.v) _ y0 mE3 h0
  exact Prog.fits _ _ _ _ _ _ u1 (rep_std r0.stage (Nat)))
variable (n:(NSA.fixed Nat))
set_option synthInstance.maxSize 2048 in
abbrev Walk:=NSA.Arr (HFin p.d) (HFin (n+2))
set_option synthInstance.maxSize 2048 in
instance:HFinite (p.Walk n):=by unfold Walk; infer_instance
private theorem repWalk {j:sG3} {s:sS3 → Surface}
  {t:sS3 → Nat} (hp:Rep j p s) (hn:Rep j n t) :
  Rep j (p.Walk n) (fun i=>Fin (s i).colors.length → Fin (t i + 2)) :=
 repArrAt (repPanelFin p hp) (repFinAt (repNatAddAt hn (rep_std j (2:Nat))))
set_option synthInstance.maxSize 2048 in
instance:Nonempty (p.Walk n):=by
 obtain ⟨r,s,hp⟩:= (rep_std sG3.first Surface).exists_rep p
 obtain ⟨q,t,hn⟩:= (rep_std r.stage Nat).exists_rep n
 obtain ⟨f,_⟩:= (repWalk p n (hp.reidx q) hn).exists_represented
  (fun _ _=>⟨0,by omega⟩)
 exact ⟨f⟩
set_option synthInstance.maxSize 2048 in
def paint:NSA.Arr (p.Walk n) p.hue :=
 Prog.read _ (fun s:(Sigma (fun _:(Sigma (fun _:Unit=>Surface))=>Nat))=>(Fin s.1.2.colors.length → Fin (s.2 + 2)) → s.1.2.R) (fun s:(Sigma (fun _:(Sigma (fun _:Unit=>Surface))=>Nat))=>fun e => ∏ i:Fin s.1.2.colors.length,(s.1.2.colors[i.val]:s.1.2.R) ^ (e i).val) (pP3 _ (fun _:(Sigma (fun _:Unit=>Surface))=>Nat) (fixed (Nat)) (pP3 _ (fun _:Unit=>Surface) (fixed (Surface)) eP3 (p)) (n)) (Arr (p.Walk n) p.hue) (by
  obtain ⟨r0,y0,h0⟩:= (rep_std sG3.first (Surface)).exists_rep (p)
  have u1:=mP3 _ (fun _:Unit=>Surface) (fixed (Surface)) eP3 (p) _ y0 mE3 h0
  obtain ⟨r1,y1,h1⟩:= (rep_std r0.stage (Nat)).exists_rep (n)
  have u2:=mP3 _ (fun _:(Sigma (fun _:Unit=>Surface))=>Nat) (fixed (Nat)) _ (n) _ y1 (u1.reidx r1) h1
  exact Prog.fits _ _ _ _ _ _ u2 (repArrAt (repWalk p n (h0.reidx r1) h1) (repHueAt p (h0.reidx r1))))
private theorem repPaintAt {j:sG3} {s:sS3 → Surface}
  {t:sS3 → Nat} (hp:Rep j p s) (hn:Rep j n t) :
  Rep j (p.paint n) (fun i (e:Fin (s i).colors.length → Fin (t i+2)) =>
   ∏ a:Fin (s i).colors.length,((s i).colors[a.val]:(s i).R) ^ (e a).val):=by
 have u1:=mP3 _ (fun _:Unit=>Surface) (fixed (Surface)) eP3 (p) _ _ mE3 hp
 have u2:=mP3 _ (fun _:(Sigma (fun _:Unit=>Surface))=>Nat) (fixed (Nat)) _ (n) _ _ u1 hn
 exact rP3 _ (fun s:(Sigma (fun _:(Sigma (fun _:Unit=>Surface))=>Nat))=>(Fin s.1.2.colors.length → Fin (s.2 + 2)) → s.1.2.R) (fun s:(Sigma (fun _:(Sigma (fun _:Unit=>Surface))=>Nat))=>fun e => ∏ i:Fin s.1.2.colors.length,(s.1.2.colors[i.val]:s.1.2.R) ^ (e i).val) _ _ _ _ u2
private theorem repUnitAt {j:sG3} {s:sS3 → Surface}
  {x:p.hue} {t: ∀ i,(s i).R} (hp:Rep j p s) (hx:Rep j x t) :
  Tr j (p.unit x) (fun i=>IsUnit (t i)):=by
 have u1:=mP3 _ (fun _:Unit=>Surface) (fixed (Surface)) eP3 (p) _ _ mE3 hp
 have u2:=mP3 _ (fun s:(Sigma (fun _:Unit=>Surface))=>s.2.R) (p.hue) _ (x) _ _ u1 hx
 exact Prog.tr_readProp _ (fun s:(Sigma (fun s:(Sigma (fun _:Unit=>Surface))=>s.2.R))=>IsUnit s.2) _ _ u2
set_option synthInstance.maxSize 2048 in
theorem paint_unit (e):p.unit (p.paint n e):=by
 obtain ⟨r,s,hp⟩:= (rep_std sG3.first Surface).exists_rep p
 obtain ⟨q,t,hn⟩:= (rep_std r.stage Nat).exists_rep n
 obtain ⟨z,u,he⟩:= (repWalk p n (hp.reidx q) hn).exists_rep e
 have h:=(hp.reidx q).reidx z
 have g:=hn.reidx z
 have a:=repEvalAt (repWalk p n h g) (repHueAt p h) (repPaintAt p n h g) he
 refine (repUnitAt p h a).mpr (Filter.Eventually.of_forall ?_)
 intro i
 exact Finset.prod_induction _ IsUnit (fun _ _=>IsUnit.mul) isUnit_one
  (fun _ _=>(Units.isUnit _).pow _)
set_option synthInstance.maxSize 2048 in
def single:NSA.Arr (HFin p.d) (p.Walk n) :=
 Prog.read _ (fun s:(Sigma (fun _:(Sigma (fun _:Unit=>Surface))=>Nat))=>Fin s.1.2.colors.length → Fin s.1.2.colors.length → Fin (s.2 + 2)) (fun _:(Sigma (fun _:(Sigma (fun _:Unit=>Surface))=>Nat))=>fun i j=>if j=i then ⟨1,by omega⟩ else ⟨0,by omega⟩) (pP3 _ (fun _:(Sigma (fun _:Unit=>Surface))=>Nat) (fixed (Nat)) (pP3 _ (fun _:Unit=>Surface) (fixed (Surface)) eP3 (p)) (n)) (Arr (HFin p.d) (p.Walk n)) (by
  obtain ⟨r0,y0,h0⟩:= (rep_std sG3.first (Surface)).exists_rep (p)
  have u1:=mP3 _ (fun _:Unit=>Surface) (fixed (Surface)) eP3 (p) _ y0 mE3 h0
  obtain ⟨r1,y1,h1⟩:= (rep_std r0.stage (Nat)).exists_rep (n)
  have u2:=mP3 _ (fun _:(Sigma (fun _:Unit=>Surface))=>Nat) (fixed (Nat)) _ (n) _ y1 (u1.reidx r1) h1
  exact Prog.fits _ _ _ _ _ _ u2 (repArrAt (repPanelFin p (h0.reidx r1)) (repWalk p n (h0.reidx r1) h1)))
private theorem repSingleAt {j:sG3} {s:sS3 → Surface}
  {t:sS3 → Nat} (hp:Rep j p s) (hn:Rep j n t) :
  Rep j (p.single n) (fun i (a b:Fin (s i).colors.length) =>
   if b=a then (⟨1,by omega⟩: Fin (t i+2)) else ⟨0,by omega⟩):=by
 have u1:=mP3 _ (fun _:Unit=>Surface) (fixed (Surface)) eP3 (p) _ _ mE3 hp
 have u2:=mP3 _ (fun _:(Sigma (fun _:Unit=>Surface))=>Nat) (fixed (Nat)) _ (n) _ _ u1 hn
 exact rP3 _ (fun s:(Sigma (fun _:(Sigma (fun _:Unit=>Surface))=>Nat))=>Fin s.1.2.colors.length → Fin s.1.2.colors.length → Fin (s.2 + 2)) (fun _:(Sigma (fun _:(Sigma (fun _:Unit=>Surface))=>Nat))=>fun i j=>if j=i then ⟨1,by omega⟩ else ⟨0,by omega⟩) _ _ _ _ u2
set_option synthInstance.maxSize 2048 in
theorem paint_single (i):p.paint n (p.single n i)=p.color i:=by
 obtain ⟨r,s,hp⟩:= (rep_std sG3.first Surface).exists_rep p
 obtain ⟨q,t,hn⟩:= (rep_std r.stage Nat).exists_rep n
 obtain ⟨z,u,hi⟩:= (repPanelFin p (hp.reidx q)).exists_rep i
 have h:=(hp.reidx q).reidx z
 have g:=hn.reidx z
 have v:=repEvalAt (repPanelFin p h) (repWalk p n h g) (repSingleAt p n h g) hi
 have a:=repEvalAt (repWalk p n h g) (repHueAt p h) (repPaintAt p n h g) v
 refine (a.eq_iff (repColorAt p h hi)).mpr (Filter.Eventually.of_forall ?_)
 intro j
 dsimp only
 rw [Finset.prod_eq_single (u j)]
 ·simp
 ·intro k _ hk; simp [hk]
 ·simp
private theorem bij33 {j:sG3} {A:Obj.{0}} {s:sS3 → Type}
  {f:Arr A A} {g: ∀ i,s i → s i} (ha:Rep j A s) (hf:Rep j f g)
  (h: ∀ i,Function.Bijective (g i)):Function.Bijective (fun x=>f x):=by
 constructor
 ·intro x y e
  obtain ⟨r,a,hx⟩:= ha.exists_rep x
  obtain ⟨z,b,hy⟩:= (ha.reidx r).exists_rep y
  have d:=(ha.reidx r).reidx z
  have u:=(hf.reidx r).reidx z
  have c:=hx.reidx z
  exact (c.eq_iff hy).mpr ((((repEvalAt d d u c).eq_iff (repEvalAt d d u hy)).mp e).mono
   fun i v=>(h (r (z i))).1 v)
 ·intro x
  obtain ⟨r,a,hx⟩:= ha.exists_rep x
  obtain ⟨y,hy⟩:= (ha.reidx r).exists_represented (fun i=>((h (r i)).2 (a i)).choose)
  exact ⟨y,((repEvalAt (ha.reidx r) (ha.reidx r) (hf.reidx r) hy).eq_iff hx).mpr
   (Filter.Eventually.of_forall fun i=>((h (r i)).2 (a i)).choose_spec)⟩
private theorem marchSmall33 (p:Surface) (n:Nat) (i:Fin p.colors.length) :
  ∃ f:(Fin p.colors.length → Fin (n+2)) → Fin p.colors.length → Fin (n+2),
   Function.Bijective f ∧ ∀ e,
   ((∏ j:Fin p.colors.length,(p.colors[j.val]:p.R)^(f e j).val) =
     (p.colors[i.val]:p.R) * ∏ j:Fin p.colors.length,(p.colors[j.val]:p.R)^(e j).val)
    ∧ (f e i).val=(e i).val + 1 ∨ (f e i).val=0∧(e i).val=n+1:=by
 let f:=Equiv.piCongrRight (fun j=>if j=i then Equiv.addRight (1:Fin (n+2)) else .refl _)
 refine ⟨f,f.bijective,fun e => ?_⟩
 have val:(f e i).val=((e i).val+1) % (n+2):=by
  simp [f,Fin.val_add]
 by_cases last:(e i).val=n+1
 ·right; exact ⟨by rw [val,last]; exact Nat.mod_self _,last⟩
 left
 have yes:(f e i).val=(e i).val+1:=by rw [val,Nat.mod_eq_of_lt]; omega
 refine ⟨?_,yes⟩
 rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
   ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),yes,pow_succ']
 rw [mul_assoc]
 congr 2
 refine Finset.prod_congr rfl (fun j h => ?_)
 simp [f,(Finset.mem_erase.mp h).1]
set_option synthInstance.maxSize 2048 in
theorem march (i:HFin p.d) :
  ∃ f:NSA.Arr (p.Walk n) (p.Walk n),Function.Bijective (fun x=>f x) ∧
   ∀ e:p.Walk n,
    let x:=hval (e i)
    let y:=hval (f e i)
    (p.paint n (f e)=p.color i * p.paint n e∧y=x+1) ∨
    (y=0∧x=n + 1):=by
 obtain ⟨r,s,hp⟩:= (rep_std sG3.first Surface).exists_rep p
 obtain ⟨q,t,hn⟩:= (rep_std r.stage Nat).exists_rep n
 obtain ⟨z,u,hi⟩:= (repPanelFin p (hp.reidx q)).exists_rep i
 have h:=(hp.reidx q).reidx z
 have g:=hn.reidx z
 have w:=repWalk p n h g
 let F:=fun a=>(marchSmall33 (s (q (z a))) (t (z a)) (u a)).choose
 obtain ⟨f,hf⟩:= (repArrAt w w).exists_represented F
 refine ⟨f,bij33 w hf (fun a=>(marchSmall33 _ _ _).choose_spec.1),?_⟩
 intro e
 obtain ⟨l,v,he⟩:= w.exists_rep e
 have W:=w.reidx l
 have y:=repEvalAt W W (hf.reidx l) he
 have a:=h.reidx l
 have b:=g.reidx l
 have d:=repPanelFin p a
 have c:=repHueAt p a
 have m:=repNatAddAt b (rep_std l.stage (2:Nat))
 have k:=repFinAt m
 have pi':=hi.reidx l
 have x':=repValAt m (repEvalAt d k he pi')
 have y':=repValAt m (repEvalAt d k y pi')
 have P:=repPaintAt p n a b
 have e':=repEvalAt W c P y
 have f':=repHueMul33 p a (repColorAt p a pi') (repEvalAt W c P he)
 have one:=rep_std l.stage (1:Nat)
 refine (tr_or _ _ _ _ (tr_and _ _ _ _ (e'.eq_iff f') (y'.eq_iff (repNatAddAt x' one)))
  (tr_and _ _ _ _ (y'.eq_iff (rep_std l.stage (0:Nat))) (x'.eq_iff (repNatAddAt b one)))).mpr ?_
 exact Filter.Eventually.of_forall fun j =>
  (marchSmall33 (s (q (z (l j)))) (t (z (l j))) (u (l j))).choose_spec.2 (v j)
private theorem stepsRep33 {j:sG3} {u:sS3 → Real}
  (h:Rep j G.v u) :
  Rep j (steps G) (fun i=>(⌈(u i)^2⌉₊+1:Nat)):=by
 have d:=mP3 _ (fun _:Unit=>Real) (fixed Real) eP3 G.v _ u mE3 h
 let f:(Sigma (fun _:Unit=>Real)) → Nat:=fun a => ⌈a.2^2⌉₊+1
 let e:=pP3 _ (fun _:Unit=>Real) (fixed Real) eP3 G.v
 have k:=Prog.fits _ (fun _=>Nat) f e (fixed Nat) _ d (rep_std j Nat)
 have y:=rP3 _ (fun _=>Nat) f e (fixed Nat) k _ d
 exact y
set_option synthInstance.maxSize 2048 in
theorem steps_range:G.v^2≤steps G∧(steps G:(NSA.fixed Real))≤G.v^2 + 2:=by
 obtain ⟨j,s,h⟩:= exists_rep_hy G.v
 have k:=stepsRep33 G h
 have a:=Lift.rep_map (fun x:Real=>x ^ 2) h
 have b:=Lift.rep_map (fun n:Nat=>(n:Real)) k
 have c:=Lift.rep_map₂ (· + ·) a (rep_std j (2:Real))
 apply (tr_and _ _ _ _ (truth32 (Lift.rep_map₂ (· ≤ ·) a b)) (truth32 (Lift.rep_map₂ (· ≤ ·) b c))).mpr
 refine Filter.Eventually.of_forall fun i => ?_
 push_cast
 constructor <;> linarith only [Nat.le_ceil (s i^2),Nat.ceil_lt_add_one (sq_nonneg (s i))]
private theorem modSteps:G.Mod (hnatCast (steps G + 2)):=by
 rw [hnatCast_add,hnatCast_ofNat]
 have h:G.Mod G.v:=Scale.le_def.mp le_rfl
 have t:G.Mod 2:=by simpa only [one_add_one_eq_two] using G.mod_one.add G.mod_one
 refine Scale.Mod.add ?_ t
 obtain ⟨n,hn⟩:= Scale.mod_iff.mp ((h.pow 2).add t)
 exact Scale.mod_iff.mpr ⟨n,(abs_of_nonneg (trop_hnatCast (steps G))).le.trans
  ((steps_range G).2.trans ((le_abs_self _).trans hn))⟩
set_option synthInstance.maxSize 2048 in
theorem walk_log (kd:G.Mod p.d) :
  G.Mod (hlog (hcard (p.Walk (steps G)))):=by
 have:=G.small_hFin kd
 have:G.Small (HFin (steps G + 2)):=G.small_hFin (modSteps G)
 have l:=hlog_card_mod G (HFin (steps G + 2))
 unfold Walk
 rw [log_card_fun,hcard_hFin]
 exact kd.mul l
set_option synthInstance.maxSize 2048 in
theorem walk_test [G.Pocket] (kd:G.Mod p.d):Testable (p.Walk (steps G)):=by
 have:=G.small_hFin kd
 have:G.Small (HFin (steps G + 2)):=G.small_hFin (modSteps G)
 exact G.pocket_fun _ _ (hlog_card_mod _ _)
end Panel
end SQ.Sampling
end
-- Unit OAI.NumberTheory.RankCircuits.SQ.CorrectionSetup
section
namespace SQ.Setup
open Growth NSA Tally HX HX.Obj Square Square.Curve
open scoped Classical
variable {z:Station} (k:Setup z)
open Sampling
set_option synthInstance.maxSize 2048 in
theorem smallG:z.G.Mod k.reg.panel.d:=by
 have ur:z.u < z.r:=by
  apply lt_of_not_ge
  intro e
  exact z.gaps.2.1 (z.gaps.2.2.2.1.mono e)
 have gu:=k.gaps_g.2.2.1.trans (k.gaps_g.2.2.2.1.trans k.gaps_g.2.2.2.2)
 exact k.reg.small.mono ((gu.trans ur).trans
  (z.gaps.2.2.2.2.1.trans z.gaps.2.2.2.2.2)).le
open NSA.Transfer
private theorem setupLogRep {j:sG3} {x:Hy Real}
  {s:sS3 → Real} (hx:Rep j x s) :
  Rep j (hlog x) (fun i=>Real.log (s i)):=Lift.rep_map Real.log hx
private theorem setupLogTwo:hlog (std (2:Real))=std (Real.log 2):=by
 exact ((setupLogRep (rep_std sG3.first (2:Real))).eq_iff
  (rep_std _ _)).mpr (Filter.Eventually.of_forall fun _=>rfl)
private theorem corrScale:1≤z.G.res k.m:=by
 have ur:z.u < z.r:=by
  apply lt_of_not_ge
  intro e
  exact z.gaps.2.1 (z.gaps.2.2.2.1.mono e)
 have tg:=(k.gaps_T.2.2.trans ur).trans
  (z.gaps.2.2.2.2.1.trans z.gaps.2.2.2.2.2)
 have v:z.G.Mod k.T.v:=Scale.le_def.mp tg.le
 have hw:=one_le_two.trans k.W.two_le
 have ht:=Scale.v_strictMono k.gaps_W.2.2.2.1
 have p:=zero_lt_one.trans_le hw
 have e:=((one_le_div p).mpr ht.le).trans k.m_bounds.1
 have u:z.G.Mod k.m:=by
  refine OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.trans
   (OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.of_abs_le ?_) (v.add z.G.mod_one)
  rw [abs_of_nonneg (zero_le_one.trans e)]
  exact (k.m_bounds.2.trans (add_le_add (div_le_self (p.le.trans ht.le) hw)
   (le_refl 1))).trans (le_abs_self _)
 rw [← Scale.res_one (G:=z.G)]
 apply (Scale.res_le_iff z.G.mod_one u).mpr
 change z.G.Tiny (max (1-(k.m:(NSA.fixed Real))) 0)
 rw [max_eq_right (sub_nonpos.mpr e)]
 exact z.G.tiny_zero
set_option synthInstance.maxSize 2048 in
def corr:Correction z.roof where
 remote:=k.remote
 subset:=fun _ h=>(mem_remote.mp h).has
 samples:=k.reg.panel.Walk (Panel.steps z.G)
 finite:=inferInstance
 nonempty:=inferInstance
 test:=k.reg.panel.walk_test _ (smallG k)
 hist:=by
  have:Testable (NSA.Arr (HP.D z.G) (k.reg.panel.Walk (Panel.steps z.G))) :=
   z.G.pocket_fun _ _ (k.reg.panel.walk_log _ (smallG k))
  have:Testable (NSA.Arr (HP.D z.G) (HP.Row z.G)) :=
   z.G.pocket_fun _ _ (by
    unfold HP.Row
    rw [log_card_IPred,show hlog 2=std (Real.log 2) from setupLogTwo]
    exact (z.G.small_mod (HP.D z.G)).mul (z.G.mod_std _))
  unfold HP.Hist
  infer_instance
 c:=(z.G.res k.m)⁻¹
 nn:=inv_nonneg.mpr (zero_le_one.trans (corrScale k))
 le_one:=inv_le_one_of_one_le₀ (corrScale k)
set_option synthInstance.maxSize 2048 in
def dial (d:k.corr.samples):NSA.Arr k.corr.Idx z.k.K :=
 k.reg.lift (k.reg.panel.paint (Panel.steps z.G) d)
set_option synthInstance.maxSize 2048 in
theorem legal_dial:Legal k.dial :=
 legal_fun fun _ _ h=>(plot_internal _).mpr ((isInternal_arr k.reg.lift).comp
  ((isInternal_arr (k.reg.panel.paint (Panel.steps z.G))).comp h.internal))
set_option synthInstance.maxSize 2048 in
theorem dial_whole (d:k.corr.samples) (i:k.corr.Idx):NF.Whole (k.dial d i) :=
 k.reg.whole _ i
set_option synthInstance.maxSize 2048 in
theorem remote_prime (i:k.corr.Idx):k.Remote (k.corr.prime i) :=
 mem_remote.mp (k.corr.in_remote i)
set_option synthInstance.maxSize 2048 in
theorem dial_height (d:k.corr.samples) (i:k.corr.Idx) :
  k.J.Mod (NF.home (k.dial d i) / z.n) :=
 k.reg.height _ i
section
open Filter ShelfModel
variable {j:sG3} {k:NF} {u:sS3 → StationField}
 {L:NSA.Obj.{0}} {J:sS3 → Type}
 {a b:k.K} {x y:∀ i,(u i).K}
 {n:Hy Nat} {m:sS3 → Nat}
private theorem field33 (h:Rep j k u):Rep j k.K (fun i=>(u i).K):=by
 exact rT3 _ _ _ _ (mP3 _ (fun _:Unit=>StationField) _ _ _ _ _ mE3 h)
private theorem whole33 (h:Rep j k u) (p:Rep j a x):Tr j (NF.Whole a) (fun i=>IsIntegral ℤ (x i)):=by
 have t:=mP3 Unit (fun _=>StationField) (fixed StationField) eP3 k _ u mE3 h
 have r:=mP3 _ (fun e:Sigma (fun _:Unit=>StationField)=>e.2.K) k.K _ a _ x t p
 have l:=Prog.tr_readProp _ (fun e:Sigma (fun v:Sigma (fun _:Unit=>StationField)=>v.2.K)=>IsIntegral ℤ e.2) _ _ r
 exact l
private theorem bin33 (h:Rep j k u) (p:Rep j a x) (q:Rep j b y):
  Rep j (a-b) (fun i=>x i-y i) ∧ Rep j (a*b) (fun i=>x i*y i) ∧ Rep j (a+b) (fun i=>x i+y i):=by
 have t:=mP3 _ (fun _:Unit=>StationField) _ _ _ _ _ mE3 h
 have d:=mP3 _ (fun e=>e.2.K) _ _ _ _ _ t p
 have e:=mP3 _ (fun e=>e.1.2.K) _ _ _ _ _ d q
 exact ⟨rP3 _ _ _ _ _ _ _ e,rP3 _ _ _ _ _ _ _ e,rP3 _ _ _ _ _ _ _ e⟩
private theorem nn33 (h:Rep j k u) (p:Rep j n m):Rep j (k.nn n) (fun i=>(m i:(u i).K)):=by
 have t:=mP3 _ (fun _:Unit=>StationField) _ _ _ _ _ mE3 h
 exact rP3 _ _ _ _ _ _ _ (mP3 _ (fun _=>Nat) _ _ _ _ _ t p)
private theorem mat33 (h:Rep j k u) (p:Rep j L J):Rep j (k.mat L L) (fun i=>Matrix (J i) (J i) (u i).K):=by
 have t:=mP3 _ (fun _:Unit=>StationField) _ _ _ _ _ mE3 h
 have e:=mP3 _ (fun _=>Type) _ _ _ _ _ t p
 exact rT3 _ _ _ _ (mP3 _ (fun _=>Type) _ _ _ _ _ e p)
variable {M N:k.mat L L} {v w:∀ i,Matrix (J i) (J i) (u i).K}
private lemma sm33 (h:Rep j k u) (l:Rep j L J) (p:Rep j a x) (q:Rep j M v):
  Rep j (a • M) (fun i=>x i • v i):=by
 have t:=mP3 _ (fun _:Unit=>StationField) _ _ _ _ _ mE3 h
 have b:=mP3 _ (fun _=>Type) _ _ _ _ _ t l
 have c:=mP3 _ (fun _=>Type) _ _ _ _ _ b l
 have d:=mP3 _ (fun e=>e.1.1.2.K) _ _ _ _ _ c p
 have e:=mP3 _ (fun e=>Matrix e.1.1.2 e.1.2 e.1.1.1.2.K) _ _ _ _ _ d q
 exact rP3 _ _ _ _ _ _ _ e
private lemma sb33 (h:Rep j k u) (l:Rep j L J) (p:Rep j M v) (q:Rep j N w):
  Rep j (M-N) (fun i=>v i-w i):=by
 have t:=mP3 _ (fun _:Unit=>StationField) _ _ _ _ _ mE3 h
 have b:=mP3 _ (fun _=>Type) _ _ _ _ _ t l
 have c:=mP3 _ (fun _=>Type) _ _ _ _ _ b l
 have d:=mP3 _ (fun e=>Matrix e.1.2 e.2 e.1.1.2.K) _ _ _ _ _ c p
 have e:=mP3 _ (fun e=>Matrix e.1.1.2 e.1.2 e.1.1.1.2.K) _ _ _ _ _ d q
 exact rP3 _ _ _ _ _ _ _ e
private lemma diff33 (h:Rep j k u) (l:Rep j L J) (r:Rep j n m)
  (p:Rep j a x) (q:Rep j b y) (d:Rep j M v)
  (s:∀ᶠ i in base j,∃ t:(u i).K,IsIntegral ℤ t ∧ x i-y i=(m i:(u i).K)*t):
  ∃ c:k.K,NF.Whole c ∧ a • M-b • M=(k.nn n*c) • M:=by
 refine (tr_ex k.K (fun i=>(u i).K) _ (fun i c=>IsIntegral ℤ c ∧
  x i • v i-y i • v i=((m i:(u i).K)*c) • v i) (field33 h) ?_).mpr ?_
 ·intro c g e t
  have w:=h.reidx g
  have b:=l.reidx g
  have z:=d.reidx g
  have a:=(sm33 w b (p.reidx g) z)
  have f:=(sm33 w b (q.reidx g) z)
  have o:=(bin33 w (nn33 w (r.reidx g)) t).2.1
  exact tr_and _ _ _ _ (whole33 w t)
   (tr_eq _ _ _ _ _ _ (sb33 w b a f) (sm33 w b o z))
 ·refine s.mono fun i hi=>?_
  obtain ⟨c,hc,e⟩:=hi
  exact ⟨c,hc,by rw [← sub_smul,e]⟩
private lemma bridge33 {k:NF} (L:NSA.Obj.{0}) (n:Hy Nat) (a b:k.K)
  (h:Prog.readProp _ (fun s:(Sigma (fun s:(Sigma (fun s:(Sigma (fun _:(Sigma (fun _:Unit=>StationField))=>Nat))=>s.1.2.K))=>s.1.1.2.K))=>Agrees s.1.1.1.2.K s.1.1.2 s.1.2 s.2) (pP3 _ (fun s:(Sigma (fun s:(Sigma (fun _:(Sigma (fun _:Unit=>StationField))=>Nat))=>s.1.2.K))=>s.1.1.2.K) (k.K) (pP3 _ (fun s:(Sigma (fun _:(Sigma (fun _:Unit=>StationField))=>Nat))=>s.1.2.K) (k.K) (pP3 _ (fun _:(Sigma (fun _:Unit=>StationField))=>Nat) (fixed (Nat)) (pP3 _ (fun _:Unit=>StationField) (fixed (StationField)) eP3 (k)) (n)) (a)) (b))):
  ∃ c:k.K,NF.Whole c ∧ a • (1:k.mat L L)-b • (1:k.mat L L)=(k.nn n*c) • (1:k.mat L L):=by
 obtain ⟨j,u,m,w,g⟩:=pair_rep_hy k n
 obtain ⟨r,l,e⟩:=(rep_std j Type).exists_rep L
 obtain ⟨s,x,hx⟩:=(field33 (w.reidx r)).exists_rep a
 obtain ⟨t,y,hy⟩:=(field33 ((w.reidx r).reidx s)).exists_rep b
 have f:=((w.reidx r).reidx s).reidx t
 have p:=((g.reidx r).reidx s).reidx t
 have q:=(e.reidx s).reidx t
 obtain ⟨d,v,hv⟩:=(mat33 f q).exists_rep (1:k.mat L L)
 have k0:=f.reidx d
 have n0:=p.reidx d
 have u0:=mP3 _ (fun _:Unit=>StationField) _ _ _ _ _ mE3 k0
 have u1:=mP3 _ (fun _=>Nat) _ _ _ _ _ u0 n0
 have u2:=mP3 _ (fun e=>e.1.2.K) _ _ _ _ _ u1 ((hx.reidx t).reidx d)
 have u3:=mP3 _ (fun e=>e.1.1.2.K) _ _ _ _ _ u2 (hy.reidx d)
 have z0:=Prog.tr_readProp _ (fun e=>Agrees e.1.1.1.2.K e.1.1.2 e.1.2 e.2) _ _ u3
 exact diff33 k0 (q.reidx d) n0 ((hx.reidx t).reidx d) (hy.reidx d) hv (z0.mp h)
end
set_option synthInstance.maxSize 2048 in
theorem agrees_diff {p:HPrime} {a b:z.k.K} (h:k.agrees p a b) :
  ∃ c:z.k.K,NF.Whole c∧z.scalar a - z.scalar b =
   z.powMat p (k.depth p) * z.scalar c:=by
 rw [z.powMat_ofNat]
 unfold Params.natMat
 simp only [← z.scalar_mul]
 exact bridge33 (k:=z.k) z.L (k.modulus p) a b h
end SQ.Setup
end
-- Unit OAI.NumberTheory.RankCircuits.Cash.L.Mask
section
namespace Cash.L
open Proof
local instance __u13_field {A:Type*} [Setup A]:Field A:=Setup.f
local instance __u13_order {A:Type*} [Setup A]:LinearOrder A:=Setup.o
universe u
variable {K:Type u} [Setup K]
local instance __u13_strict:IsStrictOrderedRing K:=Setup.h
noncomputable def sn (x:K):Nat:=if 0 < x then 0 else if x < 0 then 1 else 2
def D (x:K) (d:Nat):Prop:=d.testBit (sn x)=true
def subMask (a b:Nat):Bool:=a &&& b == a
theorem subMask_bit {a b:Nat} (h:subMask a b) (i:Nat)
  (ha:a.testBit i):b.testBit i:=by
 have e:=congrArg (·.testBit i) (eq_of_beq h)
 simpa [ha] using e
theorem weaken (x:K) (a b:Nat) (h:subMask a b) (ha:D x a):D x b :=
 subMask_bit h _ ha
theorem topD (x:K):D x 7:=by
 unfold D sn
 split_ifs <;> rfl
theorem botD (x:K) (h:D x 0):False:=by simp [D] at h
theorem intersect (x:K) (a b:Nat) (ha:D x a) (hb:D x b):D x (a &&& b):=by
 unfold D at *
 simp [ha,hb]
theorem refute (x:K) (a:Nat) (h:D x a → False):D x (7 ^^^ a):=by
 have t:=topD x
 unfold D at *
 simp [t,Bool.eq_false_iff.mpr h]
def maskOf:Kind → Nat
 | .eq=>4
 | .gt=>1
 | .ge=>5
theorem holds_mask (k:Kind) (x:K):Holds k x ↔ D x (maskOf k):=by
 unfold D sn
 rcases lt_trichotomy 0 x with p | e | n
 ·cases k <;> simp [maskOf,Holds,p,p.le,ne_of_gt p]
 ·subst x
  cases k <;> simp [maskOf,Holds] <;> rfl
 ·cases k <;> simp [maskOf,Holds,n,not_lt_of_gt n,not_le_of_gt n,ne_of_lt n] <;> rfl
theorem unpackD (x:K) (k:Kind) (h:D x (maskOf k)):Holds k x :=
 (holds_mask k x).2 h
theorem packD (x:K) (k:Kind) (h:Holds k x):D x (maskOf k) :=
 (holds_mask k x).1 h
def swapD (d:Nat):Nat :=
 (if d.testBit 1 then 1 else 0) ||| (if d.testBit 0 then 2 else 0) |||
 (if d.testBit 2 then 4 else 0)
theorem posScaleD (x y c:K) (d:Nat)
  (p:Holds .gt c) (e:MulOK x c y) (h:D x d):D y d:=by
 change 0 < c at p
 unfold D sn at *
 unfold MulOK at e
 subst y
 have g:x*c < 0 ↔ x < 0:=by simpa using (mul_lt_mul_iff_of_pos_right p (b:=x) (c:=0))
 simpa [mul_pos_iff_of_pos_right p,g] using h
theorem negD (x y:K) (d:Nat) (e:AddOK x y z) (h:D x d):D y (swapD d):=by
 have e': -x=y:=neg_eq_of_add_eq_zero_right e
 subst y
 unfold D sn at *
 unfold swapD
 rcases lt_trichotomy 0 x with p | g | n
 ·simp [p,not_lt_of_gt p] at h ⊢
  simp [h]
  exact .inl (.inr rfl)
 ·subst x
  simp at h ⊢
  simp [h]
  exact .inr rfl
 ·simp [n,not_lt_of_gt n] at h ⊢
  simp [h]
structure Row where
 p:Nat
 n:Nat
 z:Nat
deriving Inhabited
namespace Row
def casesFor (r:Row) (d:Nat) :=
 (if d.testBit 0 then r.p else 0) |||
 (if d.testBit 1 then r.n else 0) |||
 (if d.testBit 2 then r.z else 0)
noncomputable def obs (r:Row) (x:K) :=
 if 0 < x then r.p
 else if x < 0 then r.n
 else r.z
def Below (a b:Nat):Prop:= ∀ i,a.testBit i → b.testBit i
theorem obsBelow (r:Row) (x:K) (d:Nat) (h:D x d) :
  Below (obs r x) (casesFor r d):=by
 unfold D sn at h
 unfold obs
 intro i hi
 split_ifs at h hi <;> simp only [casesFor,h, ↓reduceIte,Nat.testBit_or,hi] <;> simp
theorem step {a b c d} (h:Below a b) (g:Below c d):Below (a &&& c) (b &&& d):=by
 intro i
 simp only [Nat.testBit_and,Bool.and_eq_true]
 exact fun ⟨e,f⟩ => ⟨h i e,g i f⟩
theorem done {a b} (hne:a ≠ 0) (h:Below a b) (k:b == 0):False:=by
 apply hne
 apply Nat.eq_of_testBit_eq
 intro i
 specialize h i
 simp [eq_of_beq k] at h
 simp [h]
end Row
namespace Product
def left:Row:=⟨14,50,3⟩
def right:Row:=⟨21,41,3⟩
def out:Row:=⟨36,24,3⟩
theorem sat (x y:K) :
  left.obs x &&& right.obs y &&& out.obs (x*y) ≠ 0:=by
 unfold Row.obs
 rcases lt_trichotomy 0 x with a | a | a
 ·rw [ite_eq_left a]
  rcases lt_trichotomy 0 y with b | b | b
  ·rw [ite_eq_left b,ite_eq_left (mul_pos a b)]
   decide
  ·subst y; rw [mul_zero]
   simp only [lt_self_iff_false, ↓reduceIte]
   decide
  ·have c:=mul_neg_of_pos_of_neg a b
   rw [ite_eq_right (not_lt_of_gt b),ite_eq_left b,ite_eq_right (not_lt_of_gt c),ite_eq_left c]
   decide
 ·subst x
  rw [zero_mul]
  simp only [lt_self_iff_false, ↓reduceIte]
  split_ifs <;> decide
 ·rw [ite_eq_right (not_lt_of_gt a),ite_eq_left a]
  rcases lt_trichotomy 0 y with b | b | b
  ·have c:=mul_neg_of_neg_of_pos a b
   rw [ite_eq_left b,ite_eq_right (not_lt_of_gt c),ite_eq_left c]
   decide
  ·subst y; rw [mul_zero]
   simp only [lt_self_iff_false, ↓reduceIte]
   decide
  ·rw [ite_eq_right (not_lt_of_gt b),ite_eq_left b,ite_eq_left (mul_pos_of_neg_of_neg a b)]
   decide
theorem conflict (x y t:K) (e:MulOK x y t)
  (a b c:Nat)
  (p:D x a) (q:D y b) (r:D t c)
  (g:(left.casesFor a &&& right.casesFor b &&& out.casesFor c) == 0):False:=by
 unfold MulOK at e
 subst t
 exact Row.done (sat x y) (Row.step (Row.step (left.obsBelow _ _ p)
  (right.obsBelow _ _ q)) (out.obsBelow _ _ r)) g
end Product
theorem orClash (x y:K) (j k:Kind)
  (h:Holds j x ∨ Holds k y)
  (a:D x (7 ^^^ maskOf j))
  (b:D y (7 ^^^ maskOf k)):False:=by
 rcases h with h|h
 ·have g:=intersect x _ _ ((holds_mask _ _).1 h) a
  cases j <;> exact botD _ g
 ·have g:=intersect y _ _ ((holds_mask _ _).1 h) b
  cases k <;> exact botD _ g
end Cash.L
end
-- Unit OAI.NumberTheory.RankCircuits.Cash.L.Box  (tactic source retained in sidecar)
-- Unit OAI.NumberTheory.RankCircuits.Cash.L.Solve  (tactic source retained in sidecar)
-- Unit OAI.NumberTheory.RankCircuits.XTrop.Grid
section
namespace Tropic.X
open Growth
variable (k:Kit)
def Gap (x:k.K):=(0 < x → 1≤x)∧(x < 0 → x ≤ -1)
namespace Gap
theorem pos (x:k.K) (h:Gap k x) (p: ¬ x≤0):0≤x - 1 :=
 sub_nonneg.mpr (h.left (lt_of_not_ge p))
theorem neg (x:k.K) (h:Gap k x) (n: ¬ 0≤x):x + 1≤0 :=
 by linarith only [h.right (lt_of_not_ge n)]
theorem lower (x:k.K) (h:Gap k x) (nz:x ≠ 0):OAI.NumberTheory.RankCircuits.Growth.Grow (2) (1) (x):=by
 apply OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.of_abs_le
 rw [abs_one]
 rcases lt_or_gt_of_ne nz with hx|hx
 ·rw [abs_of_neg hx]
  linarith only [h.right hx]
 ·rw [abs_of_pos hx]
  exact h.left hx
end Gap
structure Grid where
 scalar:Bool
 ring:Subring k.K
 g:k.K
 unit:scalar=true → ∀ x∈ring,OAI.NumberTheory.RankCircuits.Growth.Grow (g) (x) (1)
 inv:scalar=true → ∀ x∈ring,x⁻¹∈ring
 discrete:scalar=false → ∀ x∈ring,Gap k x
namespace G
variable (r:Grid k)
def Mem (x:k.K):=x∈r.ring
theorem upper (x:k.K) (hx:Mem k r x) (h:r.scalar=true) :
  OAI.NumberTheory.RankCircuits.Growth.Grow (r.g) (x) (1):=r.unit h x hx
theorem gap (x:k.K) (hx:Mem k r x) (h:r.scalar=false) :
  Gap k x:=r.discrete h x hx
theorem lower (x:k.K) (hx:Mem k r x) (h:r.scalar=true) (nz:x ≠ 0) :
  OAI.NumberTheory.RankCircuits.Growth.Grow (r.g) (1) (x):=by
 obtain ⟨m,e⟩:= r.unit h x⁻¹ (r.inv h x hx)
 refine ⟨m,?_⟩
 rw [abs_one,mul_one,abs_inv] at e
 rw [abs_one]
 simpa only [inv_mul_cancel₀ (abs_ne_zero.mpr nz)] using
  mul_le_mul_of_nonneg_right e (abs_nonneg x)
theorem zero:Mem k r 0:=r.ring.zero_mem
theorem one:Mem k r 1:=r.ring.one_mem
theorem nat (n:ℕ):Mem k r n:=natCast_mem r.ring n
theorem int (n:ℤ):Mem k r n:=intCast_mem r.ring n
abbrev integerCast:ℤ → k.K:=Int.cast
theorem invert (x y:k.K) (hx:Mem k r x) (e:x⁻¹=y) (s:r.scalar=true):Mem k r y :=
 e ▸ r.inv s x hx
theorem pow (x y:k.K) (n:ℕ) (hx:Mem k r x) (e:x^n=y):Mem k r y :=
 e ▸ r.ring.pow_mem hx n
theorem add (x y z:k.K) (hx:Mem k r x) (hy:Mem k r y) (e:x+y=z):Mem k r z :=
 e ▸ r.ring.add_mem hx hy
theorem sub (x y z:k.K) (hx:Mem k r x) (hy:Mem k r y) (e:z+y=x):Mem k r z:=by
 rw [eq_sub_of_add_eq e]
 exact r.ring.sub_mem hx hy
theorem mul (x y z:k.K) (hx:Mem k r x) (hy:Mem k r y) (e:x*y=z):Mem k r z :=
 e ▸ r.ring.mul_mem hx hy
theorem hi (x y:k.K) (hx:Mem k r x) (hy:Mem k r y):Mem k r (max x y) :=
 (max_choice x y).elim (fun e=>e.symm ▸ hx) (fun e=>e.symm ▸ hy)
theorem lo (x y:k.K) (hx:Mem k r x) (hy:Mem k r y):Mem k r (min x y) :=
 (min_choice x y).elim (fun e=>e.symm ▸ hx) (fun e=>e.symm ▸ hy)
theorem abs' (x:k.K) (hx:Mem k r x):Mem k r |x| :=
 hi k r x (-x) hx (r.ring.neg_mem hx)
theorem multiple (x y:k.K) (m:ℕ) (hx:Mem k r x)
  (e:(1:ℕ) • y=m • x):Mem k r y:=by
 rw [one_nsmul] at e
 rw [e,nsmul_eq_mul]
 exact r.ring.mul_mem (nat k r m) hx
theorem scale (x y:k.K) (n m:ℕ) (hx:Mem k r x)
  (e:(n+1) • y=m • x) (h:r.scalar=true):Mem k r y:=by
 rw [nsmul_eq_mul,nsmul_eq_mul] at e
 have hn:=(Nat.cast_ne_zero (R:=k.K)).mpr (Nat.succ_ne_zero n)
 rw [← inv_mul_cancel_left₀ hn y,e]
 exact r.ring.mul_mem (r.inv h _ (nat k r _)) (r.ring.mul_mem (nat k r _) hx)
end G
namespace Grid
def lattice (D:Subring k.K) (h: ∀ x∈D,Gap k x):Grid k where
 scalar:=false
 ring:=D
 g:=2
 unit:=by simp
 inv:=by simp
 discrete _:=h
def field (F:Subfield k.K) (g:k.K) (h: ∀ x∈F,OAI.NumberTheory.RankCircuits.Growth.Grow (g) (x) (1)):Grid k where
 scalar:=true
 ring:=F.toSubring
 g:=g
 unit _:=h
 inv _ _ hx:=F.inv_mem hx
 discrete:=by simp
theorem ints (n:ℤ):Gap k (n:k.K):=by
 constructor
 ·intro h
  exact_mod_cast Int.add_one_le_of_lt (Int.cast_pos.mp h)
 ·intro h
  have:n < 0:=by exact_mod_cast h
  have:n ≤ -1:=by omega
  exact_mod_cast this
def integral:Grid k :=
 lattice k (Int.castRingHom k.K).range (by rintro _ ⟨n,rfl⟩; exact ints k n)
private theorem tinyNat (n:ℕ):OAI.NumberTheory.RankCircuits.Growth.Grow (2) ((n:k.K)) (1):=by
 simpa only [nsmul_eq_mul,mul_one] using OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.nsmul (g:=2) (1:k.K) n
private theorem tinyInt (n:ℤ):OAI.NumberTheory.RankCircuits.Growth.Grow (2) ((n:k.K)) (1):=by
 cases n with
 | ofNat n=>simpa using tinyNat k n
 | negSucc n =>
  rw [Int.cast_negSucc]
  obtain ⟨m,e⟩:= tinyNat k (n+1)
  exact ⟨m,by simpa only [abs_neg,Nat.cast_add,Nat.cast_one] using e⟩
private theorem ratAbsBound {F:Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  (x:F) (q:ℚ): |x / (q.den:F)| ≤ |x|:= by
 have hd:(1:F)≤(q.den:F):=Nat.one_le_cast.mpr q.den_pos
 rw [abs_div]
 exact div_le_self (abs_nonneg _) (hd.trans (le_abs_self _))
def rational:Grid k :=
 field k (Rat.castHom k.K).fieldRange 2 (by
  rintro _ ⟨q,rfl⟩
  change OAI.NumberTheory.RankCircuits.Growth.Grow (2) ((q:k.K)) (1)
  rw [Rat.cast_def]
  obtain ⟨m,e⟩:= tinyInt k q.num
  exact ⟨m,le_trans (ratAbsBound _ q) e⟩)
end Grid
end Tropic.X
end
-- Unit OAI.NumberTheory.RankCircuits.XTrop.Adapter
namespace Tropic.X
section
namespace Map
universe u v
variable (k:Kit.{u}) (X:Type v) (e:Cash.Embedding X k.K)
abbrev le:X → X → Prop:=letI:=e.order; (· ≤ ·)
abbrev lt:X → X → Prop:=letI:=e.order; (· < ·)
abbrev ge:X → X → Prop:=letI:=e.order; (· ≥ ·)
abbrev gt:X → X → Prop:=letI:=e.order; (· > ·)
variable (x y:X)
theorem eq:(x=y) ↔ e.send x - e.send y=0 :=
 letI:=e.order
 (sub_eq_zero.trans e.mono.injective.eq_iff).symm
theorem weak:le k X e x y ↔ e.send x - e.send y≤0 :=
 letI:=e.order
 (sub_nonpos.trans e.mono.le_iff_le).symm
theorem strict:lt k X e y x ↔ ¬ e.send x - e.send y≤0 :=
 letI:=e.order
 not_le.symm.trans (not_congr (weak k X e x y))
theorem gap (hd:e.discrete=true):Gap k (e.send x - e.send y):=by
 let:=e.order
 constructor
 ·intro h
  exact le_sub_iff_add_le'.mpr (e.gap hd y x (e.mono.lt_iff_lt.mp (sub_pos.mp h)))
 ·intro h
  rw [le_neg,neg_sub]
  exact le_sub_iff_add_le'.mpr (e.gap hd x y (e.mono.lt_iff_lt.mp (sub_neg.mp h)))
end Map
end
end Tropic.X
-- Unit OAI.NumberTheory.RankCircuits.XTrop.Normal
namespace Tropic.X
section
namespace NF
open Cash.Proof
variable (k:Kit)
abbrev setup:Setup k.K:=⟨k.field,k.order,k.strict⟩
local instance __u18_setup (j:Kit):Setup j.K:=setup j
theorem one:(1:k.K)=leaf ⟨1,0,0⟩ eps:=by simp [leaf,val,eps]
theorem atom (x:k.K):x=leaf ⟨1,0,0⟩ (pre x 1 eps):=by simp [leaf,val,pre,eps]
theorem add (x y z a b c:k.K)
  (eq:x+y=z) (hx:x=a) (hy:y=b) (h:AddOK a b c):z=c:=by
 rw [← eq,hx,hy]; exact h
theorem sub (x y z a b c:k.K)
  (eq:z+y=x) (hx:x=a) (hy:y=b) (h:AddOK c b a):z=c:=by
 apply add_right_cancel (b:=y)
 rw [eq,hx,hy]; exact Eq.symm h
theorem mul (x y z a b c:k.K)
  (eq:x*y=z) (hx:x=a) (hy:y=b) (h:MulOK a b c):z=c:=by
 rw [← eq,hx,hy]; exact h
theorem scale (x y a b:k.K) (n m i j:Nat)
  (check:((n+1)*(i+1) == m*(j+1))=true)
  (eq:(n+1) • y=m • x) (hx:x=a)
  (h:MulOK (leaf ⟨i+1,0,j⟩ eps) a b):y=b:=by
 have c:=congrArg (fun z:Nat=>(z:k.K)) (eq_of_beq check)
 simp only [nsmul_eq_mul,Nat.cast_add,Nat.cast_one,hx] at eq
 push_cast at c
 simp [MulOK,leaf,val,eps] at h
 rw [← h]
 apply mul_left_cancel₀ (show (n:k.K) + 1 ≠ 0 from (add_pos_of_nonneg_of_pos
   (Nat.cast_nonneg _) one_pos).ne')
 rw [eq,← mul_assoc,← mul_div_assoc,c,mul_div_cancel_right₀]
 exact (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) one_pos).ne'
theorem scaleZero (x y:k.K) (n:Nat)
  (eq:(n+1) • y=(0:Nat) • x):y=0:=by
 simp only [nsmul_eq_mul,Nat.cast_zero,zero_mul] at eq
 exact (mul_eq_zero.mp eq).resolve_left (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
theorem powFirst (x:k.K):x^(1:Nat)=x:=pow_one _
theorem powDouble (x:k.K) (n:Nat) (u v:k.K)
  (e:x^n=u) (h:MulOK u u v):x^(n+n)=v:=by
 rw [pow_add,e]; exact h
theorem powStep (x:k.K) (n:Nat) (u v:k.K)
  (e:x^n=u) (h:MulOK u x v):x^(n+1)=v:=by
 rw [pow_succ,e]; exact h
theorem powEnd (x y:k.K) (n:Nat) (a b:k.K)
  (h:x^n=y) (hx:x=a) (p:a^n=b):y=b:=by rw [← h,hx,p]
end NF
end
end Tropic.X
-- Unit OAI.NumberTheory.RankCircuits.XTrop.Augment
namespace Tropic.X
theorem clearEq (k:Kit) (x y z:k.K) (h:x⁻¹=y)
  (n: ¬ Good k false false x):Good k false false ((x*y-1)*z) :=
 show (x*y-1)*z=0 from by rw [← h,mul_inv_cancel₀ n,sub_self,zero_mul]
end Tropic.X
end OAI.NumberTheory.RankCircuits
end
