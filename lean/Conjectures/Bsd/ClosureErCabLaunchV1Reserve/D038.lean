import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D036
import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D031
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
-- Selected terms adapted from Yao Xu, cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
noncomputable section
section
namespace OAI.NumberTheory.RankCircuits.Assembly
open NSA Growth HX HX.Obj Square Igneous Freeze VF ScaleSeq
variable [PlaceAPI] {z:Archive}
section
omit [PlaceAPI]
variable {G g:Scale} {n x y:G.R}
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 440000 in
private lemma loss (n0:Denom g n) (nm:g.Mod n)
   {sec:G.R} {q:ℝ} {err:(fixed ℝ)}
   (base:g.Mod x) (upper:g.Mod ((max y 0:G.R)))
   (fee:Capped (-sec/n) q)
   (small:(Much 2 err (n:(fixed ℝ))))
   (delta:g.Mod y→ (AlmostLE g.v (y.val- x.val) (-sec.val+ err))):
   Capped (-x/n- -y/n) q:=by
 by_cases h:g.Mod y
 · have e:(-(y-x)).val= - (y.val-x.val):=by simp
   have i:=n0.bridge (x:= -(y-x)) (y:=sec)
     (by
      rw [e]
      apply B35.move (delta h)
      exact le_of_eq (by ring)) small
   rw [neg_neg,sub_div] at i
   rw [neg_div,neg_div,neg_sub_neg]
   exact fee.down i
 ·
   have qmod:g.Mod (G.ofReal q* n:G.R):=(g.mod_std q).mul nm
   have e: -x- -y≤ G.ofReal q* n:=by
     by_contra! bad
     apply h
     rw [neg_sub_neg] at bad
     have l:G.ofReal q*n+x≤y:=(lt_sub_iff_add_lt.mp bad).le
     have v:(G.ofReal q*n).val+x.val≤y.val:=by
      rw [← Scale.R.val_add]
      exact Scale.R.val_le.mpr l
     have w:y.val≤(max y 0).val:=Scale.R.val_le.mpr (le_max_left y 0)
     exact B35.bounded (qmod.add base) upper (AlmostLE.of_le v) (AlmostLE.of_le w)
   rw [← sub_div]
   have t:(-x- -y)/n≤G.ofReal q:=(div_le_iff₀ n0.pos).mpr e
   exact AlmostLE.of_le t
end
variable {s:Slot}
set_option synthInstance.maxSize 2048 in
structure Gentle (z:Archive) (s:Slot):Prop where
 good:s.Good z.torque.f
 slim:(Much 2 s.self s.mu)
namespace Gentle
private lemma fg71 (z:Archive):z.torque.f≤ Camp.main.G:=z.torque.fu37.trans z.main.ug35
variable (h:Gentle z s)
include h
set_option synthInstance.maxSize 2048 in
lemma denom:Denom z.torque.f (Camp.main.G.res s.mu):=
 (Denom.res (fg71 z) s.mu_pos (Slot.mu35 h.good.1) (Slot.miMu37 h.good)).1
set_option synthInstance.maxSize 2048 in
lemma budget:z.torque.f.Mod (Camp.main.G.res s.mu):=B35.resMod (fg71 z) (Slot.mu35 h.good.1)
set_option synthInstance.maxSize 2048 in
lemma slimTax:(Much 2 (z.torque.tax s) ((Camp.main.G.res s.mu).val)):=by
 have i:=(Denom.res (g:=z.torque.f) (G:=Camp.main.G) (fg71 z) s.mu_pos
  (Slot.mu35 h.good.1) (Slot.miMu37 h.good)).2
 rw [SQ.Fixture.tax]
 exact Grow.trans_much
  (by simpa only [one_mul] using Grow.mul z.torque.K_bounds.2 (Grow.refl s.self))
  (Much.trans_grow h.slim i)
set_option synthInstance.maxSize 2048 in
lemma unit:(z.main.X s).volumeUnit= Camp.main.G.res s.mu:=
 z.main.volumeUnit_X (Slot.good37 h.good z.torque.fu37)
set_option synthInstance.maxSize 2048 in
omit [PlaceAPI] h in
private lemma quiet_ratio {G g:Scale} {n x:G.R}
  (d:Denom g n)
  {t a b:(fixed ℝ)} (ht:(Much 2 t (n:(fixed ℝ)))) (bill:a≤ 2*t)
  (lo:(AlmostLE g.v (-a+ 0*b) x.val)) (hi:(AlmostLE g.v x.val (t+ 0*b))):
  (Much 2 (x/n) 1):=by
 rw [zero_mul,add_zero] at lo hi
 have ht2:Much 2 (2*t) n.val:=Grow.trans_much (by
  simpa only [one_mul] using (show Grow 2 (2:fixed ℝ) 1 from (HasSt.ofNat 2).bdd).mul (Grow.refl t)) ht
 have l:AlmostLE 2 0 (x/n):=by
  simpa only [neg_neg] using d.down (x:=-x) (u:=2*t) (by
    rw [Scale.R.val_neg]
    exact B35.move lo (by linarith only [bill])) ht2
 have u:AlmostLE 2 (x/n) 0:=by
  have j:=d.down (x:=x) hi ht
  unfold AlmostLE at j ⊢
  simpa only [neg_div,zero_sub,neg_neg,sub_zero] using j
 simpa only [AlmostEq,sub_zero] using AlmostLE.antisymm u l
set_option synthInstance.maxSize 2048 in
lemma quiet [SQ.Passage]:Quiet (z.torque.body s 0) where
 floor:=by
  rw [h.unit]
  have m:=h.denom.regular.mono (z.torque.fu37.trans z.main.ur35)
  have p:=h.denom.pos
  have j:Grow (z.main.G.res z.main.r.v) ((Camp.main.G.res s.mu)⁻¹) 1:=
   D37.grow (z.main.on_h.2.le.trans z.main.on_G.2.1.le) m
  simpa only [inv_mul_cancel₀ p.ne',one_mul] using Grow.mul j (Grow.refl (Camp.main.G.res s.mu))
 unit:=z.main.volumeUnit_X_eq_dim (Slot.good37 h.good z.torque.fu37)
 vol:=by
  rw [h.unit]
  exact quiet_ratio h.denom h.slimTax (z.torque.tax_joint s)
   (z.torque.body_vol_lower h.good z.torque.f.mod_zero)
   (z.torque.body_vol_upper h.good z.torque.f.mod_zero)
set_option synthInstance.maxSize 2048 in
omit h in
private lemma widePerch71 (h:s.Good z.torque.f):Wide s.mu:=by
 refine ⟨?_,(Slot.mu35 h.1).mono (QS_strictMono.monotone (by decide:500001≤30000000))⟩
 have t:=(Slot.miMu37 h).mono (QS_strictMono.monotone (by decide:500001≤1000001))
 have b:=t.mul (N36.mq (le_refl 1000001))
 have e:=K36.cap (Grow.mono_scale b (by
  rw [Growth.scale,abs_of_nonneg (zero_le_two.trans (QS _).two_le),max_eq_right (QS _).two_le];exact (QS_cmp _).1))
  (Q_gap (by decide:1000001<10000000)) (Q_pos _)
 rw [inv_mul_le_iff₀ (Q_pos _)]
 rw [inv_mul_lt_iff₀ s.mu_pos] at e
 exact e.le.trans_eq (mul_comm ..)
set_option synthInstance.maxSize 2048 in
theorem safe [SQ.Passage] [SQ.PassagePlus] {o q} (d:Ticketed (z:=z) o q):
   Safe (z.torque.body s 0) (display s o) q:=by
 have r:=d.receipt h.good
 refine ⟨o.K s.mu,r.fits.up (z.torque.fu37.trans z.main.ur35),?_,?_,?_⟩
 · exact r.billed.mono (z.torque.fu37.trans z.main.ur35)
 · change (Much 2 ((o.K s.mu).nd (o.Y s)) 1)
   exact fun v=> d.lengthened h.good v.weaken
 · intro L near
   have fit:=near.fits r.fits
   obtain ⟨b,p,m,g⟩:=near
   rw [Curve.Bundle.height,Curve.Bundle.height,h.unit]
   refine loss h.denom h.budget r.billed
    ((z.torque.ceiling_body le_rfl h.good z.torque.f.mod_zero).mod_lift_pos fit)
    (show Capped (-(z.main.sec s.mu).dg (o.K s.mu)/ _) q from d.label (widePerch71 h.good))
    (show (Much 2 (b*(4*z.torque.tax s)) _) from by
     apply Grow.trans_much _ h.slimTax
     have j:=B35.mul1 m (HasSt.ofNat 4).bdd
     simpa only [mul_assoc,one_mul] using Grow.mul j (Grow.refl (z.torque.tax s))) ?_
   intro paid
   have neg:((z.main.sec s.mu).dg L:(fixed ℝ))≤ 0:=SQ.Setup.sec_floor L
   have dlt:=r.delta p (B35.unif m _) g paid
   simp only [Scale.R.val_sub] at dlt
   apply B35.move dlt
   linarith only [neg]
end Gentle
set_option synthInstance.maxSize 2048 in
theorem Needle.gentle (h:Needle s):Gentle z s:=
 ⟨Slot.good37 h.good (QS_strictMono.monotone (by decide:100000≤500001)),
   fun v=>h.tiny (Grow.change v (B35.twoMod deskScale))⟩
set_option synthInstance.maxSize 2048 in
theorem Limp.gentle (h:Limp s):Gentle z s:=
 ⟨Slot.good37 h.1 (QS_strictMono.monotone (by decide:90000≤500001)),h.2.2⟩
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
variable {j b:Stage} {p:Prop} {G:Type u} {A:G→Type v} {I:Obj.{v}} {e:Prog.Env G}
variable {s:Sample→G} {y: ∀ i,A (s i)} {x:I} {f: ∀ t,A t}
private abbrev zm:= @models_empty j
private abbrev ze:=Prog.empty
private abbrev zv {D:Unit→Type v} {w:Sample→D ()}:= @models_push j Unit D I ze x (fun _=>()) w models_empty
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
open OAI.NumberTheory.RankCircuits.NSA.Transfer
open OAI.NumberTheory.RankCircuits.Growth renaming Grow → gg47
open OAI.NumberTheory.RankCircuits.HX renaming Hom → hh47
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostEq → eq47
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA
open Pin21
private abbrev ix31 (I:Obj) [HIdx I]:=ad (ad (ad start I ⟨_,constV⟩) (idxFin (I:=I)) (HMatrix.finImage here)) (idxDec (I:=I)) (HMatrix.decImage here1)
universe vv31
private lemma vec31 {Γ:Type*} {D:Context Γ} {S:Obj.{vv31}} {s:Γ→Type vv31}
   {A B E:Type} {op:A→B→E} {x:Arr S (fixed A)} {y:Arr S (fixed B)}
   {f:∀ t,s t→A} {g:∀ t,s t→B}
   (hs:Val D S s) (hx:Val D x (a:=fun t=>s t→A) f) (hy:Val D y (a:=fun t=>s t→B) g):
   Val D (arrLift op x y) (a:=fun t=>s t→E) (fun t i=>op (f t i) (g t i)):=
 ⟨fun h=>rep_arrLift (hs.get h) op (hx.get h) (hy.get h)⟩
private lemma fill31 {Γ:Type*} {D:Context Γ} {S:Obj.{vv31}} {s:Γ→Type vv31}
 {x:Hy ℝ} {f:Γ→ℝ} (hs:Val D S s) (hx:Val D x (a:=fun _=>ℝ) f):
 Val D (iconst S x) (a:=fun t=>s t→ℝ) (fun t _=>f t):=
 ⟨fun h=>rep_iconst (hs.get h) (rep_std _ ℝ) (hx.get h)⟩
end OAI.NumberTheory.RankCircuits.NSA
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open EC Matrix SPD MatTrop
open NSA.Pin21 hiding im ad ask
open NSA.Pin25
private abbrev rk25:=ad start rack
open NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog
section
variable {Γ:Type*} {C:Context Γ} {S:Obj} [HIdx S] {s:Γ→Type}
private lemma fi25 (h:Val C S s) (f:∀ t,Fintype (s t)):
  Val C (idxFin (I:=S)) (a:=fun t=>Fintype (s t)) f:=by
 constructor
 intro j p w
 obtain ⟨x,hx⟩:=(rep_FintObj (h.get w)).exists_represented (fun i=>f (p i))
 have e:x=idxFin (I:=S):=congrArg (@HIdx.idxFin S) (Subsingleton.elim (α:=HIdx S) ⟨x,idxDec⟩ inferInstance)
 exact e ▸ hx
private lemma de25 (h:Val C S s) (f:∀ t,DecidableEq (s t)):
  Val C (idxDec (I:=S)) (a:=fun t=>DecidableEq (s t)) f:=by
 constructor
 intro j p w
 obtain ⟨x,hx⟩:=(rep_DecEqObj (h.get w)).exists_represented (fun i=>f (p i))
 have e:x=idxDec (I:=S):=congrArg (@HIdx.idxDec S) (Subsingleton.elim (α:=HIdx S) ⟨idxFin,x⟩ inferInstance)
 exact e ▸ hx
end
private lemma bi25:Val rk25 Bit (fun t=>t.2.Bit):=(im rk25 Bit).val
private lemma bf25:Val rk25 (idxFin (I:=Bit)) (a:=fun t=>Fintype t.2.Bit) (fun _=>inferInstance):=fi25 bi25 _
private lemma bd25:Val rk25 (idxDec (I:=Bit)) (a:=fun t=>DecidableEq t.2.Bit) (fun _=>inferInstance):=de25 bi25 _
private lemma mi25:Val rk25 Marker (fun t=>t.2.Marker):=(im rk25 Marker).val
private lemma mf25:Val rk25 (idxFin (I:=Marker)) (a:=fun t=>Fintype t.2.Marker) (fun _=>inferInstance):=fi25 mi25 _
private lemma md25:Val rk25 (idxDec (I:=Marker)) (a:=fun t=>DecidableEq t.2.Marker) (fun _=>inferInstance):=de25 mi25 _
private lemma ci25:Val rk25 Col (fun t=>t.2.Col):=(im rk25 Col).val
private lemma cf25:Val rk25 (idxFin (I:=Col)) (a:=fun t=>Fintype t.2.Col) (fun _=>inferInstance):=fi25 ci25 _
private lemma cd25:Val rk25 (idxDec (I:=Col)) (a:=fun t=>DecidableEq t.2.Col) (fun _=>inferInstance):=de25 ci25 _
private abbrev ask31 {Γ:Type*} (C:Context Γ) (p:Prop)
 (d:Claim C p:=by
  constructor
  apply eqV
  repeat' first
   | apply pushV | apply emptyV
   | apply here | apply here1 | apply here2
   | (solve | repeat' first | apply hereD | exact here | exact bi25 | exact bf25 | exact bd25 | exact mi25 | exact mf25 | exact md25 | exact ci25 | exact cf25 | exact cd25 | apply backV | rfl)
   | apply constV | apply dataD | apply typeV | apply vec31 | apply fill31 | apply mapV | apply mapV₂ | rfl):=d
private abbrev x47 (x:Arr Marker (fixed ℝ)):=ad rk25 x (HMatrix.vecImage ℝ mi25)
def pad (x:(Arr Marker (fixed ℝ))):Glow:=
 (HMatrix.vecImage ℝ (C:=x47 x) (prev ci25)).pick (fun t=>Sum.elim t.2 0)
@[simp] theorem pad_norm (x:(Arr Marker (fixed ℝ))):hvnorm (pad x)=hvnorm x:=by
 refine (ask31 (x47 x) _).use ?_
 rintro ⟨⟨_,r⟩,x⟩
 change r.Marker→ℝ at x
 simp [OAI.NumberTheory.RankCircuits.Grid.vnorm,dotProduct]
theorem pad_add (x y:(Arr Marker (fixed ℝ))):pad (x+y)=pad x+pad y:=by
 refine (ask31 (ad (x47 x) y (HMatrix.vecImage ℝ (prev mi25))) _).use ?_
 rintro ⟨⟨⟨_,r⟩,x⟩,y⟩
 funext i
 rcases i with a|b<;> simp
theorem pad_smul (s:(fixed ℝ)) (x:(Arr Marker (fixed ℝ))):pad (s• x)=s• pad x:=by
 refine (ask31 (ad (x47 x) s) _).use ?_
 rintro ⟨⟨⟨_,r⟩,x⟩,s⟩
 funext i
 rcases i with a|b<;> simp
theorem pad_single (i:Marker) (s:(fixed ℝ)):
  pad (hsingle i s)=hsingle (markCol i) s:=by
 refine (ask31 (ad (ad rk25 i ⟨_,mi25⟩) s) _).use ?_
 rintro ⟨⟨⟨_,r⟩,i⟩,s⟩
 funext j
 rcases j with a|b<;> simp [Pi.single_apply]
set_option maxHeartbeats 2600000 in
theorem swing_wide (a:HGL Marker ℝ) (x:(Arr Marker (fixed ℝ))):
  swing (wide a) (pad x)=pad (hmvec (htrans (hm a)) x):=by
 refine (ask31 (ad (ad rk25 a (glImage24 ℝ mi25 mf25 md25)) x (HMatrix.vecImage ℝ (prev mi25))) _).use ?_
 rintro ⟨⟨⟨_,r⟩,a⟩,x⟩
 change GL r.Marker ℝ at a
 change r.Marker→ℝ at x
 change (panels a 0 1).valᵀ*ᵥ (Sum.elim x 0)=Sum.elim (a.valᵀ*ᵥ x) 0
 rw [panels_val,fromBlocks_transpose,fromBlocks_mulVec]
 simp [Function.comp_def]
 rfl
variable (E:Env) (k:(fixed ℕ))
private abbrev m31c:=ad start markerCount
private abbrev bed31 (k:fixed ℕ):=ad m31c (berth E k)
private lemma pi31:Val start (PortI E) (fun _=>Port E):=constV
private lemma pf31:Val start (idxFin (I:=PortI E)) (a:=fun _=>Fintype (Port E)) (fun _=>inferInstance):=fi25 (pi31 E) _
private lemma pd31:Val start (idxDec (I:=PortI E)) (a:=fun _=>DecidableEq (Port E)) (fun _=>inferInstance):=de25 (pi31 E) _
private lemma ma31:Val m31c Marker (fun x=>Fin x.2):=(im m31c Marker).val
private lemma mf31:Val m31c (idxFin (I:=Marker)) (a:=fun x=>Fintype (Fin x.2)) (fun _=>inferInstance):=fi25 ma31 _
private lemma md31:Val m31c (idxDec (I:=Marker)) (a:=fun x=>DecidableEq (Fin x.2)) (fun _=>inferInstance):=de25 ma31 _
private abbrev pa31 {Γ:Type*} (C:Context Γ) (p:Prop)
 (d:Claim C p:=by
  constructor
  repeat' first
   | apply eqV|apply andV|apply negV|apply impV|apply propV|apply trueV|apply here|apply here1|apply here2
   | (solve|repeat' first|apply hereD|exact here|exact ma31|exact mf31|exact md31|exact pf31 _|exact pd31 _|apply backV|rfl)
   | apply constV|apply emptyV|apply pushV|apply typeV|apply dataD|apply mapV|apply mapV₂|apply vec31|apply fill31|rfl):=d
private abbrev pn31 (g:Pilot E):=ad start g (glImage24 ℝ constV (pf31 E) (pd31 E))
private lemma pz47:pad 0=0:=by
 refine (ask31 rk25 _).use ?_
 rintro ⟨_,r⟩
 funext i
 rcases i with a|b<;> rfl
def flash (x:Lights E):Glow:=pad (install E k x)
@[simp] theorem flash_norm (x:Lights E):hvnorm (flash E k x)=hvnorm x:=by
 rw [flash,pad_norm,install_norm]
@[simp] theorem flash_zero:flash E k 0=0:=by
 rw [flash,install_zero,pz47]
theorem flash_single (i:PortI E) (s:(fixed ℝ)):
  flash E k (hsingle i s)=hsingle (markCol (slot E k i)) s:=by
 rw [flash,install_single,pad_single]
def lit (i:Pixel E):Lights E:=
 hsingle (NSA.Lift.map (Sum.inl:Dot E→Port E) i) 1
theorem flash_lit (i:Pixel E):flash E k (lit E i)=beacon E i:=by
 rw [lit,flash_single,slot_active];rfl
theorem flash_add (x y:Lights E):flash E k (x+y)=flash E k x+flash E k y:=by
 unfold flash;rw [← pad_add]
 congr 1
 refine (pa31 (ad (ad (bed31 E k) x (HMatrix.vecImage ℝ constV)) y (HMatrix.vecImage ℝ constV)) _).use ?_
 rintro ⟨⟨⟨⟨_,m⟩,b⟩,x⟩,y⟩
 change Port E→ℝ at x y
 have t:=Berth.fill_add b x y 0 0
 rw [add_zero] at t
 exact t
theorem flash_smul (s:(fixed ℝ)) (x:Lights E):flash E k (s• x)=s• flash E k x:=by
 unfold flash;rw [← pad_smul]
 congr 1
 refine (pa31 (ad (ad (bed31 E k) s) x (HMatrix.vecImage ℝ constV)) _).use ?_
 rintro ⟨⟨⟨⟨_,m⟩,b⟩,s⟩,x⟩
 change Port E→ℝ at x
 change ℝ at s
 have t:=Berth.fill_smul b x s 0
 rw [mul_zero] at t
 exact t
def view (g:Pilot E) (x:Lights E):Lights E:=
 hmvec (htrans (hm g)) x
theorem swing_flash (g:Pilot E) (x:Lights E):
  swing (wide (hoist E k g)) (flash E k x)=flash E k (view E g x):=by
 rw [flash,swing_wide,hoist_trans_install];rfl
def sight (p:Harbor E) (x:Lights E):(fixed ℝ):=
 (im (ad (ad start p) x (HMatrix.vecImage ℝ constV)) _).pick (fun u=>SPD.eval u.1.2 u.2)
set_option maxHeartbeats 1200000 in
theorem view_sq (g:Pilot E) (x:Lights E):
  hvnorm (view E g x)^2=sight E (arrive E g) x:=by
 rw [hvnorm_sq]
 refine (pa31 (ad (pn31 E g) x (HMatrix.vecImage ℝ constV)) _).use ?_
 rintro ⟨⟨_,g⟩,x⟩
 change GL (Port E) ℝ at g
 change Port E→ℝ at x
 change (g.valᵀ*ᵥ x) ⬝ᵥ (g.valᵀ*ᵥ x)=((1:SPD (Port E)).pull (star g)).eval x
 rw [eval_pull,val_star,eval_one]
theorem Tracks.sail {t:(fixed ℝ)} {z:Pole} {x:Lights E} {g:Pilot E}
  (h:Tracks t z (flash E k x)) (f:Fair E g):
  Tracks t (pullPole (sail E k g) z) (flash E k (view E g x)):=by
 simpa only [swing_flash] using h.pull (realizes_sail E k f)
private lemma tl31:Val rk25 Tile (fun t=>t.2.Tile):=(im rk25 Tile).val
private lemma p47:Val rk25 Pole (fun t=>t.2.Tile→t.2.Col→ℤ):=
 ⟨fun h=>rep_arr (tl31.get h) (rep_arr (ci25.get h) (rep_std _ ℤ))⟩
private lemma gamma47:Val rk25 (Gamma E) (fun t=>Dot E→t.2.Tile→t.2.Col→ℤ):=
 ⟨fun h=>rep_arr (rep_std _ (Dot E)) (p47.get h)⟩
private abbrev gh47 (Γ:Gamma E):=ad rk25 Γ ⟨_,gamma47 E⟩
private lemma pi47:Val start (Pixel E) (fun _=>Dot E):=constV
private lemma pf47:Val start (idxFin (I:=Pixel E)) (a:=fun _=>Fintype (Dot E)) (fun _=>inferInstance):=fi25 (pi47 E) _
private lemma pd47:Val start (idxDec (I:=Pixel E)) (a:=fun _=>DecidableEq (Dot E)) (fun _=>inferInstance):=de25 (pi47 E) _
private abbrev ask47 {Γ:Type*} (C:Context Γ) (p:Prop)
 (d:Claim C p:=by
  constructor
  apply eqV
  repeat' first
   | apply pushV | apply emptyV
   | apply here | apply here1 | apply here2
   | (solve | repeat' first | apply hereD | exact here | exact pf47 _ | exact pd47 _ | exact tl31 | exact p47 | exact ci25 | exact cf25 | exact cd25 | apply backV | rfl)
   | apply constV | apply dataD | apply typeV | apply vec31 | apply fill31 | apply mapV | apply mapV₂ | rfl):=d
def tracePole (Γ:Gamma E) (x:(Arr (Pixel E) (fixed ℤ))):Pole:=
 (im (ad (gh47 E Γ) x (HMatrix.vecImage ℤ constV)) _ ⟨_,prev (prev p47)⟩).pick
  (fun t=>∑ i,t.2 i• t.1.2 i)
set_option maxHeartbeats 800000 in
theorem tracePole_single (Γ:Gamma E) (i:Pixel E):
  tracePole E Γ (hsingle i 1)=Γ i:=by
 refine (ask47 (ad (gh47 E Γ) i) _).use ?_
 rintro ⟨⟨⟨_,r⟩,g⟩,i⟩
 change Dot E at i
 change Dot E→ r.Tile→ r.Col→ ℤ at g
 simp [Pi.single_apply,ite_smul]
def starPixel (x:Dot E→ℤ):(Arr (Pixel E) (fixed ℤ)):=
 (im start _ (HMatrix.vecImage ℤ constV)).pick (fun _=>x)
def pixelVector (x:Dot E→ℤ):Port E→ℝ:=
 Sum.elim (fun i=>x i) 0
def stdLight (x:Port E→ℝ):Lights E:=
 (im start _ (HMatrix.vecImage ℝ constV)).pick (fun _=>x)
theorem stdLight_bound (x:Port E→ℝ):gg47 (2) (hvnorm (stdLight E x)) (1):=by
 have q:hvnorm (stdLight E x)=std (OAI.NumberTheory.RankCircuits.Grid.vnorm x):=
  (pa31 start _).use fun _=>rfl
 rw [q]
 exact grow_std _
private def pulse47 (Γ:Gamma E) (x:Dot E→ℤ) (s:Finset (Dot E)):Pole:=
 (im (gh47 E Γ) _ ⟨_,prev p47⟩).pick (fun t=>∑ i∈s,x i• t.2 i)
private lemma trace47 (Γ:Gamma E) (x:Dot E→ℤ):
  tracePole E Γ (starPixel E x)=pulse47 E Γ x Finset.univ:=
 (ask47 (gh47 E Γ) _).use fun _=>rfl
private lemma pzero47 (Γ:Gamma E) (x:Dot E→ℤ):pulse47 E Γ x ∅=0:=by
 apply arr_ext
 intro b
 have q:(0:Pole) b=0:=iconst_apply ..
 rw [q]
 refine (ask47 (ad (gh47 E Γ) b ⟨_,prev tl31⟩) _).use ?_
 rintro ⟨⟨⟨_,r⟩,g⟩,b⟩
 change Dot E→ r.Tile→ r.Col→ ℤ at g
 change r.Tile at b
 change (∑ i∈(∅:Finset (Dot E)),x i• g i) b=0
 simp
private lemma pack31 {f:Tile→ Col→ fixed ℤ} (h:Legal f) (b:Tile) (i:Col):
  ipack (fun t=>ipack (f t)) b i=f b i:=by
 have u:Legal (fun t=>ipack (f t)):=legal_fun fun I t g=>plot_ipack (legal_auto _ I) (legal_auto _ I) (h.map g)
 rw [ipack_apply u,ipack_apply (h.app (legal_auto b))]
private lemma ev31 (z:Pole):Legal (fun b i=>z b i):=by
 refine legal_fun fun I b e=>plot_fun fun J r i h=>?_
 exact ((((legal_ieval J).app (legal_auto Col J)).app (legal_auto (fixed ℤ) J)).app (((legal_ieval_const z).map e).reindex r)).app h
private lemma pa47 (z w:Pole) (b:Tile) (c:Col):(z+w) b c=z b c+w b c:=by
 refine pack31 (f:=fun b i=>z b i+w b i) ?_ b c
 refine legal_fun fun _ _ e=>plot_fun fun _ r _ h=>?_
 exact Lift.plot_map₂ (·+·) (((ev31 z).map (e.reindex r)).app h) (((ev31 w).map (e.reindex r)).app h)
private lemma ps47 (l:Hy ℤ) (z:Pole) (b:Tile) (c:Col):(l• z) b c=l*z b c:=by
 refine pack31 (f:=fun b i=>l*z b i) ?_ b c
 refine legal_fun fun _ _ e=>plot_fun fun J r _ h=>?_
 exact Lift.plot_map₂ (·*·) (legal_auto l J) (((ev31 z).map (e.reindex r)).app h)
set_option maxHeartbeats 900000 in
private lemma pin47 (Γ:Gamma E) (x:Dot E→ℤ) (i:Dot E) (s:Finset (Dot E)) (hi:i∉s):
  pulse47 E Γ x (insert i s)=std (x i)• Γ (std i)+pulse47 E Γ x s:=by
 apply arr_ext;intro b
 apply arr_ext;intro c
 rw [pa47,ps47]
 refine (ask47 (ad (ad (gh47 E Γ) b ⟨_,prev tl31⟩) c ⟨_,prev (prev ci25)⟩) _).use ?_
 rintro ⟨⟨⟨⟨_,r⟩,g⟩,b⟩,c⟩
 change Dot E→ r.Tile→ r.Col→ ℤ at g
 change r.Tile at b
 change r.Col at c
 change (∑ a∈insert i s,x a• g a) b c=x i*g i b c+(∑ a∈s,x a• g a) b c
 rw [Finset.sum_insert hi]
 simp
private lemma lightzero47:stdLight E 0=0:=(pa31 start _).use fun _=>rfl
private lemma la47 (x y:Port E→ℝ):
 stdLight E (x+y)=stdLight E x+stdLight E y:=(pa31 start _).use fun _=>rfl
private lemma ls47 (x:ℤ) (i:Dot E):
  stdLight E ((x:ℝ)• Pi.single (.inl i:Port E) 1)=((std x:Hy ℤ):Hy ℝ)• lit E (std i):=by
 rw [hintCast_std,←std_intCast]
 exact (pa31 start _).use fun _=>rfl
theorem Ready.trace_tracks {t:(fixed ℝ)} {Γ:Gamma E} (h:Ready E t Γ)
  (ht: |t| ≤ clockCap) (x:Dot E→ℤ):
  Tracks t (tracePole E Γ (starPixel E x)) (flash E k (stdLight E (pixelVector E x))):=by
 let v:Dot E→Port E→ℝ:=fun i=>Pi.single (.inl i:Port E) (1:ℝ)
 let w (s:Finset (Dot E)):=stdLight E (∑ i∈s,(x i:ℝ)• v i)
 have all (s:Finset (Dot E)):Tracks t (pulse47 E Γ x s) (flash E k (w s)):=by
  induction s using Finset.induction_on with
  | empty=>
   simp only [w,Finset.sum_empty,lightzero47,pzero47,flash_zero]
   exact Tracks.zero
  | @insert i s hi ih=>
   have e:w (insert i s)=((std (x i):Hy ℤ):Hy ℝ)• lit E (std i)+w s:=by
    unfold w v
    rw [Finset.sum_insert hi,la47,ls47]
   rw [pin47 E Γ x i s hi,e,flash_add,flash_smul,flash_lit]
   refine ((h.tracks ht (std i)).smul (std (x i)) ?_).add ih
   rw [hintCast_std,←std_intCast]
   exact gS.mod_std _
 have d:pixelVector E x= ∑ i,(x i:ℝ)• v i:=by
  ext (i|i)<;> simp [pixelVector,v,Finset.sum_apply,Pi.single_apply]
 rw [d,trace47]
 exact all Finset.univ
end OAI.NumberTheory.RankCircuits.Igneous.Freeze
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal
open EC
namespace Rain
variable {E:Env} {J:Job E} (r:Rain J)
variable {P Q A:Pt}
lemma dry_ne (h:(E.rho r.w) P= 1):P≠ 0:=by
 intro e
 rw [e,OAI_S2Pin.NumberTheory.RankCircuits.EC.Model.rho_zero] at h
 exact zero_ne_one h
lemma dry_plus (hp:(E.rho r.w) P< 1) (hq:(E.rho r.w) Q= 1):(E.rho r.w) (P+ Q)= 1:=by
 refine le_antisymm ((OAI_S2Pin.NumberTheory.RankCircuits.EC.Model.rho_ultra E.toModel r.w P Q).trans (max_le hp.le hq.le)) ?_
 by_contra! bad
 have w:=OAI_S2Pin.NumberTheory.RankCircuits.EC.Model.rho_ultra E.toModel r.w (-P) (P+Q)
 rw [neg_add_cancel_left,OAI_S2Pin.NumberTheory.RankCircuits.EC.Model.rho_neg,hq] at w
 exact (max_lt hp bad).not_ge w
lemma chord (hp:(E.rho r.w) P= 1) (hq:(E.rho r.w) Q= 1):
  (r.w.v) (E.T.x P- E.T.x Q)= (E.rho r.w) (P+Q)* (E.rho r.w) (P-Q):=by
 simpa [show ∀ R,E.delta r.w R= (E.rho r.w) R from E.delta_good _ r.good,hp,hq]
  using E.chordal r.w (r.dry_ne hp) (r.dry_ne hq)
lemma slope (hp:(E.rho r.w) P= 1) (hq:(E.rho r.w) Q= 1) (hs:(E.rho r.w) (P+Q)= 1):
  (r.w.v) (E.T.slope P Q)≤ 1:=by
 have d:=OAI_S2Pin.NumberTheory.RankCircuits.EC.Model.slope_exact E.toModel r.w hp hq (r.dry_ne hs)
 rw [hs,mul_one] at d
 exact le_trans (le_max_right _ _) d.le
def Star (_:Rain J) (A:Pt):=A∈ grid J.d∧ A≠ 0
variable {r}
lemma Star.dry (h:r.Star A):(E.rho r.w) A= 1:=
 r.dry (gridL ⟨_,h.1⟩) h.2
lemma Star.twice (h:r.Star A):r.Star (A+A):=by
 refine ⟨(grid _).add_mem h.1 h.1,fun e=> h.2 ?_⟩
 exact Sheet.common_zero (mem_grid.mp h.1) (show (2:ℕ)• A= 0 by simpa [two_smul])
  J.d_odd.coprime_two_right
variable (r)
lemma star_exists: ∃ A,r.Star A:=by
 have:Nontrivial (Grid J.d):=Fintype.one_lt_card_iff_nontrivial.mp (by
  rw [Grid.card]
  exact one_lt_pow₀ (lt_of_lt_of_le (by decide) J.d_large) (by decide))
 obtain ⟨x,hx⟩:=exists_ne (0:Grid J.d)
 exact ⟨x.val,x.property,fun e=> hx (Subtype.ext e)⟩
def beacon:Pt:=r.star_exists.choose
lemma beacon_star:r.Star r.beacon:=r.star_exists.choose_spec
def l (_:Rain J) (A t:Pt):=E.T.x (t+A)- E.T.x A
def key (A t:Pt):=r.l A t/ r.s^8
abbrev sky:Set Pt:={P | (E.rho r.w) P< 1}
variable {r}
lemma ell_xy (h:(E.rho r.w) A= 1):
  E.T.Ell r.sky (fun t=> E.T.x (t+A))∧ E.T.Ell r.sky (fun t=> E.T.y (t+A)):=by
 let g: ∀ x:Pt,x∈ {p | p≠ 0}→ x≠ 0:=fun _ hx=> hx
 let add: ∀ t∈ r.sky,t+A∈ {p | p≠ 0}:=
  fun _ ht=> r.dry_ne (r.dry_plus ht h)
 exact ⟨(E.T.ell_x g).translate A add,(E.T.ell_y g).translate A add⟩
lemma dry_xy (h:(E.rho r.w) A= 1):
  r.Drop (fun t=> E.T.x (t+A))∧ r.Drop (fun t=> E.T.y (t+A)):=by
 have sub:r.wet⊆ r.sky:=fun _=> r.in_disk
 exact ⟨⟨(ell_xy h).1.restrict sub,fun _ ht=>
  ((OAI_S2Pin.NumberTheory.RankCircuits.EC.Model.xy_int E.toModel) r.w (r.dry_plus (sub ht) h)).1⟩,
  ⟨(ell_xy h).2.restrict sub,fun _ ht=>
    ((OAI_S2Pin.NumberTheory.RankCircuits.EC.Model.xy_int E.toModel) r.w (r.dry_plus (sub ht) h)).2⟩⟩
lemma Star.l_eq (h:r.Star A) (hp:(E.rho r.w) P< 1):(r.w.v) (r.l A P)= (E.rho r.w) P:=by
 rw [l,r.chord (r.dry_plus hp h.dry) h.dry,add_sub_cancel_right,add_assoc,r.dry_plus hp h.twice.dry,one_mul]
lemma Star.ell_l (h:r.Star A):E.T.Ell r.sky (r.l A):=
 (ell_xy h.dry).1.sub (E.T.ell_const _)
lemma Star.drop_l (h:r.Star A):r.Drop (r.l A):=
 ⟨h.ell_l.restrict (fun _=> r.in_disk),fun _ hp=>
   (h.l_eq (r.in_disk hp)).le.trans (r.in_disk hp).le⟩
lemma ell_scale {s} {f} (hf:E.T.Ell s f) (c:ℂ):
  E.T.Ell s (fun t=> f t/ c):=by
 simp_rw [div_eq_mul_inv]; exact hf.mul (E.T.ell_const _)
lemma Star.key (h:r.Star A):r.Tap (r.key A):=
 ⟨ell_scale h.drop_l.ell _,fun _ hp=> by
   rw [Rain.key,map_div₀,map_pow,h.l_eq (r.in_disk hp)]⟩
lemma Star.l_surj (h:r.Star A) {x} (hx:(r.w.v) x< 1):
   ∃ P,(E.rho r.w) P= (r.w.v) x∧ r.l A P= x:=by
 obtain ⟨B,nb,xb⟩:=E.T.x_surj (x+E.T.x A)
 have db:(E.rho r.w) B= 1:=(OAI_S2Pin.NumberTheory.RankCircuits.EC.Model.rho_eq_one E.toModel r.w B).mpr ⟨nb,by
   rw [xb]
   exact (show (r.w.v) (x+ E.T.x A)≤ max (r.w.v x) (r.w.v (E.T.x A)) from
    Mist.Ultra.na _ _).trans (max_le hx.le (OAI_S2Pin.NumberTheory.RankCircuits.EC.Model.xy_int E.toModel r.w h.dry).1)⟩
 suffices ∃ P,(E.rho r.w) P< 1∧ r.l A P= x by
   obtain ⟨P,hp,rfl⟩:=this
   exact ⟨P,(h.l_eq hp).symm,rfl⟩
 have d:=r.chord db h.dry
 rw [xb,add_sub_cancel_right] at d
 rcases lt_or_ge ((E.rho r.w) (B-A)) 1 with y|y
 · exact ⟨_,y,by simp [l,xb]⟩
 refine ⟨-(B+A), ?_, ?_⟩
 · rw [OAI_S2Pin.NumberTheory.RankCircuits.EC.Model.rho_neg]
   by_contra! bad
   rw [d] at hx
   exact hx.not_ge (one_le_mul_of_one_le_of_one_le bad y)
 rw [l,show-(B+A)+A= -B by abel]
 simp [xb]
lemma Star.deep_surj (h:r.Star A) {x} (hx:(r.w.v) x≤ (r.w.v r.s)^ 16):
  ∃ P,r.Deep P∧ r.l A P= x:=by
 obtain ⟨P,d,e⟩:=h.l_surj (x:=x) (hx.trans_lt (pow_lt_one₀ r.small.1.le r.small.2 (by decide)))
 exact ⟨P,d.le.trans hx,e⟩
end Rain
end OAI.NumberTheory.RankCircuits.Crystal
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof
open NumberField Filter Spectrum
open scoped Topology
variable {K:Type} [Field K] [NumberField K] {S:Scene} {α β:Type}
variable {p:Nat.Primes}
variable {P:Setup K S} {I J:Type}
namespace Fieldwork
lemma patch_norm (M:Model S (Cp p)) (F:Frame S) (x:M.A)
  (loc: ∀ r> (0:ℝ), ∃ b:Band,r∈ b∧ ‖M.act.e F (F.slab b) x‖ < 1)
  (b:Band): ‖M.act.e F (F.slab b) x‖ < 1:=by
 let good:={b:Band // ‖M.act.e F (F.slab b) x‖ < 1}
 have cover:Set.Icc b.a b.b⊆ ⋃ b:good,b.val.region:=by
  intro r hr
  obtain ⟨j,hj,h⟩:=loc r (b.pos.trans_le hr.1)
  exact Set.mem_iUnion.mpr ⟨⟨j,h⟩,hj⟩
 obtain ⟨δ,pos,g⟩:=lebesgue_number_lemma_of_metric isCompact_Icc
  (fun _=> isOpen_Ioo) cover
 refine M.act.mesh F (F.slab_cell b) ⟨b.a,b.b,subset_rfl⟩ x (half_pos pos)
  (fun y=> ‖y‖ < 1) (by simp) (fun _ _ i j=>
   (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt i j)) ?_
 rintro V cell sub ⟨q,qm⟩ c hc
 obtain ⟨⟨j,hj⟩,t⟩:=g q.fst ⟨(sub qm).1.le,(sub qm).2.le⟩
 have inc:V⊆ F.slab j:=fun r m=> t
  ((dist_triangle_right r.fst q.fst c).trans_lt
   ((add_lt_add (hc _ m) (hc _ qm)).trans_le (by linarith)))
 have lim:=(M.contraction F cell _).trans_lt hj
 rwa [M.act.inter F cell (F.slab_cell j),Set.inter_eq_left.mpr inc] at lim
def Distinct (f:J→ α→ 𝓞 K) (p:Nat.Primes):=
 ∀ v:FinEmb K p, ∀ x y,(∀ j, ‖v (f j x)- v (f j y)‖ < 1)→ x= y
lemma distinct_cofinite [Finite α] {f:J→ α→ 𝓞 K} (h:Separates f):
  ∀ᶠ p in cofinite,Distinct f p:=by
 have aux (x y:α):
    ∀ᶠ p in cofinite, ∀ v:FinEmb K p,(∀ j, ‖v (f j x)- v (f j y)‖ < 1)→ x= y:=by
  by_cases e:x= y
  · simp [e]
  have: ∃ j,(f j x:K)≠ f j y:=by
    by_contra! g
    exact e (h (funext (fun j=> Subtype.ext (g j))))
  obtain ⟨j,ne⟩:=this
  filter_upwards [(cofinite_finPlace _).mp ((cofinite_place _).mp
    (cofinite_abs_eq_one (sub_ne_zero.mpr ne)))] with p hp v lim
  have z: ‖v ((f j x:K)- f j y)‖ = 1:=hp v
  exact False.elim ((lim j).ne (by simpa using z))
 filter_upwards [eventually_all.mpr fun x=> eventually_all.mpr (aux x)] with p g
 exact fun v x y=> g x y v
lemma Distinct.hue {f:J→ α→ 𝓞 K} (h:Distinct f p) (σ:Gal(K/ℚ)):
  Distinct (fun j=> hue σ∘ f j) p:=
 fun v=> h (v.comp σ.toAlgHom.toRingHom)
variable [PrismAPI] [IsGalois ℚ K]
lemma small_patch {x:Desk P α} {b:Band} {f:α→ 𝓞 K}
  (tag:x.Tag b f) (u:Unram K p) (v:FinEmb K p) (F:Frame S)
  (j:ℤ) (fix:frobeniusAt v^ j= 1)
  (r:ℝ) (h:(p.val:ℝ)^j* r∈ b):
  let w:=x.world ⟨p,v⟩
  ∃ c:Band,r∈ c∧
   ‖w.M.act.e F (F.slab c) (w.x.val (fun i=> v (f i)))‖ < 1:=by
 intro w
 obtain ⟨a,inc,m⟩:=Band.exists_inside h
 have pos:=Model.scale_pos p j
 let c:=a.scale (((p.val:ℝ)^j)⁻¹)
 have cancel:c.scale ((p.val:ℝ)^j)= a:=by
  rw [← Band.scale_mul a pos (inv_pos.mpr pos),mul_inv_cancel₀ pos.ne',Band.scale_one]
 refine ⟨c,(c.mul_mem_scale pos r).mp (by rwa [cancel]), ?_⟩
 refine (Shadow.norm_tag (v:=v) u w F (F.slab_cell c) j 1 1 f ?_).trans_lt
  (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (by simpa using Shadow.toll_pos p j)))
 rw [dilate F _ pos,cancel,fix,mul_one]
 exact tag ⟨p,v⟩ F a inc
open Real
lemma extinct [Probing P] [WAPI] {x:Desk P α} {f:J→ α→ 𝓞 K}
   {d:Pitch} {t:I→ ℝ} (tag: ∀ i j,x.Tag (d.tube (t i)) (f j))
   (u:Unram K p) (sep:Distinct f p)
   (cover: ∀ z:ℝ, ∃ (i:I) (k:ℤ),
     z+ k*((Nat.card Gal(K/ℚ):ℝ)* PNT.logp p)∈ Set.Ioo (t i) (t i+d.δ)):
   x.e= 0:=by
 let v:FinEmb K p:=Classical.ofNonempty
 let w:=x.world ⟨p,v⟩
 let F:Frame S:=Classical.ofNonempty
 have:=x.finite
 refine Probing.quiet x ⟨p,v⟩ ?_
 refine World.Rules.quiet_mod (w:=w) (Probing.single x ⟨p,v⟩).forward
   (fun j a=> v (f j a)) (fun _ _=> finEmb_norm_le_one ..) F ?_ id (sep v)
 intro j b
 rw [World.N,Model.Symbol.eval,Model.Symbol.eval]
 apply patch_norm
 intro r pos
 obtain ⟨i,k,h⟩:=cover (log r)
 let l:=(Nat.card Gal(K/ℚ):ℤ)* k
 apply small_patch (tag i j) u v F l
 · simp [l,zpow_mul]
 · change exp (t i)< _∧ _< exp (t i+d.δ)
   have pp:=Model.scale_pos p l
   rw [← lt_log_iff_exp_lt (mul_pos pp pos),← log_lt_iff_lt_exp (mul_pos pp pos),
     log_mul pp.ne' pos.ne',log_zpow]
   rw [show (l:ℝ)*log p.val+ log r= log r+ k*((Nat.card Gal(K/ℚ):ℝ)* PNT.logp p) by
     dsimp [l,PNT.logp]; push_cast; ring]
   exact h
end Fieldwork
end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.QPrice
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
variable {S K:Type} [Field K] {v:AbsoluteValue K ℝ} {na:Bool} {k:ℝ}
 (p:QPrice S v na k)
open OAI.NumberTheory.ExtendedRiemannHypothesis.View (push)
variable {X I:Type} [Finite X] [Fintype I] {L:Layout S X} {s:Finset S}
lemma diagonal (hs:s.Nonempty) (t:I→ K):
   p.val (Layout.shared (Subtype.val:s→ S) I) (push (fun i _=> i) t)=
    soft (p.width s) (fun i=> scaleBot k (logBot (v (t i)))):=by
 classical
 have eq:push (fun i (_:s)=> i) t=
    ∑ i,fun x=> if x= fun _=> i then t i else 0:=by
   funext x
   simp [View.push_apply,eq_comm]
 rw [eq,p.direct hs]
 · simp only [p.val_delta_mul]
 · exact (Layout.supp_pi _).trans (Set.iUnion_subset fun i=>
    (Layout.supp_atom _ _).trans (Set.singleton_subset_iff.mpr i.property))
 · intro a ha i j x y h hx hy
   have ex:x= fun _=> i:=by by_contra n; exact hx (ite_eq_right n)
   have ey:y= fun _=> j:=by by_contra n; exact hy (ite_eq_right n)
   subst x y
   exact h ⟨a,ha⟩ rfl
lemma le_diagonal (hs:s.Nonempty) (f:I→ X) (t:I→ K)
   (h: ∀ a,a∉ s→ ∀ i j,t i≠ 0→ t j≠ 0→ L.rel a (f i) (f j)):
   p.val L (push f t)≤ soft (p.width s) (fun i=> scaleBot k (logBot (v (t i)))):=by
 rw [← p.diagonal hs]
 apply p.val_push_le_push
 intro a i j hi hj hr
 by_cases ha:a∈ s
 · obtain rfl:i= j:=hr ⟨a,ha⟩ rfl
   exact L.refl ..
 · exact h a ha i j hi hj
lemma diagonal_le (hs:s.Nonempty) (f:I→ X) (t:I→ K)
  (h: ∀ a∈ s, ∀ i j,t i≠ 0→ t j≠ 0→ L.rel a (f i) (f j)→ i= j):
  soft (p.width s) (fun i=> scaleBot k (logBot (v (t i))))≤ p.val L (push f t):=by
 rw [← p.diagonal hs]
 apply p.val_push_le_push
 intro a i j hi hj hr b e
 subst a
 exact h b b.property i j hi hj hr
lemma val_label (hs:s.Nonempty) (f:I→ X) (t:I→ K)
  (h: ∀ a i j,L.rel a (f i) (f j)↔ (a∈ s→ i= j)):
  p.val L (push f t)= soft (p.width s) (fun i=> scaleBot k (logBot (v (t i)))):=
 le_antisymm
  (p.le_diagonal hs _ _ fun a na i j _ _=> (h a i j).mpr (fun ha=> (na ha).elim))
  (p.diagonal_le hs _ _ fun a ha i j _ _ r=> (h a i j).mp r ha)
lemma val_uniform [Nonempty I] (hs:s.Nonempty) (f:I→ X)
  (h: ∀ a i j,L.rel a (f i) (f j)↔ (a∈ s→ i= j)):
  p.val L (push f (fun _=> 1))= ↑(p.width s* Real.log (Fintype.card I)):=by
 rw [p.val_label hs f _ h,soft_const]
 simp [scaleBot]
lemma val_atom (a:S) (T:I→ K):
  p.val (Layout.atom a I) T=
   soft (p.width {a}) (fun i=> scaleBot k (logBot (v (T i)))):=by
 simpa using p.val_label (L:=Layout.atom a I) (s:={a}) (by simp) id T (by simp)
lemma val_wire (a b:S) (X:Type) [Finite X] [Nonempty X]:
  p.val (Layout.wire a b X) (wire X K)= ↑(p.dist a b* Real.log (Nat.card X)):=by
 classical
 let:=Fintype.ofFinite X
 have h:wire X K= push (fun x=> (x,x)) (fun _=> 1):=by
  funext ⟨x,y⟩
  simp [View.push_apply,wire,ite_and]
 rw [h,dist_eq,Nat.card_eq_fintype_card]
 exact p.val_uniform (by simp) _ (by simp [Layout.wire,or_imp])
lemma width_mono {s t:Finset S} (h:s⊆ t):p.width s≤ p.width t:=by
 classical
 rcases s.eq_empty_or_nonempty with rfl | hs
 · rw [p.width_empty]
   exact p.width_nonneg _
 have:Nonempty (↥s):=hs.to_subtype
 have:Nonempty (↥t):=(hs.mono h).to_subtype
 rw [← mul_le_mul_iff_of_pos_right (Real.log_pos (show (1:ℝ)< Fintype.card Bool by simp)),
   ← WithBot.coe_le_coe, ← p.val_shared s Bool, ← p.val_shared t Bool,
   ← push_shared, ← push_shared]
 apply p.val_push_le_push
 intro a i j _ _ hr b e
 exact hr ⟨b,h b.property⟩ e
lemma dist_nonneg (a b:S):0≤ p.dist a b:=p.width_nonneg _
lemma dist_comm (a b:S):p.dist a b= p.dist b a:=by
 classical
 rw [dist_eq,dist_eq,Finset.pair_comm]
lemma val_sum_le (hs:s.Nonempty) (hL:L.supp⊆ s) {T:I→ X→ K}
  {b:WithBot ℝ} (h: ∀ i,p.val L (T i)≤ b):
  p.val L (∑ i,T i)≤ b+ ↑(p.width s* Real.log (Fintype.card I)):=
 (p.fold hs hL T).trans (soft_le_add_log_card (p.width_nonneg _) h)
lemma val_add_le (hs:s.Nonempty) (hL:L.supp⊆ s) (T U:X→ K):
  p.val L (T+ U)≤ max (p.val L T) (p.val L U)+ ↑(p.width s* Real.log 2):=by
 simpa [Fin.sum_univ_succ] using
  p.val_sum_le hs hL (T:= ![T,U]) (b:=max (p.val L T) (p.val L U))
   (by intro i; fin_cases i<;> simp)
lemma val_le_of_entry_le (hs:s.Nonempty) (hL:L.supp⊆ s)
  {T:X→ K} {b:WithBot ℝ} (h: ∀ x,scaleBot k (logBot (v (T x)))≤ b):
  p.val L T≤ b+ ↑(p.width s* Real.log (Nat.card X)):=by
 let:=Fintype.ofFinite X
 rw [Nat.card_eq_fintype_card]
 have h₁:=p.le_diagonal (L:=L) hs id T fun a ha _ _ _ _=>
  L.rel_of_notMem (fun h=> ha (hL h)) ..
 rw [View.push_id] at h₁
 exact h₁.trans (soft_le_add_log_card (p.width_nonneg _) h)
end OAI.NumberTheory.RankCircuits.QPrice
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Ballet
open NSA ScaleSeq Growth HX Square Assembly Pas Sticky St
open Prism (lane)
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {κH:HX.Sig G} {H:HX G κH} {t:Roof G} {w:Curve C H t}
 {V:C.Obj} {V' :HPrime→ H.Obj} {a:w.Bundle V V'}
variable {d:Recipe} {q:Strip} {ε:(fixed ℝ)}
variable {p:Play d q ε V} {z:G.R} {m K:ℝ}
open Arena
namespace Wide
variable (hv:Wide V)
include hv
variable (X Y X' Y' :V.Flag)
set_option synthInstance.maxSize 2048 in
lemma ntr:(X.prod Y).ntr= (X.ntr+ Y.ntr)/2:=by
 simp only [HX.Obj.Flag.ntr_eq,HX.Obj.Flag.tr_prod,hv.double, ← add_div]
 ring
set_option synthInstance.maxSize 2048 in
lemma npair:
  (X.prod Y).npair (X'.prod Y')= (X.npair X'+ Y.npair Y')/2:=by
 simp only [HX.Obj.Flag.npair_eq,HX.Obj.Flag.pair_prod,hv.double, ← add_div]
 ring
set_option synthInstance.maxSize 2048 in
lemma nd_sq:(X.prod Y).nd (X'.prod Y')^ 2= (X.nd X'^ 2+ Y.nd Y'^ 2)/2:=by
 simp only [HX.Obj.Flag.nd_sq,HX.Obj.Flag.d_sq_pair,HX.Obj.Flag.pair_prod,hv.double, ← add_div]
 ring
set_option synthInstance.maxSize 2048 in
lemma ntail_sq (a):
  (X.prod Y).ntail (X'.prod Y') a^ 2=
   (X.ntail X' a^ 2+ Y.ntail Y' a^ 2)/2:=by
 simp only [HX.Obj.Flag.ntail_sq,HX.Obj.Flag.tail_eq_val,HX.Obj.Flag.shift_prod,
  HX.Obj.Flag.sup_prod, ← HX.Obj.Flag.nd_sq]
 exact hv.nd_sq ..
set_option synthInstance.maxSize 2048 in
lemma seat_bound (Z:((OAI.NumberTheory.RankCircuits.HX.Obj.prod V V)).Flag):
  (Z.left.nd X^ 2+ Z.right.nd Y^ 2)/2≤ Z.nd (X.prod Y)^ 2:=by
 rw [← hv.nd_sq,HX.Obj.Flag.nd_sq,HX.Obj.Flag.nd_sq]
 refine div_le_div_of_nonneg_right ?_ (HX.Obj.volumeUnit_pos _).le
 simp only [HX.Obj.Flag.d_sq_pair,HX.Obj.Flag.pair_prod,
  HX.Obj.Flag.pair_self_left_right]
 have h:=Z.pair_left_right (X.prod Y)
 rw [HX.Obj.Flag.left_prod,HX.Obj.Flag.right_prod] at h
 linear_combination 2*h
set_option synthInstance.maxSize 2048 in
lemma span {X Y X' Y' :V.Flag} {r:ℝ} (x:Span X X' r) (y:Span Y Y' r):
  Span (X.prod Y) (X'.prod Y') r:=by
 apply Capped.root x.nn
 rw [hv.nd_sq]
 have k:=((x.cap.square (X.unitPt.d_nonneg _)).add
  (y.cap.square (Y.unitPt.d_nonneg _))).div (show (0:ℝ)≤ 2 by norm_num)
 rw [EmbedStd.ofNat,show (r^2+r^2)/2=r^2 by ring] at k
 exact k
end Wide
set_option synthInstance.maxSize 2048 in
lemma Jog.prod {X Y X' Y' :V.Flag} {r:ℝ} (x:Jog X X' r) (y:Jog Y Y' r):
   Jog (X.prod Y) (X'.prod Y') r:=
 ⟨x.nn,⟨fun u=> HX.Obj.Flag.Duo.mono (x.2.cut u) (y.2.cut u),
   fun u=> HX.Obj.Flag.Duo.mono (x.2.back u) (y.2.back u)⟩⟩
section
variable (M:V.Aut) (X Y:V.Flag)
set_option synthInstance.maxSize 2048 in
lemma move_pair:(M.move X).npair (M.move Y)= X.npair Y:=
 by rw [HX.Obj.Flag.npair_eq,M.pair_move,X.npair_eq]
set_option synthInstance.maxSize 2048 in
lemma move_nd:(M.move X).nd (M.move Y)= X.nd Y:=by
 apply (sq_eq_sq₀ (Pt.d_nonneg ..) (Pt.d_nonneg ..)).mp
 simp only [HX.Obj.Flag.nd_sq,HX.Obj.Flag.d_sq_pair,M.pair_move]
set_option synthInstance.maxSize 2048 in
lemma move_ntr:(M.move X).ntr= X.ntr:=by simp [HX.Obj.Flag.ntr_eq]
set_option synthInstance.maxSize 2048 in
lemma move_ntail_sq (u):(M.move X).ntail (M.move Y) u^ 2= X.ntail Y u^ 2:=by
 rw [HX.Obj.Flag.ntail_sq,HX.Obj.Flag.ntail_sq,HX.Obj.Flag.tail_eq_val,
  ← M.move_shift, ← M.move_sup, ← HX.Obj.Flag.nd_sq,move_nd,
  HX.Obj.Flag.tail_eq_val,HX.Obj.Flag.nd_sq]
set_option synthInstance.maxSize 2048 in
lemma Span.move {X Y:V.Flag} {r} (x:Span X Y r):Span (M.move X) (M.move Y) r:=by
 rw [Span,move_nd]
 exact x
end
namespace Play
variable (p:Play d q ε V) (j:ℕ) (F G' :Bin→ V.Flag)
set_option synthInstance.maxSize 2048 in
def duet:((OAI.NumberTheory.RankCircuits.HX.Obj.prod V V)).Flag:=
 couple fun i=> (p.M (reg j i)).move (F i)
set_option synthInstance.maxSize 2048 in
lemma duet_change {F G' :Bin→ V.Flag} (h: ∀ i,F i= G' i):
 p.duet j F= p.duet j G' :=by rw [funext h]
set_option synthInstance.maxSize 2048 in
lemma duet_zero:p.duet j (fun _=> 0)= 0:=by simp [duet,couple]
set_option synthInstance.maxSize 2048 in
lemma duet_add:p.duet j F+ p.duet j G'= p.duet j (fun i=> F i+ G' i):=
 by simp [duet,couple,HX.Obj.Flag.add_prod]
set_option synthInstance.maxSize 2048 in
lemma duet_scale (r:ℝ):
  (p.duet j F).scale (std r) (G.mod_std r)= p.duet j (fun i=> (F i).scale (std r) (G.mod_std r)):=
 by simp [duet,couple,HX.Obj.Flag.scale_prod]
set_option synthInstance.maxSize 2048 in
lemma duet_inf:p.duet j F⊓ p.duet j G'= p.duet j (fun i=> F i⊓ G' i):=
 by simp [duet,couple,HX.Obj.Flag.inf_prod]
set_option synthInstance.maxSize 2048 in
lemma duet_sup:p.duet j F⊔ p.duet j G'= p.duet j (fun i=> F i⊔ G' i):=
 by simp [duet,couple,HX.Obj.Flag.sup_prod]
set_option synthInstance.maxSize 2048 in
lemma duet_seg (r):
  (p.duet j F).seg (p.duet j G') r= p.duet j (fun i=> (F i).seg (G' i) r):=
 by simp [duet,couple,HX.Obj.Flag.seg_prod]
set_option synthInstance.maxSize 2048 in
lemma duet_pair (hv:Wide V):(p.duet j F).npair (p.duet j G')=
  ((F .main).npair (G' .main)+ (F .store).npair (G' .store))/2:=
 by rw [duet,duet,couple,couple,hv.npair,move_pair,move_pair]
set_option synthInstance.maxSize 2048 in
lemma duet_ntr (hv:Wide V):(p.duet j F).ntr=
  ((F .main).ntr+ (F .store).ntr)/2:=
 by rw [duet,couple,hv.ntr,move_ntr,move_ntr]
set_option synthInstance.maxSize 2048 in
lemma duet_nd_sq (hv:Wide V):(p.duet j F).nd (p.duet j G')^ 2=
  ((F .main).nd (G' .main)^2+ (F .store).nd (G' .store)^2)/2:=
 by rw [duet,duet,couple,couple,hv.nd_sq,move_nd,move_nd]
variable {F G'}
set_option synthInstance.maxSize 2048 in
lemma duet_span (hv:Wide V) {r} (h: ∀ i,Span (F i) (G' i) r):
  Span (p.duet j F) (p.duet j G') r:=
 hv.span ((h _).move _) ((h _).move _)
set_option synthInstance.maxSize 2048 in
lemma duet_jog {r} (h: ∀ i,Jog (F i) (G' i) r):
 Jog (p.duet j F) (p.duet j G') r:=((h _).move _).prod ((h _).move _)
set_option synthInstance.maxSize 2048 in
lemma duet_jog₀ {r} (h: ∀ i,Jog (F i) 0 r):
 Jog (p.duet j F) 0 r:=p.duet_zero j ▸ p.duet_jog j h
set_option synthInstance.maxSize 2048 in
lemma duet_uitail (hv:Wide V) (h: ∀ i,(F i).unitPt.UITail (G' i).unitPt):
  (p.duet j F).unitPt.UITail (p.duet j G').unitPt:=by
 intro u lo hu
 have s:(p.duet j F).ntail (p.duet j G') (-u)^ 2=
   ((F .main).ntail (G' .main) (-u)^2+ (F .store).ntail (G' .store) (-u)^2)/2:=
  by rw [duet,duet,couple,couple,hv.ntail_sq,move_ntail_sq,move_ntail_sq]
 have sqsmall {a:G.R} (e:Much 2 a 1):Much 2 (a^2) 1:=by
  rw [sq]
  exact Much.mul_bounded e (Much.grow e)
 have i:=Much.add (sqsmall (h .main lo hu)) (sqsmall (h .store lo hu))
 have l:Much 2 ((p.duet j F).ntail (p.duet j G') (-u)^2) 1:=by
  rw [s]
  refine Grow.trans_much (Grow.of_abs_le ?_) i
  rw [abs_div,abs_of_pos (show (0:G.R)<2 from zero_lt_two)]
  exact div_le_self (abs_nonneg _) one_le_two
 intro f
 apply l
 rw [sq]
 simpa only [one_mul] using Grow.mul f f
set_option synthInstance.maxSize 2048 in
lemma duet_ui (hv:Wide V) (h: ∀ i,(F i).unitPt.UI (G' i).unitPt):
   (p.duet j F).unitPt.UI (p.duet j G').unitPt:=
 ⟨p.duet_uitail j hv (fun i=> (h i).pos),p.duet_uitail j hv (fun i=> (h i).neg)⟩
end Play
end OAI.NumberTheory.RankCircuits.Ballet
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Ballet
open NSA ScaleSeq Growth HX Square Assembly Pas Sticky St
open Prism (lane)
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {κH:HX.Sig G} {H:HX G κH} {t:Roof G} {w:Curve C H t}
 {V:C.Obj} {V' :HPrime→ H.Obj} {a:w.Bundle V V'}
variable {d:Recipe} {q:Strip} {ε:(fixed ℝ)}
variable {p:Play d q ε V} {z:G.R} {m K:ℝ}
open Arena
set_option synthInstance.maxSize 2048 in
structure Across (x:G.R) (f:lane→ G.R):Prop where
 reg:Legal f
 mean:OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (2) (x) (ravg f)
namespace Across
variable {x y:G.R} {f g:lane→ G.R}
set_option synthInstance.maxSize 2048 in
lemma mk' (l:Legal f) (h:OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (z) (x) (ravg f)):Across x f:=
 ⟨l,fun e=> h (Grow.weaken e)⟩
set_option synthInstance.maxSize 2048 in
lemma const (x:G.R):Across x (fun _=> x):=⟨legalK x,by rw [ravg_const (I:=lane) x]; exact AlmostEq.refl x⟩
set_option synthInstance.maxSize 2048 in
lemma add (a:Across x f) (b:Across y g):
  Across (x+y) (fun i=> f i+ g i):=by
 have l:=a.reg; have l' :=b.reg
 exact ⟨legal_fun fun _ _ i=> (Scale.legal_add.map (l.map i)).app (l'.map i),
  by rw [ravg_add l l']; exact AlmostEq.add a.mean b.mean⟩
set_option synthInstance.maxSize 2048 in
lemma sub (a:Across x f) (b:Across y g):
  Across (x-y) (fun i=> f i- g i):=by
 have l:=a.reg; have l' :=b.reg
 exact ⟨legal_fun fun _ _ i=> (Scale.legal_sub.map (l.map i)).app (l'.map i),
  by rw [ravg_sub l l']; exact AlmostEq.sub a.mean b.mean⟩
set_option synthInstance.maxSize 2048 in
lemma mul (a:Across x f) (c:G.R) (b:OAI.NumberTheory.RankCircuits.Growth.Grow (2) (c) (1):=by grind):
  Across (c*x) (fun i=> c* f i):=by
 have l:=a.reg
 exact ⟨legal_fun fun J _ i=> (Scale.legal_mul.map (legal_auto c J)).app (l.map i),
  by rw [ravg_mul _ l]; exact AlmostEq.mul_left a.mean b⟩
set_option synthInstance.maxSize 2048 in
lemma bound (a:Across x f) (h: ∀ i,OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (2) (f i) (y)):OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (2) (x) (y):=by
 obtain ⟨i,m⟩:=a.reg.exists_max
 have l:ravg f≤ ravg (fun _:lane=> f i):=ravg_mono (I:=lane) (h:=fun _=> f i) a.reg (legalK (f i)) m
 rw [ravg_const (I:=lane) (f i)] at l
 exact AlmostLE.trans (AlmostEq.le a.mean) (AlmostLE.trans (AlmostLE.of_le l) (h i))
set_option synthInstance.maxSize 2048 in
lemma eq (a:Across x f) (h: ∀ i,OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (2) (f i) (y)):OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (2) (x) (y):=by
 refine AlmostLE.antisymm (a.bound fun i=> AlmostEq.le (h i)) ?_
 have m:=((const y).sub a).bound (y:=0) (fun i=> by
  change Much 2 (max (y-f i-0) 0) 1
  rw [sub_zero]
  exact AlmostEq.le (AlmostEq.symm (h i)))
 change Much 2 (max (y-x-0) 0) 1 at m
 rw [sub_zero] at m
 exact m
set_option synthInstance.maxSize 2048 in
lemma tiny (a:Across x f) (h: ∀ i,OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (f i) (1)):OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (x) (1):=by
 have m:=a.eq (y:=0) fun i=> by
  change Much 2 (f i-0) 1
  rw [sub_zero]; exact h i
 change Much 2 (x-0) 1 at m
 rw [sub_zero] at m
 exact m
set_option synthInstance.maxSize 2048 in
lemma cmp (a:Across x f) (b:Across y g) (h: ∀ i,OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (2) (f i) (g i)):OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (2) (x) (y):=
 (a.sub b).tiny h
end Across
set_option synthInstance.maxSize 2048 in
def Shows (p:Play d q ε V) (z:G.R) (X:V.Flag) (f:lane→ V.unitView.Pt):=
 Parcel z p.b X.unitPt f
set_option synthInstance.maxSize 2048 in
lemma unit_shift (X:V.Flag) (r:ℝ):
  (X.shift (std r) (G.mod_std r)).unitPt= X.unitPt.shift (G.ofReal r):=by
 rw [X.unitPt_shift (G.mod_std r),Scale.res_std]
namespace Shows
variable {X Y:V.Flag} {f g:lane→ V.unitView.Pt}
variable (x:Shows p z X f)
include x
set_option synthInstance.maxSize 2048 in
lemma parcel:Parcel z p.b X.unitPt f:=x
set_option synthInstance.maxSize 2048 in
lemma bound: ∃ r,OAI.NumberTheory.RankCircuits.Growth.Grow (z) (r) (1)∧ X.unitPt.box r:=by
 obtain ⟨P,t,e,-⟩:=x
 rw [e]
 exact t.bound _
set_option synthInstance.maxSize 2048 in
lemma tr:Across X.ntr (fun i=> (f i).tr):=by
 have l:=x.parcel.reg
 exact Across.mk' (legal_fun fun J _ i=>
  (Pt.legal_tr.map (legal_auto V.unitView J)).app (l.map i)) x.parcel.tr
set_option synthInstance.maxSize 2048 in
lemma scale (r:ℝ):
  Shows p z (X.scale (std r) (G.mod_std r)) (fun i=> G.ofReal r• f i):=by
 rw [Shows,unit_scale]
 exact x.parcel.smul (Grow.weaken (HasSt.of_up r:HasSt (G.ofReal r) r).bdd)
set_option synthInstance.maxSize 2048 in
lemma shift (r:ℝ):
  Shows p z (X.shift (std r) (G.mod_std r)) (fun i=> (f i).shift (G.ofReal r)):=by
 rw [Shows,unit_shift]
 exact x.parcel.shift (Grow.weaken (HasSt.of_up r:HasSt (G.ofReal r) r).bdd)
variable (y:Shows p z Y g)
include y
set_option synthInstance.maxSize 2048 in
lemma add:Shows p z (X+Y) (fun i=> f i+ g i):=by
 rw [Shows,X.unitPt_add]; exact x.parcel.add y.parcel
set_option synthInstance.maxSize 2048 in
lemma sup:Shows p z (X⊔Y) (fun i=> f i⊔ g i):=by
 rw [Shows,X.unitPt_sup]; exact x.parcel.sup y.parcel
set_option synthInstance.maxSize 2048 in
lemma inf:Shows p z (X⊓Y) (fun i=> f i⊓ g i):=by
 rw [Shows,X.unitPt_inf]; exact x.parcel.inf y.parcel
set_option synthInstance.maxSize 2048 in
lemma seg (r:ℝ):
  Shows p z (X.seg Y (std r)) (fun i=> (f i).seg (g i) (G.ofReal r)):=by
 rw [Shows,unit_seg]
 exact x.parcel.seg y.parcel _
set_option synthInstance.maxSize 2048 in
lemma pair:Across (X.npair Y) (fun i=> (f i).pair (g i)):=by
 have l:=x.parcel.reg; have l' :=y.parcel.reg
 exact Across.mk' (legal_fun fun J _ i=>
  ((Pt.legal_pair.map (legal_auto V.unitView J)).app (l.map i)).app (l'.map i)) (x.parcel.pair y.parcel)
set_option synthInstance.maxSize 2048 in
lemma sq:Across (X.nd Y^ 2) (fun i=> ((f i).d (g i))^ 2):=by
 have l:=x.parcel.reg; have l' :=y.parcel.reg
 exact Across.mk' (legal_fun fun J _ i=>
  (Scale.legal_pow 2).map (((Pt.legal_d.map (legal_auto V.unitView J)).app (l.map i)).app (l'.map i))) (x.parcel.d_sq y.parcel)
set_option synthInstance.maxSize 2048 in
lemma tail_sq (u:G.R) (hu:OAI.NumberTheory.RankCircuits.Growth.Grow (z) (u) (1)):
  Across (X.ntail Y u^ 2) (fun i=> ((f i).tail (g i) u)^ 2):=by
 have l:=x.parcel.reg; have l' :=y.parcel.reg
 exact Across.mk' (legal_fun fun J _ i=>
  (Scale.legal_pow 2).map ((((Pt.legal_tail.map (legal_auto V.unitView J)).app (l.map i)).app (l'.map i)).app (legal_auto u J))) (x.parcel.tail_sq y.parcel hu)
set_option synthInstance.maxSize 2048 in
lemma span {r:ℝ} (h: ∀ i,Capped ((f i).d (g i)) r):Span X Y r:=by
 let i:lane:=Classical.ofNonempty
 apply Capped.root ((h i).down (AlmostLE.of_le ((f i).d_nonneg _))).nonneg
 exact (x.sq y).bound (y:=G.ofReal (r^2)) (fun j=> (h j).square ((f j).d_nonneg _))
set_option synthInstance.maxSize 2048 in
lemma same (h: ∀ i,f i= g i):Span X Y 0:=
 x.span y fun i=> by rw [h,Pt.d_self]; exact .zero
set_option synthInstance.maxSize 2048 in
lemma uitail (h: ∀ i,(f i).UITail (g i)):X.unitPt.UITail Y.unitPt:=by
 intro u un ui
 by_cases hu:OAI.NumberTheory.RankCircuits.Growth.Grow (z) (u) (1)
 · have m:Grow z (-u) 1:=Grow.trans (Grow.of_abs_le (abs_neg u).le) hu
   have s:=(x.tail_sq y (-u) m).tiny fun i=> by
    rw [pow_two]
    exact Much.mul_bounded (h i un ui) (Much.grow (h i un ui))
   intro e
   apply s
   rw [pow_two]
   simpa only [one_mul] using Grow.mul e e
 · obtain ⟨a,ba,xa⟩:=x.bound
   obtain ⟨b,bb,yb⟩:=y.bound
   have c:a+b≤ u:=by
    by_contra! e
    apply hu
    refine Grow.trans (Grow.of_abs_le ?_) (Grow.add ba bb)
    rw [abs_of_nonneg un]
    exact e.le.trans (le_abs_self _)
   rw [Pt.box.tail_zero xa yb (show a+b+ -u≤ 0 by linarith only [c])]
   exact fun e=> one_ne_zero (Grow.eq_zero e)
set_option synthInstance.maxSize 2048 in
lemma ui (h: ∀ i,(f i).UI (g i)):X.unitPt.UI Y.unitPt:=
 ⟨x.uitail y fun i=> (h i).pos,y.uitail x fun i=> (h i).neg⟩
end Shows
end OAI.NumberTheory.RankCircuits.Ballet
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Glaze
open Real EC Spectral
variable {E:Env} {J:Job E} {m c:ℕ}
def compressGrid (e:J.d= m*c) (x:Grid J.d):Grid m:=
 ⟨c• (x:Pt),mem_grid.mpr (by rw [←mul_smul, ←e,Grid.val_killed])⟩
def subBow (h:m∣ J.d):Bichar (Grid m) J.K where
 toFun x y:=⟨_,J.chi_mem (h.trans (J.d_dvd.trans J.main_dvd)) x y⟩
 nz x y e:=(Grid.chi m).nz x y (congrArg J.incl e)
 left _ _ _:=J.incl.injective ((Grid.chi m).left ..)
 right _ _ _:=J.incl.injective ((Grid.chi m).right ..)
lemma incl_subBow (h:m∣ J.d) (x y:Grid m):
 J.incl (subBow h x y)= Grid.chi m x y:=rfl
variable [NeZero m]
lemma subBow_perfect (h:m∣ J.d):(subBow h).Perfect where
 self x:=J.incl.injective ((Grid.perfect _).self x)
 detect x p:=(Grid.perfect _).detect x fun y=> congrArg J.incl (p y)
omit [NeZero m] in
lemma subBow_compress (e:J.d= m*c) (h:m∣ J.d) (x:Grid J.d) (y:Grid m):
  subBow h (compressGrid e x) y= J.bow x (Grid.inc h y):=by
 apply J.incl.injective
 have g:pr (c• (x:Pt).up)= (compressGrid e x:Pt):=by rw [map_nsmul,pr_up]; rfl
 rw [incl_subBow,J.incl_bow,Grid.chi_eq g (pr_up y),Grid.chi_def,phase.nsmul_right, ←pow_mul,
  show c*(m*2)=J.d*2 by rw [e]; ring]
 rfl
lemma kernel_axis (h:m∣ J.d) (g:Arch J.K) (f:Grid m→ J.K) (x y:Grid m):
  g (kern (subBow h) f (y-x))=
   (Fintype.card (Grid m):ℂ)⁻¹* J.arch g (EC.fourier (fun p=> J.incl (f p)) (x-y)):=by
 rw [kern,map_div₀,map_natCast,← inv_mul_eq_div, ←J.arch_incl g,
  map_sum]
 simp only [map_mul,incl_subBow]
 have mirror p:Grid.chi m (y-x) p= Grid.chi m p (x-y):=by
  rw [←neg_sub x y,Bichar.neg_left,Grid.chi_swap,inv_inv]
 simp only [mirror,EC.fourier]
def beam (h:m∣ J.d) (g:Arch J.K) (f:Grid m→ J.K):
  Matrix (Grid m) (Grid m) ℂ:=
 Matrix.of fun x y=> g (kern (subBow h) f (y-x))
lemma beam_lantern [DecidableEq (Grid m)] (h:m∣ J.d) (g:Arch J.K) (f:Grid m→ J.K)
   {N d:ℕ} (np:100≤ N) (gap:2*(E.Cgeo:ℝ)^3< N)
   (loc:E.T.Localizes d (fun p=> J.incl (f p))) (dlo:d≤ 4)
   {u:ℝ} (up:1≤ u) (size:(m:ℝ)^2≤ exp u) (bd: ∀ p, ‖g (f p)‖ ≤ exp u)
   (k:ℕ) (klo:k≤ N) (tiny:4*(k+1)*(u+u)≤ (N:ℝ)^2):
   Lantern (20*(k+1)*(u+u)) (1/(N:ℝ)) (-((N:ℝ)^2)/4)
     (fun i j=> square N (E.auto (J.arch g)) i= square N (E.auto (J.arch g)) j)
     (beam h g f^ k):=by
 refine diffraction _ _ np gap loc dlo _ (kernel_axis h g f) (by linarith) ?_
   (size.trans (exp_le_exp.mpr (by linarith))) k klo tiny
 refine Guard.dense (fun i j=> ?_) (by linarith) ?_
 swap
 · rw [Nat.card_eq_fintype_card,Grid.card,Nat.cast_pow]; exact size
 exact kern_arch (subBow h) (NumberField.place g) (by intro n; change ‖g n‖ = _; simp) bd _
end OAI.NumberTheory.RankCircuits.Glaze
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Glaze
open Real EC Spectral Classical Igneous
private lemma rail_equiv {I G:Type} [AddCommGroup G] (a:G→ Equiv.Perm I)
  (hz:a 0= 1) (ha: ∀ x y,a (x+y)= a x* a y)
  (hf: ∀ i x y,a x i= a y i→ x= y) [Finite I]:
  ∃ (C:Type) (_:Finite C) (s:C× G≃ I), ∀ c x y,
    a (y-x) (s (c,y))= s (c,x):=by
 let t:Setoid I:=
  { r:=fun i j=> ∃ x,a x i= j
    iseqv:={
     refl:=fun i=> ⟨0,by simp [hz]⟩
     symm:=by
      rintro i _ ⟨x,rfl⟩
      exact ⟨-x,by rw [← Equiv.Perm.mul_apply, ← ha]; simp [hz]⟩
     trans:=by
      rintro i _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
      exact ⟨y+x,by rw [ha]; rfl⟩ } }
 let f:=fun w:Quotient t× G=> a (-w.2) w.1.out
 have q (c:Quotient t) x:Quotient.mk t (f (c,x))= c:=
  ((Quotient.sound (show t.r c.out (f (c,x)) from ⟨_,rfl⟩)).symm.trans (Quotient.out_eq c))
 have hb:Function.Bijective f:=by
  constructor
  · rintro ⟨c,x⟩ ⟨d,y⟩ e
    have r:c= d:=by rw [← q c x,e,q]
    subst d
    exact Prod.ext rfl (neg_inj.mp (hf _ _ _ e))
  · intro i
    obtain ⟨x,e⟩:=Quotient.exact (Quotient.out_eq (Quotient.mk t i))
    exact ⟨(_, -x),by dsimp [f]; simpa using e⟩
 refine ⟨_,inferInstanceAs (Finite (Quotient t)),Equiv.ofBijective f hb,fun c x y=> ?_⟩
 change a (y-x) (a (-y) c.out)= a (-x) c.out
 rw [← Equiv.Perm.mul_apply,←ha,show y-x+-y= -x by abel]
variable {E:Env} {r:Rack} {J:Job E}
def tap (i:r.Axis) (z:Grid J.d):r.Registry J:=fun j=> if j= i then z else 0
def nudge (i:r.Axis) (z:Grid J.d):Equiv.Perm (r.Actor J):=
 Rack.actorShift (fun _=> tap i z)
private lemma pitch_one (p:r.Registry J) (i:r.Axis) (z:Grid J.d):
   r.pitch J p (tap i z)= J.bow (p i) z:=by
 rw [Rack.pitch,Bichar.pi_apply,Finset.prod_eq_single i]
 · simp [tap]
 · intro j _ jn; simp [tap,jn]
 · simp
variable {m c:ℕ} [NeZero m]
def reed (c:ℕ) (i:r.Axis) (f:Grid J.d→ J.K):r.Stage J:=
 Rack.play (fun p=> f (c• p.2 i))
private lemma reed_row [DecidableEq (r.Actor J)] (e:J.d= m*c) (h:m∣ J.d)
  (i:r.Axis) (f:Grid J.d→ J.K) (a b:r.Actor J):
  reed c i f a b= ∑ z:Grid m,if a= nudge i (Grid.inc h z) b then
   kern (subBow h) (fun p=> f (Grid.inc h p)) z else 0:=by
 rw [reed,Rack.play_eq,
  Shift.row_affine (s:=r.strum J) (r.pitch_perfect J) (subBow_perfect h)
   (fun p=> compressGrid e (p i)) (fun z=> tap i (Grid.inc h z)) (fun _=> 1)
   (fun p z=> by rw [pitch_one,subBow_compress,one_mul])
   (v:=fun x=> f (Grid.inc h x))
   (fun x=> congrArg f (Subtype.ext (by rfl)))]
 simp only [mul_one]; rfl
private lemma reed_tile {C:Type} (s:C× Grid m≃ r.Actor J)
   (e:J.d= m*c) (h:m∣ J.d)
   (i:r.Axis) (f:Grid J.d→ J.K) (g:Arch J.K)
   (hs: ∀ j x y,nudge i (Grid.inc h (y-x)) (s (j,y))= s (j,x)):
   (reed c i f).map g= tile s (fun _=> beam h g (fun p=> f (Grid.inc h p))):=by
 have eq j k x y z:s (j,x)= nudge i (Grid.inc h z) (s (k,y))↔ j= k∧ z= y-x:=by
   have step:=hs k (y-z) y
   rw [sub_sub_cancel] at step
   rw [step,s.injective.eq_iff,Prod.mk.injEq]
   exact and_congr_right fun _=> ⟨fun e=> by rw [e,sub_sub_cancel],fun e=> by rw [e,sub_sub_cancel]⟩
 apply tile_of
 · intro j k x y ne
   rw [Matrix.map_apply,reed_row e h]
   simp [eq,ne]
 · intro j x y
   rw [Matrix.map_apply,reed_row e h]
   simp [eq,beam]
omit [NeZero m] in
private lemma nudge_rail (i:r.Axis) (h:m∣ J.d):
   ∃ (C:Type) (_:Finite C) (s:C× Grid m≃ r.Actor J),
    (∀ j x y,nudge i (Grid.inc h (y-x)) (s (j,y))= s (j,x))∧
    (∀ ρ, ∃ x, ∀ a,a.2.1= ρ→ (s.symm a).2= x):=by
 obtain ⟨C,hC,s,hs⟩:=rail_equiv (fun z=> Equiv.addLeft (tap i (Grid.inc h z)))
   (by
    apply Equiv.ext; intro ρ; funext k
    simp [tap])
   (by
    intro x y; apply Equiv.ext; intro ρ; funext k
    by_cases e:k= i<;> simp [tap,e,add_assoc])
   (by
    intro ρ x y hxy
    have e:Grid.inc h x= Grid.inc h y:=by
     simpa [tap] using congrFun hxy i
    exact Subtype.ext (congrArg (fun p:Grid J.d=> (p:Pt)) e))
 let t:(r.Tile× C× r.Pod J)× Grid m≃ r.Actor J:={
   toFun:=fun ((b,j,p),x)=> (b,s (j,x),p)
   invFun:=fun (b,ρ,p)=> ((b,(s.symm ρ).1,p),(s.symm ρ).2)
   left_inv:=by rintro ⟨⟨b,j,p⟩,x⟩; simp
   right_inv:=by rintro ⟨b,ρ,p⟩; simp
 }
 refine ⟨_,inferInstanceAs (Finite (r.Tile× C× r.Pod J)),t, ?_, ?_⟩
 · rintro ⟨b,j,p⟩ x y
   exact Prod.ext rfl (Prod.ext (hs ..) rfl)
 · intro ρ; refine ⟨(s.symm ρ).2,?_⟩
   rintro a rfl; rfl
private lemma representative {I B:Type} (f:I→ B):
   ∃ p:I→ I,(∀ i,f i= f (p i))∧ ∀ i j,f i= f j→ p i= p j:=by
 obtain w | w:=isEmpty_or_nonempty I
 · exact ⟨id,fun _=> rfl,fun i=> isEmptyElim i⟩
 exact ⟨fun i=> Function.invFun f (f i),fun i=>
   (Function.invFun_eq (show ∃ j,f j= f i from ⟨_,rfl⟩)).symm,
   fun i j h=> congrArg _ h⟩
theorem freeze_reed (e:J.d= m*c) (h:m∣ J.d)
   (i:r.Axis) (f:Grid J.d→ J.K) (g:Arch J.K)
   {N d:ℕ} (np:100≤ N) (gap:2*(E.Cgeo:ℝ)^3< N)
   (loc:E.T.Localizes d (fun p=> J.incl (f (Grid.inc h p)))) (dlo:d≤ 4)
   {u:ℝ} (up:1≤ u) (size:(m:ℝ)^2≤ exp u)
   (bd: ∀ p, ‖g (f p)‖ ≤ exp u)
   (k:ℕ) (klo:k≤ N) (tiny:4*(k+1)*(u+u)≤ (N:ℝ)^2):
   ∃ F:r.Actor J→ r.Actor J,
     (∀ ρ, ∃ z:Grid J.d,(∀ a,a.2.1= ρ→ nudge i z a= F a)∧
       J.d* ‖E.auto (J.arch g) z‖ ≤ c* (N:ℝ)^8)∧
     Lantern (20*(k+1)*(u+u)) (1/(N:ℝ)) (-((N:ℝ)^2)/4)
      (fun a b=> F a= F b)
      ((reed c i (fun p=> f p^ k)).map g):=by
 obtain ⟨C,hC,s,hs,ht⟩:=nudge_rail i h
 obtain ⟨P,p1,p2⟩:=representative (square (m:=m) N (E.auto (J.arch g)))
 let F:=fun a=> s ((s.symm a).1,P (s.symm a).2)
 have fs j x:F (s (j,x))= s (j,P x):=by simp [F]
 refine ⟨F, ?_, ?_⟩
 · intro ρ
   obtain ⟨x,ha⟩:=ht ρ
   refine ⟨Grid.inc h (x- P x),?_,?_⟩
   · intro a e
     obtain ⟨⟨j,y⟩,rfl⟩:=s.surjective a
     have hy:y= x:=by simpa using ha _ e
     rw [hy,fs]; exact hs ..
   rw [Grid.coe_inc,AddSubgroup.coe_sub,map_sub, ← dist_eq_norm,
     congrArg (Nat.cast (R:=ℝ)) e,Nat.cast_mul,mul_comm (m:ℝ),mul_assoc]
   exact mul_le_mul_of_nonneg_left (square_span (by omega) (p1 x).symm) (by positivity)
 let:=Fintype.ofFinite (r.Actor J)
 have pk:reed c i (fun p=> f p^ k)= reed c i f^ k:=by
   rw [reed,reed]
   rw [show (fun p:r.ToneSpace J=> f (c• p.2 i)^ k)=
     (fun p:r.ToneSpace J=> f (c• p.2 i))^ k by funext; rw [Pi.pow_apply]]
   rw [← Rack.soundboard_mat,map_pow,Rack.soundboard_mat]
 rw [pk,Matrix.map_pow,reed_tile s e h i f g hs,tile_pow]
 apply lantern_tile; intro j
 refine (beam_lantern h g _ np gap loc dlo up size (fun p=> bd _) k klo tiny).widen ?_
 intro x y same; rw [fs,fs,p2 _ _ same]
end OAI.NumberTheory.RankCircuits.Glaze
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming Much → pinMuch
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Harp
open NSA Growth ScaleSeq EC Igneous Square
variable (E:Env)
open NSA.Pin21 hiding im ad ask
open NSA.Pin25
def pebble:(fixed ℕ):=depthN E^ 100
theorem pebble_bound:(pebble E:(fixed ℝ))= (depthN E:(fixed ℝ))^100:=by
 exact hnatCast_pow ..
private lemma mult34 {x y t:Hy ℝ} (h:Grow (Q 1200) x t) (g:Bnd (Q 1200) y):
 Grow (Q 1200) (x*y) t:=by simpa only [mul_one] using h.mul g
private lemma pow34:1≤ (2:Hy ℝ)^tiltEnd:=by
 refine (ask (ad sx tiltEnd) _).use ?_
 rintro ⟨_,t⟩;exact one_le_pow₀ one_le_two
private lemma budget34:Grow (Q 1200) ((2:Hy ℝ)^tiltEnd) tiltBudget:=
 Grow.trans (bn (zero_le_one.trans pow34) tiltEnd_bounds.2)
  (mult34 (mult34 (Grow.refl _) (selfB _)) (bsmall B35.twice))
private lemma gap34 {x:Hy ℝ} (h:Grow (Q 1200) x tiltBudget):
  pinMuch 2 x (tiltBudget*Q 1300):=by
 have n:tiltBudget≠ 0:=by
  intro e;have g:=pow34.trans tiltEnd_bounds.2;rw [e,zero_mul,zero_mul] at g
  exact (not_le.mpr zero_lt_one) g
 intro e
 have g:=(Grow.trans (Grow.weaken e) h).mul (Grow.refl tiltBudget⁻¹)
 rw [mul_right_comm,mul_inv_cancel₀ n,one_mul] at g
 exact Q_gap (by decide:1200<1300) g
def boulder:(fixed ℕ):=(2^tiltEnd)* pebble E
private lemma boulder_eq34 (E:Env):(boulder E:Hy ℝ)=2^tiltEnd*(pebble E:Hy ℝ):=by
 unfold boulder
 refine (ask (ad (ad sx tiltEnd) (pebble E)) _).use ?_
 rintro ⟨⟨_,a⟩,b⟩;norm_cast
private lemma boulder34 (E:Env):Grow (Q 1200) (boulder E:Hy ℝ) tiltBudget:=by
 rw [boulder_eq34,pebble_bound,depthN_cast]
 exact mult34 budget34 (((qB (by decide:200≤1200)).power 8).power 100)
theorem boulder_bound:
  (boulder E:(fixed ℝ))≥ pebble E∧ (pinMuch 2 (boulder E:(fixed ℝ)) (tiltBudget* Q 1300)):=by
 refine ⟨?_,gap34 (boulder34 E)⟩
 rw [boulder_eq34]
 exact le_mul_of_one_le_left (trop_hnatCast _) pow34
variable {E}
private theorem wp34 {n:Hy ℕ} {t:Hy ℝ} {x:(field E).K} (h:Ward E n t x) (k:Hy ℕ):
  Ward E (k*n) (k*t) (x^k):=by
 revert h
 refine (ask (ad (ad (ad (ad (ad sx (job E)) n) t) x) k) _).use ?_
 rintro ⟨⟨⟨⟨⟨_,j⟩,n⟩,t⟩,x⟩,k⟩ h
 exact h.pow k
theorem Shielded.pow {n t} {u:Line E} (h:Shielded n t u) (k:(fixed ℕ)):
  Shielded (k*n) (k*t) (u^k):=by
 intro p
 rw [row_pow]
 exact wp34 (h p) k
theorem Blue.ward {t:Pick E} (h:Blue t) (p):
  Ward E (pebble E) 0 (pickRead t p):=by
 revert h
 refine (ask (ad (ad (ad sx (job E)) t) p) _).use ?_
 rintro ⟨⟨⟨_,j⟩,t⟩,p⟩ h
 apply Job.ward_of_twoWay
 rw [Nat.cast_pow]; exact h p
theorem Blue.inv_ward {t:Pick E} (h:Blue t) (p):
  Ward E (pebble E) 0 (pickRead t p)⁻¹:=by
 revert h
 refine (ask (ad (ad (ad sx (job E)) t) p) _).use ?_
 rintro ⟨⟨⟨_,j⟩,t⟩,p⟩ h
 apply Job.ward_of_twoWay
 rw [Nat.cast_pow,map_inv₀]; exact (h p).inv
theorem Blue.shield {t:Pick E} (h:Blue t) (u:Rod E):
  Shielded (pebble E) 0 (probeLine u t):=
 fun _=> by rw [probeLine,pluck_apply]; exact h.ward _
theorem Blue.shield_inv {t:Pick E} (h:Blue t) (u:Rod E):
  Shielded (pebble E) 0 (probeLine u t)⁻¹:=
 fun _=> by rw [NF.row_inv,probeLine,pluck_apply]; exact h.inv_ward _
theorem dew_ward (p:GridM E):Ward E (pebble E) 0 (dew E p):=by
 have:=placeAPI
 refine (ask (ad (ad sx (job E)) p) _).use ?_
 rintro ⟨⟨_,j⟩,p⟩
 refine Job.ward_of_clear _ ?_ (Job.drop_ne _ p) (Job.drop_test _ p)
 rw [Nat.cast_pow]; exact Job.drop_clear _ _
theorem shield_tilt (u:Rod E):Shielded (pebble E) 0 (tiltLine u):=
 fun _=> by rw [tiltLine,pluck_apply]; exact dew_ward _
theorem shield_note (a:Note E):Shielded (boulder E) 0 (noteLine a):=by
 rcases note_cases a with ⟨u,s,rfl⟩ | ⟨u,i,rfl⟩
 · rw [noteLine_probe]
   refine ((basic_blue E s).shield u).mono ?_ le_rfl
   have h:=(boulder_bound E).1
   exact hnatCast_le.mp h
 rw [noteLine_tilt]
 refine ((shield_tilt u).pow (checkPower i)).mono ?_ (by simp)
 unfold checkPower boulder
 change HFin (tiltEnd+1) at i
 refine (ask (ad (ad (ad sx tiltEnd) i) (pebble E)) _).use ?_
 rintro ⟨⟨⟨_,t⟩,i⟩,b⟩
 exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ i.isLt))
theorem clears_note (a:Note E):
  NF.Clears (noteMat a) (tax E (boulder E)) (fare E (boulder E) 0):=
 (shield_note a).billed.awake le_rfl
theorem price_note (a:Note E):
   0≤ NF.price (noteMat a)∧ (pinMuch 2 (NF.price (noteMat a)) (tiltBudget* Q 1300)):=by
 have n:=NF.price_nonneg (noteMat a)
 refine ⟨n,gap34 (Grow.trans (bn n (clears_note a).price) ?_)⟩
 rw [fare,add_zero,(apron_eq E _).2]
 apply Grow.add
 · rw [mul_comm]
   have w:=Bnd.base (Grow.base_of_le (pinMuch.abs_lt (pitchRange_cost E).2).le)
    (qB (by decide:600≤1200))
   have b:Grow (Q 1200) 1 tiltBudget:=Grow.trans (bn zero_le_one pow34) budget34
   exact mult34 (Grow.trans w b) (bsmall B35.twice)
 exact mult34 (boulder34 E) (bsmall (grow_std _))
end OAI.NumberTheory.RankCircuits.Harp
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostEq → Eq75, AlmostLE → Le75, Much → Much75
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Ballet
open NSA ScaleSeq Growth HX Square Assembly Pas Sticky St
open Prism (lane)
variable {G:Scale}{κC:HX.Sig G}{C:HX G κC}{κH:HX.Sig G}{H:HX G κH}{t:Roof G}{w:Curve C H t}
 {V:C.Obj}{V':HPrime→H.Obj}{a:w.Bundle V V'}
variable {d:Recipe}{q:Strip}{ε:(NSA.fixed ℝ)}
variable {p:Play d q ε V}{z:G.R}{m K:ℝ}
set_option synthInstance.maxSize 2048 in
def Aligned (X Y:V.Flag) (r:ℝ) (W:V.Flag):Prop:=
 Le75 (2) ((X.nd Y)^2+
  G.ofReal r*(2*(W.npair X- W.npair Y)+G.ofReal r*W.npair W)) (0)
namespace Aligned
variable {X Y W U:V.Flag}{r:ℝ}
lemma replace (a:Aligned X Y r W)
  (d:Eq75 (2) (U.npair X- U.npair Y) (W.npair X- W.npair Y))
  (n:Le75 (2) (U.npair U) (W.npair W)):Aligned X Y r U:=by
 have b:Grow 2 (G.ofReal r) 1:=(HasSt.of_up r:HasSt (G.ofReal r) r).bdd
 have x:=AlmostEq.le (AlmostEq.mul_left (AlmostEq.mul_left d (Grow.base_of_le le_rfl)) b)
 have y:=AlmostLE.mul_left_nonneg n (sq_nonneg (G.ofReal r)) (by simpa using b.pow 2)
 have e (v t:G.R):G.ofReal r*(2*v+G.ofReal r*t)=G.ofReal r*(2*v)+G.ofReal r^2*t:=by ring
 rw[Aligned,e] at a ⊢
 exact AlmostLE.trans (AlmostLE.add (AlmostLE.refl _) (AlmostLE.add x y)) a
lemma span (a:Aligned X Y r W) (nn:0≤r):Span (X+W.scale (std r) (G.mod_std r)) Y 0:=by
 apply Capped.root (le_refl (0:ℝ))
 rw[Capped,zero_pow (by decide),EmbedStd.zero]
 exact AlmostLE.trans (AlmostLE.of_le (sub_le_iff_le_add'.mp (lift_sq X Y W nn))) a
lemma duet (p:Play d q ε V) (hv:Wide V) (j)
  {F J Q:Bin→V.Flag} (a: ∀ i,Aligned (F i) (J i) r (Q i)):
  Aligned (p.duet j F) (p.duet j J) r (p.duet j Q):=by
 rw[Aligned,p.duet_nd_sq _ _ _ hv]
 simp only [p.duet_pair _ _ _ hv]
 unfold Aligned at a
 have h:=AlmostLE.add (a .main) (a .store)
 have v:=AlmostLE.mul_left_nonneg h (show (0:G.R)≤1/2 by norm_num) (Grow.of_abs_le (by norm_num))
 rw[add_zero,mul_zero] at v
 convert v using 1
 ring
open Arena
private lemma hit (x w:V.unitView.Pt) (c:G.R) (nn:0≤c):
  let y:=x+c•w
  x.d y^2+c*(2*(w.pair x- w.pair y)+c*w.pair w)=0:=by
 dsimp
 rw[Pt.d_sq_pair]
 let j:=x.joint w
 have u:=j.rep_add j.rep_X (j.rep_smul c j.rep_Y)
 refine j.stat_eq (j.stat_add (j.stat_sub (j.stat_add (j.stat_pair j.rep_X j.rep_X) (j.stat_pair u u))
  (j.stat_mul 2 (j.stat_pair j.rep_X u))) (j.stat_mul c (j.stat_add (j.stat_mul 2
   (j.stat_sub (j.stat_pair j.rep_Y j.rep_X) (j.stat_pair j.rep_Y u))) (j.stat_mul c (j.stat_pair j.rep_Y j.rep_Y))))) j.stat_zero ?_
 apply j.of_all;intro a b;rw[max_eq_left nn];ring
set_option maxHeartbeats 1200000 in
lemma pack {f g h} (x:Shows p z X f) (y:Shows p z Y g) (w:Shows p z W h)
  (nn:0≤r) (eq: ∀ l,f l+G.ofReal r•h l=g l):
  Aligned X Y r W:=by
 have b:Grow 2 (G.ofReal r) 1:=(HasSt.of_up r:HasSt (G.ofReal r) r).bdd
 refine ((x.sq y).add ((((w.pair x).sub (w.pair y)).mul 2 (Grow.base_of_le le_rfl) |>.add
  ((w.pair w).mul (G.ofReal r) b)).mul (G.ofReal r) b)).bound ?_
 intro l
 have m:0≤G.ofReal r:=std_le.mpr nn
 rw[← eq l,hit _ _ _ m]
 exact AlmostLE.refl _
end Aligned
end OAI.NumberTheory.RankCircuits.Ballet
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Ballet
open NSA ScaleSeq Growth HX Square Assembly Pas Sticky St
open Prism (lane)
variable {G:Scale}{κC:HX.Sig G}{C:HX G κC}{κH:HX.Sig G}{H:HX G κH}{t:Roof G}{w:Curve C H t}
 {V:C.Obj}{V':HPrime→H.Obj}{a:w.Bundle V V'}
variable {d:Recipe}{q:Strip}{ε:(NSA.fixed ℝ)}
variable {p:Play d q ε V}{z:G.R}{m K:ℝ}
section
variable (d q)
open NSA.Transfer NSA.Transfer.Prog NSA.ShelfModel
open Igneous (pencilWidthN)
open Prism (comb eSig jitter)
section
variable {j:Stage} {n r:Sample→ℕ}
private lemma rows75 (h:Rep j pencilWidthN n):Rep j lane (fun i=> Fin (n i)× Bool):=
 rep_prod (rep_hfin h) (rep_std _ _)
private lemma jit75 (h:Rep j pencilWidthN n) (k:Rep j comb r):
  Rep j Prism.jitterU (fun i (x:Fin (n i)× Bool)=>jitter (r i) x.1):=
 rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h) k)
private lemma col75 (h:Rep j pencilWidthN n):
  Rep j (Prism.color d q) (fun i (x:Fin (n i)× Bool)=>eSig d q x.2):=
 rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h)
private lemma wind75 (h:Rep j pencilWidthN n) (k:Rep j comb r):
  Rep j (wind d q) (fun i (x:Fin (n i)× Bool)=>eSig d q x.2* jitter (r i) x.1):=
 rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h) k)
private lemma band75 (u v:ℝ) (h:Rep j pencilWidthN n) (k:Rep j comb r):
  Rep j (band d q u v) (fun i (x:Fin (n i)× Bool)=>u+ v* (eSig d q x.2* jitter (r i) x.1)):=
 rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h) k)
private lemma cue75 (l:ℕ) (v:ℝ) (b:Bin) (h:Rep j pencilWidthN n) (k:Rep j comb r)
  {e:Sample→ℝ} (y:Rep j ε e):
  Rep j (cue d q ε l v b) (fun i (x:Fin (n i)× Bool)=>e i/ d.N*
    (eSig d q x.2* (v- (riff l b+ d.η* (eSig d q x.2* jitter (r i) x.1))))):=
 rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h) y) k)
end
lemma wind_eq (l):wind d q l=Prism.color d q l*Prism.jitterU l:=by
 obtain ⟨j,n,r,h,k⟩:=pair_rep_hy pencilWidthN comb
 obtain ⟨b,x,w⟩:=(rows75 h).exists_rep l
 have C:=rep_ieval ((rows75 h).reidx b) (rep_std _ ℝ) ((col75 d q h).reidx b) w
 have U:=rep_ieval ((rows75 h).reidx b) (rep_std _ ℝ) ((jit75 h k).reidx b) w
 exact (rep_ieval ((rows75 h).reidx b) (rep_std _ ℝ) ((wind75 d q h k).reidx b) w).unique (pm C U)
lemma wind_abs (l): |wind d q l| ≤ 1:=by
 have e:|Prism.color d q l|=1:=by rcases Prism.color_sign d q l with a|a<;> simp[a]
 rw[wind_eq,abs_mul,e,one_mul]
 exact Prism.u_abs l
private lemma wind_bdd75 (l):Grow 2 (wind d q l) 1:=
 Grow.of_abs_le ((wind_abs d q l).trans (le_abs_self _))
lemma band_eq (u v) (l):band d q u v l=std u+std v*wind d q l:=by
 obtain ⟨j,n,r,h,k⟩:=pair_rep_hy pencilWidthN comb
 obtain ⟨b,x,w⟩:=(rows75 h).exists_rep l
 have E:=rep_ieval ((rows75 h).reidx b) (rep_std _ ℝ) ((wind75 d q h k).reidx b) w
 exact (rep_ieval ((rows75 h).reidx b) (rep_std _ ℝ) ((band75 d q u v h k).reidx b) w).unique
  (pa (rep_std _ u) (pm (rep_std _ v) E))
lemma band_abs (u v) (l): |band d q u v l| ≤ std (|u|+|v|):=by
 rw[band_eq]
 refine (abs_add_le ..).trans ?_
 rw[abs_mul,std_add,std_abs,std_abs]
 exact add_le_add le_rfl (mul_le_of_le_one_right (abs_nonneg _) (wind_abs d q l))
lemma band_print (u v) (large:QS 400000< G):Printable G (band d q u v):=by
 have cap:(comb:(fixed ℝ))*2≤ G.v:=by
   have e:(QS 400000).Mod (comb:Hy ℝ):=(QS_cmp 400000).2
   exact (le_abs_self _).trans ((Much.abs_lt (Grow.trans_much (e.mul (B35.twoMod _))
    (Scale.lt_def.mp large))).le.trans (abs_of_pos G.v_pos).le)
 constructor
 · refine (Prism.tones_le _ (iid lane) ?_).trans cap
   intro i j h k
   rw[iid_apply,iid_apply] at h k
   rw[band_eq,band_eq,wind_eq,wind_eq,h,Prism.color_eq,Prism.color_eq,k]
 · intro l
   exact (band_abs d q u v l).trans ((le_abs_self _).trans ((Much.abs_lt (Grow.trans_much
    (Grow.weaken (grow_std _)) (Scale.lt_def.mp large))).le.trans (abs_of_pos G.v_pos).le))
set_option synthInstance.maxSize 2048 in
def mix (G:Scale) (u v:ℝ) (l:lane):G.R:=
 G.ofReal u+G.ofReal v*G.res (wind d q l)
lemma mix_eq (u v) (l):G.res (band d q u v l)=mix d q G u v l:=by
 have b:G.Mod (wind d q l):=Grow.weaken (wind_bdd75 d q l)
 rw[band_eq,mix,Scale.res_add (G.mod_std _) ((G.mod_std _).mul b),Scale.res_mul (G.mod_std _) b,
  Scale.res_std,Scale.res_std]
lemma mix_mean (u v) (c:G.R):
  Across (c*G.ofReal u) (fun l=>c*mix d q G u v l):=by
 have a:Legal (fun i=>wind d q i):=legal_ieval_const _
 have b (i):G.Mod (wind d q i):=Grow.weaken (wind_bdd75 d q i)
 have l:Legal (fun i=>G.res (wind d q i)):=
  legal_of_approx (fun i=>wind d q i) a (fun i=>Scale.res_approx (b i))
 have k (x:G.R):Legal (fun _:lane=>x):=legal_fun fun W _ _=>legal_auto x W
 have n:Legal (fun i=>G.ofReal v*G.res (wind d q i)):=
  legal_fun fun W _ h=>(Scale.legal_mul.map (legal_auto _ W)).app (l.map h)
 have m:Legal (fun i=>mix d q G u v i):=
  legal_fun fun W _ h=>(Scale.legal_add.map (legal_auto _ W)).app (n.map h)
 refine ⟨legal_fun fun W _ h=>(Scale.legal_mul.map (legal_auto c W)).app (m.map h),?_⟩
 rw[ravg_mul c m]
 have r:ravg (fun i=>G.res (wind d q i))=0:=by
  unfold ravg rexpect
  rw[reval_res (G:=G) (HDist.measure (HDist.unif lane)) (hg:=a)]
  · have e:ieval (wind d q)=(fun i=>Prism.jitterU i*Prism.color d q i):=
     funext fun i=>by rw[wind_eq,mul_comm]
    rw[← hexpect,e,Prism.u_color_zero,Scale.res_zero]
  · exact b
 unfold mix
 rw[ravg_add (g:=G) (I:=lane) (k _) n,ravg_const (I:=lane) (G.ofReal u),ravg_mul _ l,r,mul_zero,add_zero]
 exact AlmostEq.refl _
set_option synthInstance.maxSize 2048 in
def σ (l:lane):=sts (Prism.color d q l)
set_option synthInstance.maxSize 2048 in
def air (l:lane):=sts (wind d q l)
lemma air_st (l):HasSt (wind d q l) (air d q l):=
 has_sts (wind_bdd75 d q l)
lemma air_abs (l): |air d q l| ≤ 1:=by
 apply ((air_st d q l).abs.le HasSt.one).mpr
 exact AlmostLE.of_le (wind_abs d q l)
lemma mix_st (u v l):HasSt (mix d q G u v l) (u+v*air d q l):=
 by
 have a:=air_st d q l
 have e:=Scale.res_approx (show G.Mod (wind d q l) from Grow.weaken a.bdd)
 have k:AlmostEq 2 (wind d q l) (G.res (wind d q l)).val:=fun v=>e v.weaken
 exact (HasSt.ofReal G _).add ((HasSt.ofReal G _).mul (HasSt.val.mp (a.of_approx (AlmostEq.symm k))))
lemma σ_st (l):HasSt (Prism.color d q l) (σ d q l):=
 has_sts (Grow.of_abs_le (by rcases Prism.color_sign d q l with h|h<;> simp[h]))
lemma σ_sign (l):IsSign (σ d q l):=by
 rcases Prism.color_sign d q l with h|h
 · left; exact (σ_st d q l).unique (by rw[h]; exact HasSt.one)
 · right; exact (σ_st d q l).unique (by rw[h]; exact HasSt.one.neg)
lemma σ_rank (rank:d.rank) (l):σ d q l=1:=
 (σ_st d q l).unique (by rw[Prism.color_eq,ite_eq_left rank]; exact HasSt.one)
lemma jitter_st (l):HasSt (Prism.jitterU l) (σ d q l*air d q l):=by
 have h:=(σ_st d q l).mul (air_st d q l)
 convert h using 1
 rw[wind_eq]
 rcases Prism.color_sign d q l with e|e<;> simp[e]
set_option synthInstance.maxSize 2048 in
lemma tempo_fin (h:OAI.NumberTheory.RankCircuits.Growth.Grow (2) (ε) (1)):OAI.NumberTheory.RankCircuits.Growth.Grow (2) (tempo d ε) (1):=by
 refine Grow.trans (Grow.of_abs_le ?_) h
 rw[tempo,abs_div]
 exact div_le_self (abs_nonneg _) ((show 1≤ std (d.N:ℝ) from std_le.mpr d.casts).trans (le_abs_self _))
set_option synthInstance.maxSize 2048 in
def timing (j:ℕ) (k:ℝ) (i:Bin) (l:lane):(NSA.fixed ℝ):=
 Prism.color d q l*(std k- (std (riff j i)+std d.η*wind d q l))
set_option synthInstance.maxSize 2048 in
lemma timing_st (j k i l):
  HasSt (timing d q j k i l)
   (σ d q l*(k- (riff j i+d.η*air d q l))):=
 (σ_st d q l).mul ((HasSt.of_std _).sub
  ((HasSt.of_std _).add ((HasSt.of_std _).mul (air_st d q l))))
set_option synthInstance.maxSize 2048 in
lemma cue_eq (j k i l):cue d q ε j k i l=tempo d ε*timing d q j k i l:=by
 obtain ⟨t,n,r,h,k'⟩:=pair_rep_hy pencilWidthN comb
 obtain ⟨a,e,y⟩:=(rep_std t ℝ).exists_rep ε
 have N:=h.reidx a
 have R:=k'.reidx a
 obtain ⟨b,x,w⟩:=(rows75 N).exists_rep l
 have C:=rep_ieval ((rows75 N).reidx b) (rep_std _ ℝ) ((col75 d q N).reidx b) w
 have U:=rep_ieval ((rows75 N).reidx b) (rep_std _ ℝ) ((wind75 d q N R).reidx b) w
 exact (rep_ieval ((rows75 N).reidx b) (rep_std _ ℝ) ((cue75 d q j k i N R y).reidx b) w).unique
  (pm (pd (y.reidx b) (rep_std _ (d.N:ℝ))) (pm C (ps (rep_std _ k)
   (pa (rep_std _ (riff j i)) (pm (rep_std _ d.η) U)))))
set_option synthInstance.maxSize 2048 in
lemma cue_fin (h:OAI.NumberTheory.RankCircuits.Growth.Grow (2) (ε) (1)) (j k i l):OAI.NumberTheory.RankCircuits.Growth.Grow (2) (cue d q ε j k i l) (1):=by
 rw[cue_eq]
 simpa only [one_mul] using (tempo_fin d h).mul (timing_st d q j k i l).bdd
end
namespace Play
variable (p:Play d q ε V)
set_option synthInstance.maxSize 2048 in
def turn (_p:Play d q ε V) (s:Spin V) (u:(NSA.fixed ℝ)):V.Flag:=
 s.run (iconst lane (tempo d ε*u))
set_option synthInstance.maxSize 2048 in
def swivel (_p:Play d q ε V) (s:Spin V) (j:ℕ) (k:ℝ) (i:Bin):V.Flag:=
 s.run (cue d q ε j k i)
set_option synthInstance.maxSize 2048 in
def line (u v:ℝ):V.Flag:=p.b.stripe (band d q u v)
set_option synthInstance.maxSize 2048 in
def Live (s:Spin V):=s=p.y∨s=p.x
end Play
namespace Fit
variable (hp:Fit p z K)
include hp
lemma ramp:Shows p z p.P (fun _=>p.P.unitPt):=hp.pack.wrap.parcel
lemma stacked:Stacks z p.b:=hp.ramp.parcel.toStacks
lemma stripe {g:Paint lane} (print:Printable G g) (r:ℝ) (bd: ∀ l,|g l| ≤ std r):
  Shows p z (p.b.stripe g) (fun l=>V.unitView.const (G.res (g l))):=
 hp.stacked.parcel_stripe print bd (G.mod_std _) (by rw[Scale.res_std]; exact Grow.weaken (HasSt.ofReal G _).bdd)
lemma line (u v):Shows p z (p.line u v) (fun l=>V.unitView.const (mix d q G u v l)):=by
 simp_rw[← mix_eq]
 exact hp.stripe (band_print d q u v hp.large) _ (band_abs d q u v)
lemma step (u v r):
  Shows p z (p.step u v r) (fun l=>
   V.unitView.const (mix d q G u v l)+G.ofReal r•p.P.unitPt):=
 (hp.line u v).add (hp.ramp.scale r)
lemma const (r:ℝ):
  Shows p z (V.const (std r) (G.mod_std r)) (fun _=>V.unitView.const (G.ofReal r)):=by
 rw[Shows,HX.Obj.Flag.unitPt_const,Scale.res_std]
 exact Parcel.const hp.stacked (Grow.weaken (HasSt.ofReal G r).bdd)
lemma jog_P:Jog p.P 0 (1/2):=
 .zero_box (by norm_num) (by
  rw[show std (1/2:ℝ)=1/2 by rw[std_div,std_one,std_ofNat]]
  exact hp.pack.box)
lemma jog_line (u v):Jog (p.line u v) 0 (|u|+|v|):=
 .zero_box (by positivity)
  ((hp.stacked.covers.stripe (band_print d q u v hp.large)).box
   hp.stacked.covers (band_abs d q u v))
variable {s:Spin V} (live:p.Live s)
include live
lemma spin:s.Packs p.b p.P z:=by
 rcases live with rfl|rfl
 · exact hp.pack.y
 · exact hp.pack.x
lemma base:Shows p z s.base (fun _=>s.base.unitPt):=(hp.spin live).wrap.parcel
lemma turn_zero:p.turn s 0=s.base:=by
 rw[Play.turn,mul_zero,(hp.spin live).at_zero]
set_option synthInstance.maxSize 2048 in
lemma turn {u} (hu:OAI.NumberTheory.RankCircuits.Growth.Grow (2) (u) (1)):Shows p z (p.turn s u) (fun _=>(p.turn s u).unitPt):=by
 have h:=(hp.spin live).parcel (iconst lane (tempo d ε*u))
  (fun i=>by rw[iconst_apply]; simpa only [one_mul] using (tempo_fin d hp.small).mul hu)
 simp only [iconst_apply] at h
 exact h
set_option synthInstance.maxSize 2048 in
lemma turn_trace {u} (hu:OAI.NumberTheory.RankCircuits.Growth.Grow (2) (u) (1)):(p.turn s u).ntr=s.base.ntr:=
 (hp.spin live).trace _ (by simpa only [one_mul] using (tempo_fin d hp.small).mul hu)
set_option synthInstance.maxSize 2048 in
lemma turn_neutral {u} (hu:OAI.NumberTheory.RankCircuits.Growth.Grow (2) (u) (1)):Much75 (2) (p.P.npair (p.turn s u)) (1):=
 (hp.spin live).neutral _ (by simpa only [one_mul] using (tempo_fin d hp.small).mul hu)
lemma run (g:Paint lane) (u:lane→(NSA.fixed ℝ))
  (hu: ∀ l,OAI.NumberTheory.RankCircuits.Growth.Grow (2) (u l) (1)) (e: ∀ l,g l=tempo d ε*u l):
  Shows p z (s.run g) (fun l=>(p.turn s (u l)).unitPt):=by
 simp_rw[Play.turn,← e]
 exact (hp.spin live).parcel g (fun i=>by rw[e]; simpa only [one_mul] using (tempo_fin d hp.small).mul (hu i))
lemma swivel (j k i):
  Shows p z (p.swivel s j k i)
   (fun l=>(p.turn s (timing d q j k i l)).unitPt):=
 hp.run live _ _ (fun l=>(timing_st d q j k i l).bdd) (cue_eq d q j k i)
lemma pose (j k A r i):
  Shows p z (p.pose j k s A r i) (fun l=>
   ((p.turn s (timing d q j k i l)).unitPt.shift
    (mix d q G (q.δ d*A.b i) (q.δ d*A.m i) l))
    + G.ofReal (q.δ d*r)•p.P.unitPt):=
 ((hp.swivel live j k i).add (hp.line _ _)).add (hp.ramp.scale _)
omit live
lemma line_zero:p.line 0 0=0:=by
 rw[Play.line,← show V.const 0 G.mod_zero=0 by simp]
 refine (hp.stacked.covers.stripe (band_print d q 0 0 hp.large)).eq ?_
 rw[show band d q 0 0=iconst lane 0 by apply arr_ext; intro l; rw[band_eq,iconst_apply,std_zero,zero_mul,add_zero]]
 exact hp.stacked.covers.stripe_const
include live
set_option synthInstance.maxSize 2048 in
lemma swivel_neutral (j k i):Much75 (2) (p.P.npair (p.swivel s j k i)) (1):=
 (hp.ramp.pair (hp.swivel live j k i)).tiny fun l=>
  hp.turn_neutral live (timing_st d q j k i l).bdd
lemma swivel_step (u v r j k i):
  Eq75 (2) ((p.step u v r).npair (p.swivel s j k i)) (s.base.ntr*G.ofReal u):=by
 refine ((hp.step u v r).pair (hp.swivel live j k i)).cmp
  (mix_mean d q u v s.base.ntr) ?_
 intro l
 rw[Arena.Pt.add_comm_pt,← Arena.Pt.shift,Arena.Pt.shift_pair,
  Arena.Pt.smul_pair]
 have b:=(timing_st d q j k i l).bdd
 rw[← HX.Obj.Flag.ntr_def,hp.turn_trace live b,mul_comm _ s.base.ntr]
 change Much75 2 (_+ _- _) 1
 rw[add_sub_cancel_right,mul_comm]
 apply Much.mul_bounded (hp.turn_neutral live b)
 refine Grow.trans (Grow.of_abs_le ?_) (HasSt.ofReal G r).bdd
 rw[abs_of_nonneg (le_max_right _ _)]
 exact max_le (le_abs_self _) (abs_nonneg _)
set_option synthInstance.maxSize 2048 in
lemma swivel_line (v j k i):Much75 (2) ((p.line 0 v).npair (p.swivel s j k i)) (1):=by
 have h:=hp.swivel_step live 0 v 0 j k i
 rw[show p.step 0 v 0=p.line 0 v by simp[Play.step,Play.line]] at h
 rw[show G.ofReal 0=0 from EmbedStd.zero,mul_zero] at h
 change Much75 2 (_- 0) 1 at h
 rwa[sub_zero] at h
end Fit
set_option synthInstance.maxSize 2048 in
def blank:Card:=⟨fun _=>0,fun _=>0⟩
lemma blank_sorted (D:Dir):blank.Sorted D 0:=by
 constructor<;> simp[blank]
lemma Fit.blank_pose (hp:Fit p z K) (j k s i):
  p.pose j k s blank 0 i=p.swivel s j k i:=by
 have e:=hp.line_zero
 unfold Play.line at e
 simp[Play.pose,Play.applyStep,blank,e,Play.swivel]
end OAI.NumberTheory.RankCircuits.Ballet
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Ballet
open NSA ScaleSeq Growth HX Square Assembly Pas Sticky St
open Prism (lane)
variable {G:Scale}{κC:HX.Sig G}{C:HX G κC}{κH:HX.Sig G}{H:HX G κH}{t:Roof G}{w:Curve C H t}
 {V:C.Obj}{V':HPrime→H.Obj}{a:w.Bundle V V'}
variable {d:Recipe}{q:Strip}{ε:(NSA.fixed ℝ)}
variable {p:Play d q ε V}{z:G.R}{m K:ℝ}
lemma Span.add_right {X Y:V.Flag}{r} (h:Span X Y r) (Z:V.Flag):
 Span (X+Z) (Y+Z) r:=h.cap.down (AlmostLE.of_le (nd_add X Y Z))
lemma Span.touch {X Y Z:V.Flag}{r} (h:Span X Y 0) (g:Span Y Z r):
 Span X Z r:=by simpa only [zero_add] using h.trans g
namespace Play
variable (p:Play d q ε V) (j:ℕ)
set_option synthInstance.maxSize 2048 in
def shake (s:ℝ):=p.duet j (fun _=>p.line 0 s)
set_option synthInstance.maxSize 2048 in
def dip (s t h:ℝ):=p.duet j (fun i=>V.const (std (q.δ d*bump s t h i)) (G.mod_std _))
set_option synthInstance.maxSize 2048 in
def kick (W:((HX.Obj.prod (V) (V))).Flag) (s t h:ℝ) (X:((HX.Obj.prod (V) (V))).Flag):=
 X+(p.shake j s).scale (std (q.δ d*h)) (G.mod_std _)+p.dip j s t h+
  W.scale (std (q.δ d*h)) (G.mod_std _)+p.dip j (-s) t h
lemma setting_duet (k c A a):p.setting j k c A a=p.duet j (p.pose j k c A a):=rfl
lemma sorted_duet (D):
 p.sorted j D=p.duet j (fun i=>p.step (-D.b i) (-D.m i) (2/d.N)):=rfl
end Play
lemma bump_neg (s t h i):bump (-s) t h i= -bump s t h i:=by cases i<;> simp[bump]
namespace Fit
variable (hp:Fit p z K) {c:Spin V} (live:p.Live c)
include hp live
variable {j:ℕ}{h r:ℝ}
lemma pulse_hit (j k A r s t) (hn:0≤h):
  Span (p.setting j k c A r+(p.shake j s).scale (std (q.δ d*h)) (G.mod_std _)+p.dip j s t h)
    (p.setting j k c (A.pulse s t h) r) 0:=by
 rw[Play.setting_duet,Play.setting_duet,Play.shake,Play.dip,
  Play.duet_scale,Play.duet_add,Play.duet_add]
 refine p.duet_span j hp.wide (fun i=>
  (((hp.pose live _ _ _ _ _).add ((hp.line _ _).scale _)).add (hp.const _)).same
   (hp.pose live _ _ _ _ _) (fun l=>?_))
 let u:=(p.turn c (timing d q j k i l)).unitPt.joint p.P.unitPt
 apply (u.rep_eq (u.rep_add (u.rep_add (u.rep_add (u.rep_shift _ u.rep_X) (u.rep_smul _ u.rep_Y)) (u.rep_smul _ (u.rep_const _))) (u.rep_const _))
  (u.rep_add (u.rep_shift _ u.rep_X) (u.rep_smul _ u.rep_Y))).mpr
 apply u.of_all
 intro m₁ m₂
 rw[max_eq_left (show 0≤G.ofReal (q.δ d*h) by exact std_le.mpr (mul_nonneg (q.δ_pos d).le hn))]
 simp only [mix,Card.pulse,cast_zero,cast_mul,cast_add]
 ring
lemma revert_hit (j k A r s t h):
  Span (p.setting j k c A r+p.dip j (-s) t h)
    (p.setting j k c (A.revert s t h) r) 0:=by
 rw[Play.setting_duet,Play.setting_duet,Play.dip,Play.duet_add]
 refine p.duet_span j hp.wide (fun i=>
  ((hp.pose live _ _ _ _ _).add (hp.const _)).same
   (hp.pose live _ _ _ _ _) (fun l=>?_))
 let u:=(p.turn c (timing d q j k i l)).unitPt.joint p.P.unitPt
 apply (u.rep_eq (u.rep_add (u.rep_add (u.rep_shift _ u.rep_X) (u.rep_smul _ u.rep_Y)) (u.rep_const _))
  (u.rep_add (u.rep_shift _ u.rep_X) (u.rep_smul _ u.rep_Y))).mpr
 apply u.of_all
 intro m₁ m₂
 rw[bump_neg]
 simp only [mix,Card.revert,cast_sub,cast_mul,cast_neg]
 ring
lemma rank_aligned (j k A D) (hn:0≤h) (rn:0≤r):
  Aligned (p.setting j k c A r)
    (p.setting j k c (A.rank D h) (r+2*h/d.N)) (q.δ d*h) (p.sorted j D):=by
 rw[Play.setting_duet,Play.setting_duet,Play.sorted_duet]
 have dp:=q.δ_pos d
 refine Aligned.duet p hp.wide j (fun i=>
  Aligned.pack (hp.pose live _ _ _ _ _) (hp.pose live _ _ _ _ _) (hp.step _ _ _)
    (mul_nonneg dp.le hn) (fun l=>?_))
 let u:=(p.turn c (timing d q j k i l)).unitPt.joint p.P.unitPt
 apply (u.rep_eq (u.rep_add (u.rep_add (u.rep_shift _ u.rep_X) (u.rep_smul _ u.rep_Y)) (u.rep_smul _ (u.rep_add (u.rep_const _) (u.rep_smul _ u.rep_Y))))
  (u.rep_add (u.rep_shift _ u.rep_X) (u.rep_smul _ u.rep_Y))).mpr
 apply u.of_all
 intro m₁ m₂
 have hn1:0< (d.N:ℝ):=zero_lt_one.trans_le d.casts
 have pos (b:ℝ) (hb:0≤b):0≤G.ofReal b:=std_le.mpr hb
 rw[max_eq_left (pos _ (mul_nonneg dp.le rn)),max_eq_left (pos _ (mul_nonneg dp.le hn)),
   max_eq_left (pos _ (show 0≤2/(d.N:ℝ) by positivity)),
   max_eq_left (pos _ (mul_nonneg dp.le (show 0≤r+2*h/(d.N:ℝ) by positivity)))]
 simp only [mix,Card.rank,cast_sub,cast_mul,cast_neg,cast_div,cast_add]
 ring
lemma rank_hit {W} (gw:p.Gate j W) (k) {A:Card}{D} (sort:A.Sorted D h)
  (hn:0≤h) (rn:0≤r):
  Span (p.setting j k c A r+W.scale (std (q.δ d*h)) (G.mod_std _))
    (p.setting j k c (A.rank D h) (r+2*h/d.N)) 0:=by
 refine ((hp.rank_aligned live j k A D hn rn).replace ?_ (gw.size D)).span
  (mul_nonneg (q.δ_pos d).le hn)
 exact gw.match_pair k D _ _
  ⟨_,_,_,live,sort.weaken hn,rn,rfl⟩
  ⟨_,_,_,live,sort.after hn,by positivity,rfl⟩
lemma kick_hit {W} (gw:p.Gate j W) (k) {A:Card}{D}{s t:ℝ}
  (sort:(A.pulse s t h).Sorted D h)
  (hn:0≤h) (rn:0≤r):
  Span (p.kick j W s t h (p.setting j k c A r))
   (p.setting j k c (A.kick s t h D) (r+2*h/d.N)) 0:=by
 have x:=hp.rank_hit live gw k sort hn rn
 have y:=hp.pulse_hit live j k A r s t hn
 exact (((y.add_right _).touch x).add_right _).touch (hp.revert_hit live j k _ _ s t h)
end Fit
end OAI.NumberTheory.RankCircuits.Ballet
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Ballet
open NSA ScaleSeq Growth HX Square Assembly Pas Sticky St
open Prism (lane)
variable {G:Scale}{κC:HX.Sig G}{C:HX G κC}{κH:HX.Sig G}{H:HX G κH}{t:Roof G}{w:Curve C H t}
 {V:C.Obj}{V':HPrime→H.Obj}{a:w.Bundle V V'}
variable {d:Recipe}{q:Strip}{ε:(NSA.fixed ℝ)}
variable {p:Play d q ε V}{z:G.R}{m K:ℝ}
abbrev nr (r:d.Run):ℕ:=r.val+1
section
variable (d q)
set_option synthInstance.maxSize 2048 in
def φ (k:ℕ):ℝ:=if d.rank then k else 0
set_option synthInstance.maxSize 2048 in
def room (K:ℝ):=K*q.δ d*(1+q.C+d.N*q.tail)
lemma room_bounds {K:ℝ} (ge:1≤K):
   0< room d q K∧K*q.δ d≤room d q K∧q.δ d*q.C≤room d q K∧
   d.N*q.tail*(K*q.δ d)≤room d q K:=by
 have:=q.clip
 have:=q.δ_pos d
 have:=q.tail_pos
 have:0< K:=by linarith
 unfold room
 refine ⟨by positivity,le_mul_of_one_le_right (by positivity) (by nlinarith),?_,?_⟩
 · gcongr<;> nlinarith
 · rw[mul_comm _ (K*_)]
   gcongr; linarith
end
namespace Play
variable (p:Play d q ε V)
set_option synthInstance.maxSize 2048 in
def tick (r:d.Run) (W:((HX.Obj.prod (V) (V))).Flag) (t h:ℝ) (X:((HX.Obj.prod (V) (V))).Flag):=
 (p.kick (nr r) W 1 t h X).seg (p.kick (nr r) W (-1) t h X) (std (1/2:ℝ))
set_option synthInstance.maxSize 2048 in
def lead (r:d.Run):=p.y.base+p.P.scale (std (Prism.rampAmt d q r.val)) (G.mod_std _)
set_option synthInstance.maxSize 2048 in
def store (S:ℕ→V.Flag) (k:ℕ):=(p.M 0).move (S k)
set_option synthInstance.maxSize 2048 in
def opening (S:ℕ→V.Flag) (r:d.Run):=
 ((p.M (nr r)).move (p.lead r)).prod (p.store S r.val)
set_option synthInstance.maxSize 2048 in
def ending (S:ℕ→V.Flag) (r:d.Run):=(p.goal r).prod (p.store S (nr r))
set_option synthInstance.maxSize 2048 in
structure Run (K:ℝ) (S:ℕ→V.Flag):Prop where
 zero:Span (S 0) p.y.base 0
 approx (k):k≤d.N→Span (S k) (p.Y (std (φ d k))) (20*room d q K)
 approach (r:d.Run) (W:((HX.Obj.prod (V) (V))).Flag) (gw:p.Gate (nr r) W)
  (reach:ℝ→((HX.Obj.prod (V) (V))).Flag→Prop)
  (start: ∃ X,reach 0 X∧Span X (p.opening S r) 0)
  (idle: ∀ t u,t≤u→ ∀ X,reach t X→ reach u X)
  (step: ∀ t h,0≤t→0< h→t+h≤q.C→
   ∀ X,reach t X→ reach (t+h) (p.tick r W t h X)) (e:ℝ) (ep:0< e):
  ∃ X,reach q.C X∧Span X (p.ending S r) e
end Play
end OAI.NumberTheory.RankCircuits.Ballet
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Prism
open NSA Growth ScaleSeq Igneous Igneous.Freeze
open Square HX Pas Assembly
open NSA.Pin21
namespace Rotor
set_option synthInstance.maxSize 2048 in
def slip:=(ScaleSeq.Q 350000)⁻¹
set_option synthInstance.maxSize 2048 in
def haze:=(ScaleSeq.Q 300000)⁻¹
variable {S:NSA.Obj.{0}} {m:(fixed ℕ)} {D:Rotor S m} {t:(fixed ℝ)}
set_option synthInstance.maxSize 2048 in
def dye (D:Rotor S m):=D.paint (natural S)
set_option synthInstance.maxSize 2048 in
lemma Valid.comb_le (h:D.Valid t):(comb:(fixed ℝ))≤ m:=by
 have p:=h.teeth
 revert p
 refine (Pin21.ask (ad (ad start m) comb) _).use ?_
 rintro ⟨⟨_,m⟩,r⟩ p
 exact_mod_cast Nat.le_of_dvd p.1 p.2
set_option maxHeartbeats 1400000 in
lemma rise (h:D.Valid t) (x y:S) {d r}
  (hd:hval (D.index y)≤ hval (D.index x)+ d)
  (r0:0≤ r) (l:(d:(fixed ℝ))≤ t*pencilWidth*(r+ slip)+ 2):
  D.dye x- D.dye y< D.a*r+ haze:=by
 rw [← D.pos_natural] at hd
 refine (h.paint_budget (natural S) x y hd).trans_lt ?_
 have m0:0< (m:(fixed ℝ)):=lt_of_lt_of_le (Q_pos 400000) h.comb_le
 rw [div_lt_iff₀ h.pos, ← sub_pos]
 have main:(d:(fixed ℝ))/m≤ D.a*D.θ*(r+slip)+2/m:=by
  rw [div_le_iff₀ m0,add_mul,div_mul_cancel₀ _ m0.ne']
  exact l.trans (by
   apply add_le_add_left
   convert mul_le_mul_of_nonneg_right h.slope (add_nonneg r0 (show 0≤ slip from (inv_pos.mpr (Q_pos _)).le)) using 1
   ring)
 have margin:D.a*D.θ*slip+ 2/m+ 1/(comb:(fixed ℝ))< haze*D.θ:=by
  have P:0<slip:=inv_pos.mpr (Q_pos _)
  have a:D.a*D.θ*slip≤ slip:=mul_le_of_le_one_left P.le
   (mul_le_one₀ h.a h.pos.le h.θ)
  have C:Q 350000< Q 400000:=K36.cap (K36.same _)
   (Q_gap (by decide:350000<400000)) (Q_pos _)
  have b:1/(comb:Hy ℝ)≤ slip:=by
   rw [one_div]
   exact inv_anti₀ (Q_pos 350000) C.le
  have u:2/(m:Hy ℝ)≤2*slip:=by
   rw [div_eq_mul_inv]
   exact mul_le_mul_of_nonneg_left (inv_anti₀ (Q_pos 350000) (C.le.trans h.comb_le)) zero_le_two
  have f:(QS 300000).Mod 4:=by
   rw [show (4:Hy ℝ)=2*2 by norm_num]
   exact (B35.twoMod _).mul (B35.twoMod _)
  have v:4*D.θ⁻¹*Q 300000<Q 350000:=by
   apply K36.cap (g:=(QS 300000).v) _ _ (Q_pos _)
   · exact (f.mul (B35.down (VF.N36.mq (by decide:100000≤300000))
      (inv_pos.mpr h.pos).le h.θ_inv)).mul (QS_cmp _).2
   · exact fun e=>Q_gap (by decide:300000<350000) (Grow.change e (QS_cmp _).1)
  have l:4*slip<haze*D.θ:=by
   unfold slip haze
   rw [lt_inv_mul_iff₀ (Q_pos _),←mul_assoc,mul_inv_lt_iff₀ (Q_pos _)]
   rw [mul_right_comm,mul_inv_lt_iff₀ h.pos] at v
   simpa only [mul_comm] using v
  linarith only [a,b,u,l]
 linarith only [main,margin]
end Rotor
end OAI.NumberTheory.RankCircuits.Prism
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Prism
open NSA Growth ScaleSeq Igneous Igneous.Freeze
open Square HX Pas Assembly
namespace Rotor
open Stairs NSA.Pin21
variable {z:Archive} (s:Slot)
set_option synthInstance.maxSize 2048 in
def tooth (z:Archive) (s:Slot) (x:(fixed ℝ)):=
 z.main.teeth s (point z.main.G x)
set_option synthInstance.maxSize 2048 in
lemma tooth_le (x:(fixed ℝ)):tooth z s x≤ s.m z.main.n:=by
 refine (z.main.teeth_mono s (point_mem ..).2).trans ?_
 exact (z.main.teeth_one s).le
set_option synthInstance.maxSize 2048 in
lemma tooth_mono:Monotone (tooth z s):=(z.main.teeth_mono s).comp (point_mono _)
set_option maxHeartbeats 1150000 in
lemma tailored {x y} (h:tooth z s x< tooth z s y):
  x≤ y∧ (((tooth z s y- tooth z s x:(fixed ℕ)):(fixed ℝ))≤ s.t*pencilWidth*(y-x+slip)+ 2):=by
 unfold tooth at*
 obtain ⟨l,u⟩:=speed ((z.main.teeth_mono s).reflect_lt h)
 refine ⟨l.le, ?_⟩
 have cast {a b:(fixed ℕ)} (e:a≤ b):((b-a:(fixed ℕ)):(fixed ℝ))= (b:(fixed ℝ))- a:=by
  revert e
  refine (Pin21.ask (ad (ad start a) b) _).use ?_
  rintro ⟨⟨_,a⟩,b⟩ e
  exact Nat.cast_sub e
 rw [cast h.le]
 have d:(z.main.n:(fixed ℝ))= pencilWidth:=by rw [z.main_n,pencilWidthN_cast]
 have e:Stairs.step z.main.G≤ slip:=by
  rw [step_of _ ((VF.N36.mq (by decide:400000≤200000000)).mono VF.N36.camp)]
  exact inv_anti₀ (Q_pos 350000) (Q_strictMono.monotone (by decide:350000≤400000))
 have a:=(z.main.teeth_ceil s (point_mem z.main.G x).1).1
 have b:=(z.main.teeth_ceil s (point_mem z.main.G y).1).2
 rw [d] at a b
 have k:=mul_le_mul_of_nonneg_left (u.trans (add_le_add le_rfl e))
  (show 0≤ s.t*pencilWidth from mul_nonneg s.t_pos.le (Q_pos _).le)
 linarith only [a,b,k]
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1150000 in
lemma Valid.tooth_slope {m:(fixed ℕ)} {D:Rotor z.Spect m}
  (h:D.Valid s.t) (x:(fixed ℝ)) (i j:z.Spect):
  tooth z s ((x-haze-D.dye i)/D.a)≤ tooth z s ((x-D.dye j)/D.a)+
   (hval (D.index i)- hval (D.index j)):=by
 by_contra! lt
 have arith {a b i j:(fixed ℕ)}:a+ (i-j)< b→ a< b∧ i≤ j+ (b-a):=by
  refine (Pin21.ask (ad (ad (ad (ad start a) b) i) j) _).use ?_
  rintro ⟨⟨⟨⟨_,a⟩,b⟩,i⟩,j⟩
  omega
 obtain ⟨l,r⟩:=tailored s (arith lt).1
 have w:=rise h j i (arith lt).2 (sub_nonneg.mpr l) r
 rw [mul_sub,mul_div_cancel₀ _ h.a_pos.ne',mul_div_cancel₀ _ h.a_pos.ne'] at w
 linarith only [w]
end Rotor
end OAI.NumberTheory.RankCircuits.Prism
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth ScaleSeq Igneous Igneous.Freeze
open Square HX Pas Assembly
namespace Prism.Rotor
variable {z:Archive} {s:Slot} {p:HPrime}
variable (hs:z.main.Live s) (hp:z.main.Has p)
open HX.Obj Stairs NSA.Pin21
set_option synthInstance.maxSize 2048 in
abbrev thinTail (z:Archive) (s) (p) (a):=
 z.main.paint s p Mode.sep (z.main.res s (z.main.notch s a)).ker
include hs hp
lemma thin_anti:Antitone (thinTail z s p):=
 fun _ _ le=> (z.main.home s .sep).red_mono hp
  (ker_le (z.main.res_comp hs (z.main.notch_le ..) (z.main.notch_mono s le)))
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1300000 in
lemma thin_low (a):thinTail z s p a≤ z.main.tailY s p Mode.sep a:=by
 have sp:=z.main.home_spec_res hs (z.main.notch_le s a) hp z.main.valid_sep
 unfold Plates.tailY
 rw [← Hom.preimage_bot, ← Hom.image_le]
 apply (sp.red_image _).trans
 rw [show ∀ t,(z.main.res s t).image (z.main.res s t).ker= ⊥ from
   fun _=> eq_bot_iff.mpr (Hom.image_le.mpr le_rfl),
  Curve.Bundle.red_bot (z.main.home (z.main.notch s a) .sep) hp]
lemma thin_free (a):(thinTail z s p a).Free z.main.B
  (z.main.unit* z.main.G.res s.mu- z.main.unit* z.main.G.res (z.main.notch s a).mu):=by
 have e:=z.main.notch_le s a
 rw [← z.main.dim_X hs, ← z.main.dim_X (hs.mono e),z.main.unit_eq,one_mul,one_mul, ← ker_dim (z.main.res_surj hs e)]
 exact (z.main.home s .sep).free_red hp _
variable {d:(fixed ℝ)} (hd:0< d) (md:z.main.G.Mod d)
include hd
set_option synthInstance.maxSize 2048 in
lemma ramp_thin (x):((Flag.scale (z.main.rampY s p Mode.sep) d md)).cut x= thinTail z s p (tooth z s (x/d)):=by
 rw [Flag.cut_scale hd,z.main.rampY_cut hs hp]; rfl
lemma ramp_mask (c:Pas.Swatch z.Spect) (x):
  (((z.hawser.hot s p Mode.sep)).mask c).image (((Flag.scale (z.main.rampY s p Mode.sep) d md)).cut x)≤ ((Flag.scale (z.main.rampY s p Mode.sep) d md)).cut x:=by
 have g:=(z.hawser.cold_covers hs).ok_mask c
 rw [Flag.cut_scale hd,Square.Station.rampY,z.main.cut_dyHome _ hp]
 exact (z.hawser.home_spec_seat hs hp z.main.valid_sep g).red_maps
  (z.main.rampX_ver hs (z.hawser.cheap g) _)
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1500000 in
lemma lowButton {Y} {f} (st:((z.hawser.hot s p Mode.sep)).Striped f Y)
   (x) (c:Pas.Swatch z.Spect) (a)
   (k: ∀ i,c i= std true→ tooth z s ((x- f i)/ d)≤ a):
   (((z.hawser.hot s p Mode.sep)).mask c).image (thinTail z s p a)≤ (Y+ (Flag.scale (z.main.rampY s p Mode.sep) d md)).cut x:=by
 apply Flag.le_cut_add_test.mpr
 intro i j le
 by_cases h: ∀ l,c l= std true→ i≤ f l
 · apply le_sup_of_le_left
   rw [st]
   refine (Hom.image_mono _ le_top).trans ((z.hawser.hot_covers hs hp (by rw [Station.PilotMode,Mode.shift_sep,z.main.load_zero,abs_zero];exact z.main.d.v_pos.le)).range_mask_le ?_)
   intro l e
   exact (patch_eq ..).mpr (h l e)
 push Not at h
 obtain ⟨l,e,lt⟩:=h
 apply le_sup_of_le_right
 refine (Hom.image_mono _ ?_).trans (ramp_mask hs hp hd md c j)
 rw [ramp_thin hs hp hd]
 apply thin_anti hs hp
 exact (tooth_mono s (div_le_div_of_nonneg_right (by linarith) hd.le)).trans (k l e)
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1500000 in
lemma highButton {Y} {f} (st:((z.hawser.hot s p Mode.sep)).Striped f Y)
   (x) (c:Pas.Swatch z.Spect) (a)
   (k: ∀ i,c i= std true→ a≤ tooth z s ((x- f i)/ d)):
   (((z.hawser.hot s p Mode.sep)).mask c).image ((Y+ (Flag.scale (z.main.rampY s p Mode.sep) d md)).cut x)≤ z.main.tailY s p Mode.sep a:=by
 rw [Hom.image_le,Flag.cut_add_le]
 intro i j le
 rw [← Hom.image_le]
 by_cases h: ∃ l,c l= std true∧ i≤ f l
 · obtain ⟨l,e,u⟩:=h
   refine ((Hom.image_mono _ inf_le_right).trans (ramp_mask hs hp hd md c j)).trans ?_
   rw [ramp_thin hs hp hd]
   exact (thin_anti hs hp ((k l e).trans
    (tooth_mono s (div_le_div_of_nonneg_right (by linarith) hd.le)))).trans (thin_low hs hp _)
 rw [st]
 have cc:=z.hawser.hot_covers hs hp (m:=.sep) (by rw [Station.PilotMode,Mode.shift_sep,z.main.load_zero,abs_zero];exact z.main.d.v_pos.le)
 refine (Hom.image_mono _ (inf_le_left.trans
   (cc.range_mask_le (d:=toggle c) ?_))).trans ?_
 · intro l v
   have n e:=h ⟨l,e,(patch_eq ..).mp v⟩
   revert n
   refine (Pin21.ask (ad (ad (ad start z.Spect) c) l) _).use ?_
   rintro ⟨⟨⟨_,S⟩,c⟩,l⟩ n
   simp_all
 · rw [Hom.range, ← Hom.image_comp]
   change (((z.hawser.hot s p Mode.sep)).mask c* ((z.hawser.hot s p Mode.sep)).mask (toggle c)).image ⊤ ≤ _
   rw [cc.mask_toggle]
   exact Hom.image_le.mpr fun _ _ _=> by simp
end Prism.Rotor
end OAI.NumberTheory.RankCircuits
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Ramp
open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack
variable {A:Arena topS} {E:EC.Env} {V:A.Obj}
set_option synthInstance.maxSize 2048 in
def Horn.twist (h:Horn E V) (p:HPerm (Packet E)):V.Aut:=
 (h.action (hitEar p))⁻¹
set_option synthInstance.maxSize 2048 in
theorem Horn.legal_twist (h:Horn E V):Legal h.twist:=by
 refine legal_fun fun I x hx=> (Arena.Obj.Iso.legal_inverse.app (legal_auto V)).plot.app (h.legal_action.plot.app ?_)
 change Plot (fun i=> hitEar (x i))
 unfold hitEar Radio.hear XTR.relay XTR.AEP.hact Radio.feed
 dsimp only [Pin21.Image.pick,Pin21.ad,Pin25.ad,Pin21.extend]
 exact Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ I)
  (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ I)
   (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ I) hx)))))
end OAI.NumberTheory.RankCircuits.Ramp
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal
open EC
namespace Rain
variable {E:Env} {J:Job E} (r:Rain J)
def err (_:Rain J) (x y:ℂ):=x^3+ ((E.a:ℂ))*x+ ((E.b:ℂ))- y^2
def aux (_:Rain J) (x:ℂ):=(-2*((E.a:ℂ)))*x+ 3*((E.b:ℂ))
def Δ (_:Rain J):=4*((E.a:ℂ))^3+ 27*((E.b:ℂ))^2
def cx (x:ℂ):=r.Δ⁻¹* (4*((E.a:ℂ))^2- 3*r.aux x*x)
def ce (x:ℂ):=(r.Δ⁻¹*9)* r.aux x
def cy (x y:ℂ):=(- (2:ℂ)⁻¹)* r.ce x* y
lemma unit_delta:(r.w.v) r.Δ= 1:=by
 have h:=r.unit_disc
 rw [discriminant_cast,show (16:ℂ)= 2^4 by norm_num] at h
 unfold Δ
 simpa only [map_mul,map_pow,r.w.v.map_neg,r.unit_two,one_pow,one_mul] using h
lemma bezout (x y):
  r.cx x* (3*x^2+ ((E.a:ℂ)))- r.cy x y* (2*y)+ r.ce x* r.err x y= 1:=by
 have h:r.Δ≠ 0:=(r.p.teq.mpr r.unit_delta).ne
 unfold cx cy ce err aux
 linear_combination (norm:=(unfold Δ; ring)) inv_mul_cancel₀ h
variable {X:Type*} {S:Series r.p X ℕ} {d:ℕ} {x y:X→ ℂ}
lemma at_err (hx:S.At d x) (hy:S.At d y):
  S.At (6*d) (fun t=> r.err (x t) (y t)):=by
 have ha:r.p.B 0 ((E.a:ℂ)):=(r.p.ble.mpr (r.p.nonarch.apply_intCast_le_one (by simp) (map_one _) r.p.v.map_neg))
 have hb:r.p.B 0 ((E.b:ℂ)):=(r.p.ble.mpr (r.p.nonarch.apply_intCast_le_one (by simp) (map_one _) r.p.v.map_neg))
 exact ((((hx.pow 3).plus (hx.smul ha)).plus (S.constAt hb)).minus
  (hy.pow 2)).inflate (by simp; omega)
lemma corrections (hx:S.At d x) (hy:S.At d y):
  S.At (2*d) (fun t=> r.cx (x t))∧
  S.At (2*d) (fun t=> r.cy (x t) (y t))∧
  S.At d (fun t=> r.ce (x t)):=by
 have hu:S.At d (fun t=> r.aux (x t)):=by
  apply (hx.smul (a:= -2*((E.a:ℂ))) ((show r.p.B 0 (2:ℂ) by simpa using r.p.bnat 2).neg.lmul (r.p.ble.mpr (r.p.nonarch.apply_intCast_le_one (by simp) (map_one _) r.p.v.map_neg)))).add (Series.at_c (a:=3*((E.b:ℂ))) ((show r.p.B 0 (3:ℂ) by simpa using r.p.bnat 3).lmul (r.p.ble.mpr (r.p.nonarch.apply_intCast_le_one (by simp) (map_one _) r.p.v.map_neg))))
 have he:S.At d (fun t=> r.ce (x t)):=
  hu.smul (a:=r.Δ⁻¹*9) ((show r.p.B 0 (r.Δ⁻¹) from r.p.ble.mpr (by rw [map_inv₀,show r.p.v r.Δ= 1 from r.unit_delta,inv_one])).lmul (show r.p.B 0 (9:ℂ) by simpa using r.p.bnat 9))
 rw [two_mul]
 exact ⟨((Series.at_c (a:=4*((E.a:ℂ))^2) ((show r.p.B 0 (4:ℂ) by simpa using r.p.bnat 4).lmul ((r.p.ble.mpr (r.p.nonarch.apply_intCast_le_one (by simp) (map_one _) r.p.v.map_neg)).pow₀ 2))).sub
   ((hu.smul (a:=3) ((show r.p.B 0 (3:ℂ) by simpa using r.p.bnat 3))).mul hx)).smul
    (a:=r.Δ⁻¹) (show r.p.B 0 (r.Δ⁻¹) from r.p.ble.mpr (by rw [map_inv₀,show r.p.v r.Δ= 1 from r.unit_delta,inv_one])),
  (he.smul (a:= - (2:ℂ)⁻¹) ((show r.p.B 0 ((2:ℂ)⁻¹) from r.p.ble.mpr (by rw [map_inv₀,show r.p.v 2= 1 from r.unit_two,inv_one])).neg)).mul hy,he⟩
def sx (x y):=x- r.cx x* r.err x y
def sy (x y):=y- r.cy x y* r.err x y
lemma update (x y):
  r.err (r.sx x y) (r.sy x y)=
   (r.ce x+ (3*x- r.cx x* r.err x y)* (r.cx x)^2-
    (r.cy x y)^2)* (r.err x y)^2:=by
 unfold sx sy
 rw [err]
 have eq:r.err x y= x^3+((E.a:ℂ))*x+((E.b:ℂ))-y^2:=rfl
 linear_combination (-r.err x y)* r.bezout x y- eq
lemma step {i} (hx:S.At d x) (hy:S.At d y)
   (he: ∀ t,r.p.B i (r.err (x t) (y t))):
   ∃ x' y',S.At (8*d) x'∧ S.At (8*d) y'∧
    (∀ t,r.p.B (2*i) (r.err (x' t) (y' t)))∧
    (∀ t,r.p.Same i (x' t) (x t))∧ (∀ t,r.p.Same i (y' t) (y t)):=by
 obtain ⟨hx',hy',he'⟩:=r.corrections hx hy
 have h:=r.at_err hx hy
 rw [show 8*d= 2*d+ 6*d by omega]
 refine ⟨fun t=> r.sx (x t) (y t),fun t=> r.sy (x t) (y t),
   (hx.inflate (by omega)).sub (hx'.mul h),
   (hy.inflate (by omega)).sub (hy'.mul h),fun t=> ?_,fun t=> ?_,fun t=> ?_⟩
 · rw [update,mul_comm 2 i]
   have three:r.p.B 0 (3:ℂ):=by simpa using r.p.bnat 3
   have corr:=(three.lmul (hx.valid t)).sub ((hx'.valid t).lmul (h.valid t))
   exact (((he'.valid t).add (corr.lmul ((hx'.valid t).pow₀ 2))).sub
    ((hy'.valid t).pow₀ 2)).lmul ((he t).pow 2)
 · beta_reduce
   rw [Fog.Same,sx,sub_right_comm,sub_self,zero_sub]
   exact ((hx'.valid t).lmul (he t)).neg
 · beta_reduce
   rw [Fog.Same,sy,sub_right_comm,sub_self,zero_sub]
   exact ((hy'.valid t).lmul (he t)).neg
lemma root {x y i} (h:r.p.B (i+i) (r.err x y)):
   ∃ P,P≠ 0∧ E.T.x P= x∧ r.p.Same i (E.T.y P) y:=by
 obtain ⟨P,hp,rfl⟩:=E.T.x_surj x
 have e:r.err (E.T.x P) y=
    -((E.T.y P- y)* (-E.T.y P- y)):=by
   rw [err,← E.on hp]; ring
 rw [Fog.B,e,r.p.v.map_neg,map_mul,r.p.r_add] at h
 by_cases hp' :r.p.Same i (E.T.y P) y
 · exact ⟨P,hp,rfl,hp'⟩
 refine ⟨-P,neg_ne_zero.mpr hp,Theta.x_neg ..,?_⟩
 rw [Theta.y_neg]
 rw [Fog.Same,Fog.B] at hp' ⊢
 by_contra q
 exact (mul_lt_mul_of_pos_left (lt_of_not_ge q) (r.p.rpos i) |>.trans
   (mul_lt_mul_of_pos_right (lt_of_not_ge hp') ((r.p.rpos i).trans (lt_of_not_ge q)))).not_ge h
lemma seed_err {A:Pt} {x y} (h:(E.rho r.w) A= 1)
  (hx:r.p.Same 16 (E.T.x A) x) (hy:r.p.Same 16 (E.T.y A) y):
  r.p.B 16 (r.err x y):=by
 have ea:=(OAI_S2Pin.NumberTheory.RankCircuits.EC.Model.xy_int E.toModel) r.w h
 have bx:r.p.B 0 x:=hx.symm.bound (r.p.ble.mpr ea.1) (by decide)
 have by' :r.p.B 0 y:=hy.symm.bound (r.p.ble.mpr ea.2) (by decide)
 have ss:=(((hx.pow (r.p.ble.mpr ea.1) bx 3).add
  ((show r.p.B 0 ((E.a:ℂ)) from (r.p.ble.mpr (r.p.nonarch.apply_intCast_le_one (by simp) (map_one _) r.p.v.map_neg))).same hx)).add (.refl ((E.b:ℂ)))).sub
   (hy.pow (r.p.ble.mpr ea.2) by' 2)
 rw [← E.on (r.dry_ne h),sub_self] at ss
 simpa [Fog.Same,err] using ss.symm
lemma dyadic {n:ℕ} (hn:16≤ n): ∃ k:ℕ,n≤ 8*2^k∧ 2^k≤ n:=by
 refine ⟨n.log2, ?_,Nat.log2_self_le (by omega)⟩
 have u:n< 2^(n.log2+1):=(Nat.log2_lt (by omega)).mp (by omega)
 rw [pow_succ] at u; omega
theorem basin {n:ℕ} (hn:16≤ n) {A:X→ Pt}
   (ha: ∀ t,(E.rho r.w) (A t)= 1)
   (hx:(S.soft 16).At d (fun t=> E.T.x (A t)))
   (hy:(S.soft 16).At d (fun t=> E.T.y (A t))):
   ∃ P:X→ Pt,(∀ t,r.Deep (A t- P t))∧
     (S.soft n).At (n^3*d) (fun t=> E.T.x (P t))∧
     (S.soft n).At (n^3*d) (fun t=> E.T.y (P t)):=by
 have iterate (i:ℕ): ∃ x y,
     S.At (8^i*d) x∧ S.At (8^i*d) y∧
     (∀ t,r.p.B (2^i*16) (r.err (x t) (y t)))∧
     (∀ t,r.p.Same 16 (E.T.x (A t)) (x t))∧
     (∀ t,r.p.Same 16 (E.T.y (A t)) (y t)):=by
   induction i with
   | zero=>
     rw [pow_zero,pow_zero,one_mul,one_mul]
     obtain ⟨_,xx,x⟩:=hx
     obtain ⟨_,yy,y⟩:=hy
     exact ⟨_,_,xx,yy,fun t=> r.seed_err (ha t) (x t) (y t),x,y⟩
   | succ i ih=>
     obtain ⟨_,_,x,y,he,s,t⟩:=ih
     obtain ⟨_,_,x',y',he',s',t'⟩:=r.step x y he
     have h:(16:ℤ)≤ 2^i*16:=by
      have:(0:ℤ)< 2^i:=by positivity
      omega
     rw [pow_succ',pow_succ',mul_assoc,mul_assoc]
     exact ⟨_,_,x',y',he',fun j=> (s j).trans ((s' j).symm.mono h),
      fun j=> (t j).trans ((t' j).symm.mono h)⟩
 obtain ⟨i,lo,hi⟩:=dyadic hn
 obtain ⟨x,y,xx,yy,he,s,t⟩:=iterate i
 have h:(n:ℤ)+ n≤ 2^i*16:=by
   exact_mod_cast show n+n≤ _ from by omega
 choose P p px py using fun j=> r.root ((he j).mono h)
 have cost:8^i*d≤ n^3*d:=by
   rw [show (8:ℕ)=2^3 by decide,pow_right_comm]
   gcongr
 refine ⟨P,fun j=> ?_,((xx.congr px).inflate cost).soft,
   ⟨_,yy.inflate cost,py⟩⟩
 have d:(E.rho r.w) (P j)= 1:=(OAI_S2Pin.NumberTheory.RankCircuits.EC.Model.rho_eq_one E.toModel r.w (P j)).mpr
   ⟨p j,by rw [px]; exact r.p.ble.mp (xx.valid j)⟩
 have ex:=s j
 rw [← px] at ex
 have ey:=(t j).trans ((py j).symm.mono (by omega))
 unfold Deep
 have low:=OAI_S2Pin.NumberTheory.RankCircuits.EC.Model.xy_lower E.toModel r.w (ha j) d
 rw [r.unit_disc,Real.sqrt_one,one_mul] at low
 refine low.trans (max_le ?_ ?_)
 · rw [Fog.Same,Fog.B,Fog.r,show (16:ℤ)= ((16:ℕ):ℤ) by decide,zpow_natCast] at ex
   exact ex
 · rw [Fog.Same,Fog.B,Fog.r,show (16:ℤ)= ((16:ℕ):ℤ) by decide,zpow_natCast] at ey
   exact ey
end Rain
end OAI.NumberTheory.RankCircuits.Crystal
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal
open EC
namespace Rain
variable {E:Env} {J:Job E} (r:Rain J)
def defect (f:Pt→ ℂ) (P Q:Pt):=f (P+Q)- (f P+ f Q)
structure Echo (f:Pt→ ℂ):Prop where
 zero:f 0= 0
 ell: ∀ P∈ r.sky,E.T.Ell r.sky (defect f P)
 bd: ∀ P∈ r.sky, ∀ Q∈ r.sky,(r.w.v) (defect f P Q)≤ 1
def zoom (f:Pt→ ℂ) (i:ℕ) (P:Pt):=f (r.q.val^i• P)/ (r.q.val:ℂ)^i
lemma idq (i:ℕ):(r.w.v) ((r.q.val:ℂ)^i)= (r.w.v r.s)^ (16*i):=by
 rw [map_pow,r.vq,pow_mul,r.size]
lemma nzq (i:ℕ):(r.q.val:ℂ)^i≠ 0:=by
 exact pow_ne_zero _ (by exact_mod_cast r.q.prop.ne_zero)
variable {r} {P Q A:Pt} {f:Pt→ ℂ}
lemma Echo.bound (h:r.Echo f) (hp:(E.rho r.w) P< 1) (hq:(E.rho r.w) Q< 1):
  (r.w.v) (defect f P Q)≤ (E.rho r.w) P* (E.rho r.w) Q:=by
 rw [←div_one ((E.rho r.w) Q)]
 refine E.ell_schwarz _ r.slack one_pos le_rfl (h.ell P hp)
  (by simp [defect,h.zero]) (fun X hx=> ?_) hq
 rw [show defect f P X= defect f X P by unfold defect; rw [add_comm P X,add_comm (f P)]]
 simpa using E.ell_schwarz _ r.slack one_pos le_rfl (h.ell X hx)
  (by simp [defect,h.zero]) (h.bd X hx) hp
lemma Echo.mult (h:r.Echo f) (hp:(E.rho r.w) P< 1) (n:ℕ):
  (r.w.v) (f (n• P)- n* f P)≤ (E.rho r.w) P^ 2:=by
 induction n with
 | zero=> simp [h.zero]; exact sq_nonneg _
 | succ n ih=>
  rw [succ_nsmul,Nat.cast_succ,
   show f (n• P+ P)- (n+1)* f P=
    defect f (n• P) P+ (f (n• P)- n* f P) by unfold defect; ring]
  have b:=E.rho_nsmul_le r.w n P
  refine (r.p.nonarch _ _).trans (max_le ?_ ih)
  rw [sq]
  exact (h.bound (b.trans_lt hp) hp).trans (mul_le_mul_of_nonneg_right b (E.rho_nonneg ..))
lemma zoom_exact (hp:P∈ r.wet) (i:ℕ):
  (E.rho r.w) (r.q.val^i• P)= (r.w.v) ((r.q.val:ℂ)^i)* (E.rho r.w) P:=by
 rw [←Nat.cast_pow]
 change (E.rho r.w) P< (r.w.v r.s)^ 8 at hp
 apply E.rho_exact_deep (J.fin r.emb)
 rw [←r.size]
 refine (pow_lt_pow_left₀ hp (E.rho_nonneg ..) (by decide:(4:ℕ)≠ 0)).trans_le ?_
 rw [←pow_mul]
 exact pow_le_pow_of_le_one r.small.1.le r.small.2.le (by decide)
lemma Echo.err (h:r.Echo f) (hp:P∈ r.wet) (i:ℕ):
  (r.w.v) (r.zoom f i P- f P)≤ 1:=by
 induction i with
 | zero=> simp [zoom]
 | succ i ih=>
  suffices (r.w.v) (r.zoom f (i+1) P- r.zoom f i P)≤ 1 by
   rw [←sub_add_sub_cancel _ (r.zoom f i P)]
   exact (r.p.nonarch _ _).trans (max_le this ih)
  unfold zoom
  rw [pow_succ',mul_smul,pow_succ',
   ← mul_div_mul_left (f (r.q.val^i• P)) _ (show (r.q.val:ℂ)≠ 0 by exact_mod_cast r.q.prop.ne_zero),
   ← sub_div]
  change (E.rho r.w) P< (r.w.v r.s)^8 at hp
  have a:=E.rho_nsmul_le r.w (r.q.val^i) P
  have m:=h.mult (a.trans_lt (r.in_disk hp)) r.q.val
  rw [map_div₀,map_mul]
  refine (div_le_one (mul_pos (r.w.v.pos (by exact_mod_cast r.q.prop.ne_zero))
   (r.w.v.pos (r.nzq i)))).mpr (m.trans ?_)
  rw [sq]
  refine (mul_le_mul_of_nonneg_right a (E.rho_nonneg ..)).trans ?_
  rw [zoom_exact hp i,mul_left_comm,←sq,r.vq,←r.size,mul_comm ((r.w.v r.s)^16)]
  refine mul_le_mul_of_nonneg_left ?_ (r.w.v.nonneg _)
  exact (pow_le_pow_left₀ (E.rho_nonneg ..) hp.le 2).trans_eq (by rw [←pow_mul])
lemma Echo.add (h:r.Echo f) (hp:P∈ r.wet) (hq:Q∈ r.wet) (i:ℕ):
  r.p.Same (16*i+8) (r.zoom f i (P+Q)) (r.zoom f i P+ r.zoom f i Q):=by
 unfold Fog.Same Fog.B zoom
 rw [smul_add,← add_div,← sub_div,r.p.r_add]
 rw [show r.p.r (16*i)= (r.w.v r.s)^(16*i) from by
  simpa [Fog.r] using zpow_natCast (r.w.v r.s) (16*i)]
 change (r.w.v) (defect f _ _/ _)≤ _* (r.w.v r.s)^ (8:ℤ)
 change (E.rho r.w) P< (r.w.v r.s)^8 at hp
 change (E.rho r.w) Q< (r.w.v r.s)^8 at hq
 have p:=(E.rho_nsmul_le r.w (r.q.val^i) P).trans_lt (r.in_disk hp)
 have q:=(E.rho_nsmul_le r.w (r.q.val^i) Q).trans_lt (r.in_disk hq)
 rw [map_div₀,div_le_iff₀ (r.w.v.pos (r.nzq i))]
 refine (h.bound p q).trans ?_
 rw [zoom_exact hp,zoom_exact hq,←r.idq i,
  show (r.w.v r.s)^(8:ℤ)= (r.w.v r.s)^8 from zpow_natCast _ 8]
 have a:=mul_le_of_le_one_right (E.rho_nonneg r.w P) (r.in_disk hq).le
 calc
  _= (r.w.v ((r.q.val:ℂ)^i)* ((E.rho r.w) P* (E.rho r.w) Q))*
    r.w.v ((r.q.val:ℂ)^i):=by ring
  _≤ _:=mul_le_mul_of_nonneg_right
   (mul_le_mul_of_nonneg_left (a.trans hp.le) (r.w.v.nonneg _)) (r.w.v.nonneg _)
lemma Star.echo (h:r.Star A):r.Echo (r.l A):=by
 have in_sky (P) (hp:P∈ r.sky) (Q) (hq:Q∈ r.sky):P+Q∈ r.sky:=by
   change (E.rho r.w) P< 1 at hp
   change (E.rho r.w) Q< 1 at hq
   change (E.rho r.w) _< 1
   exact (OAI_S2Pin.NumberTheory.RankCircuits.EC.Model.rho_ultra E.toModel r.w P Q).trans_lt (max_lt hp hq)
 refine ⟨by simp [l],fun P hp=> ?_,fun P hp Q hq=> ?_⟩
 · exact ((h.ell_l.translate P (fun X hx=> in_sky X hx P hp)).sub
     ((E.T.ell_const (r.l A P)).add h.ell_l)).congr fun X _=> by
       rw [defect,add_comm X P]
 · rw [defect,sub_eq_add_neg]
   refine (r.p.nonarch _ _).trans (max_le ?_ ?_)
   · rw [show r.p.v= r.w.v from rfl,h.l_eq (in_sky P hp Q hq)]
     exact (show (E.rho r.w) (P+Q)< 1 from in_sky P hp Q hq).le
   · rw [r.p.v.map_neg]
     refine (r.p.nonarch _ _).trans (max_le ?_ ?_)
     · exact (h.l_eq hp).le.trans (show (E.rho r.w) P< 1 from hp).le
     · exact (h.l_eq hq).le.trans (show (E.rho r.w) Q< 1 from hq).le
variable (r)
def ice (i:ℕ) (P):=r.zoom (r.l r.beacon) i P/ r.s^8
lemma ice_tap (i:ℕ):r.Tap (r.ice i):=by
 have maps: ∀ t∈ r.wet,(r.q.val^i)• t∈ r.sky:=by
   intro t ht
   change (E.rho r.w) _< 1
   exact (E.rho_nsmul_le r.w (r.q.val^i) t).trans_lt (r.in_disk ht)
 constructor
 · apply ell_scale
   unfold zoom
   apply ell_scale
   simpa only [natCast_zsmul] using r.beacon_star.ell_l.pull ((r.q.val^i:ℕ):ℤ)
    (s':=r.wet) (by simpa)
 · intro P hp
   unfold ice zoom
   rw [map_div₀,map_pow,map_div₀,r.beacon_star.l_eq (maps P hp),zoom_exact hp]
   rw [mul_div_cancel_left₀ _ ((map_ne_zero (r.w.v)).mpr (r.nzq i))]
lemma ice_add (hp:P∈ r.wet) (hq:Q∈ r.wet) (i:ℕ):
  r.p.Same (16*i) (r.ice i (P+Q)) (r.ice i P+ r.ice i Q):=by
 unfold ice Fog.Same
 rw [← add_div,← sub_div]
 exact (Fog.B.div (r.beacon_star.echo.add hp hq i) (r.p.ts.pow _)).mono (by omega)
def heat (_:Rain J) (A t):=E.T.zeta (t+A)- E.T.zeta A
def fire (i:ℕ):=r.zoom (r.heat r.beacon) i
def smoke (i:ℕ) (A t):=r.fire i t- r.heat A t
variable {r}
lemma Star.heat (h:r.Star A):r.Echo (r.heat A):=by
 refine ⟨by simp [Rain.heat],fun P hp=> ?_,fun P hp Q hq=> ?_⟩
 · refine ((E.T.ell_zeta_sub (P+A) A
     (fun _ ht=> r.dry_ne (r.dry_plus ht (r.dry_plus hp h.dry)))
     (fun _ ht=> r.dry_ne (r.dry_plus ht h.dry))).sub
      (E.T.ell_const (r.heat A P))).congr ?_
   intro Q _
   rw [← add_assoc,add_comm Q P]
   unfold defect Rain.heat
   ring
 · change (E.rho r.w) P< 1 at hp
   change (E.rho r.w) Q< 1 at hq
   have add:=(OAI_S2Pin.NumberTheory.RankCircuits.EC.Model.rho_ultra E.toModel r.w P Q).trans_lt (max_lt hp hq)
   have eq:P+A+(Q+A)= P+Q+A+A:=by abel
   have ds:(E.rho r.w) (P+Q+A+A)= 1:=by
     rw [add_assoc]
     exact r.dry_plus add h.twice.dry
   rw [show defect (r.heat A) P Q= E.T.slope (P+A) (Q+A)- E.T.slope (P+Q+A) A by
     unfold defect Rain.heat Theta.slope; rw [eq]; ring]
   rw [sub_eq_add_neg]
   refine (r.p.nonarch _ _).trans (max_le ?_ ?_)
   · exact r.slope (r.dry_plus hp h.dry) (r.dry_plus hq h.dry) (by rw [eq]; exact ds)
   · rw [r.p.v.map_neg]
     exact r.slope (r.dry_plus add h.dry) h.dry ds
lemma Star.heat_change {B} (h:r.Star A) (k:r.Star B) (hp:(E.rho r.w) P< 1):
   (r.w.v) (r.heat A P- r.heat B P)≤ 1:=by
 rcases eq_or_ne A B with rfl|ne
 · simp
 have d:r.Star (A-B):=⟨(grid _).sub_mem h.1 k.1,sub_ne_zero.mpr ne⟩
 have e:P+B+(A-B)= P+A:=by abel
 have e' :B+ (A-B)= A:=by abel
 rw [show r.heat A P- r.heat B P= E.T.slope (P+B) (A-B)- E.T.slope B (A-B) by
   unfold Rain.heat Theta.slope; rw [e,e']; ring]
 rw [sub_eq_add_neg]
 refine (r.p.nonarch _ _).trans (max_le ?_ ?_)
 · exact r.slope (r.dry_plus hp k.dry) d.dry (by rw [e]; exact r.dry_plus hp h.dry)
 · rw [r.p.v.map_neg]
   exact r.slope k.dry d.dry (by rw [e']; exact h.dry)
lemma Star.smoke (h:r.Star A) (i):r.Drop (r.smoke i A):=by
 constructor
 · have maps (t) (ht:t∈ r.wet):(E.rho r.w) (r.q.val^i• t)< 1:=by
    exact (E.rho_nsmul_le r.w (r.q.val^i) t).trans_lt (r.in_disk ht)
   have h₁:=E.T.ell_zeta (s:=r.wet) ((r.q.val^i:ℕ):ℤ) r.beacon A
    (fun t ht=> by rw [natCast_zsmul]; exact r.dry_ne (r.dry_plus (maps t ht) r.beacon_star.dry))
    (fun _ ht=> r.dry_ne (r.dry_plus (r.in_disk ht) h.dry))
   simp only [natCast_zsmul,Int.cast_natCast] at h₁
   rw [Nat.cast_pow] at h₁
   refine (ell_scale (h₁.sub (E.T.ell_const
    (E.T.zeta r.beacon- (r.q.val:ℂ)^i* E.T.zeta A))) ((r.q.val:ℂ)^i)).congr ?_
   intro t _
   unfold Rain.smoke fire zoom Rain.heat
   rw [div_sub' (r.nzq i)]
   ring
 · intro t ht
   unfold Rain.smoke fire
   rw [←sub_add_sub_cancel _ (r.heat r.beacon t)]
   exact (r.p.nonarch _ _).trans (max_le (r.beacon_star.heat.err ht i)
    (r.beacon_star.heat_change h (r.in_disk ht)))
lemma fire_add (hp:P∈ r.wet) (hq:Q∈ r.wet) (i:ℕ):
  r.p.Same (16*i) (r.fire i (P+Q)) (r.fire i P+ r.fire i Q):=
 (r.beacon_star.heat.add hp hq i).mono (by omega)
end Rain
end OAI.NumberTheory.RankCircuits.Crystal
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal
open EC
namespace Rain
variable {E:Env} {J:Job E} (r:Rain J)
open Series Sheet Multiset
abbrev sparse (a:r.page.Pole) (n:ℕ):Series r.p (Grid J.d) ℕ:=(center a).soft n
abbrev spray (a:r.page.Pole) (g:(Grid J.d)) (n:ℕ):Series r.p (Grid J.d) ℕ:=
 (linear {a,a.shift g}).soft n
variable {r} {a:r.page.Pole} {g:Grid J.d} {d n:ℕ} {f:Grid J.d→ ℂ}
lemma sparse_iff:
 (r.sparse a n).At d f↔ Approx n (replicate d a) f:= .rfl
lemma shift_one:shift (replicate d a) g= replicate d (a.shift g):=by
 simp [shift]
lemma spray_iff:
  (r.spray a g n).At d f↔
  Approx n (replicate d a+ replicate d (a.shift g)) f:=by
 rw [spray,linear_at,show ({a,a.shift g}:r.page.Basket)= {a}+{a.shift g} by simp,smul_add]
 simp [nsmul_singleton]
lemma spray_left (h:(r.sparse a n).At d f):
  (r.spray a g n).At d f:=
 spray_iff.mpr ((sparse_iff.mp h).inflate le_self_add)
lemma spray_right (h:(r.sparse a n).At d f) (hd:d< J.d^ 2):
  (r.spray a g n).At d (fun t=> f (t+g)):=
 spray_iff.mpr (((sparse_iff.mp h).turn (by simpa) g).inflate
  (by rw [shift_one]; exact le_add_self))
lemma sparse_fr (h:(r.sparse a n).At d f):(r.soft n).Fr (d+2) f:=
 (sparse_iff.mp h).crystal (by simp)
theorem collect (a:r.page.Pole) (pos:0< d) (lim:4*d< J.d^ 2)
   (bd: ∀ t,r.p.B 0 (f t))
   (delta: ∀ g:(Grid J.d),g≠ 0→ (r.spray a g n).At d (fun t=> f (t+g)-f t)):
   (r.soft n).Fr (d+6) (fun t=> r.s* f t):=by
 have ha:a∈ replicate d a:=by exact mem_replicate.mpr ⟨pos.ne',rfl⟩
 refine (primitive_pair (n:=n) (r.p.teq.mpr r.unitM) ha
   (by simpa) ?_ bd ?_).elim ?_
 · intro g hg
   rw [shift_one]
   refine disjoint_left.mpr fun hx hy=> hg (Subtype.ext ?_)
   have h:=congrArg Pole.val ((mem_replicate.mp hy).2.symm.trans (mem_replicate.mp hx).2)
   simpa using h
 · intro g
   rw [shift_one]
   rcases eq_or_ne g 0 with rfl|hne
   · rw [diff_zero]; exact mild_zero.approx
   · exact spray_iff.mp (delta g hne)
 · rintro c ⟨hc,h⟩
   have k:=(sparse_fr (sparse_iff.mpr h)).smul (r.page.p.ts.down.mono (by decide))
   exact (k.add ((bead_fr a r.pin).soft.smul hc)).congr fun t=> by
     change _= r.s* (f t- c*r.page.η a t)+ c* (r.s*r.page.η a t)
     ring
lemma spray_div {i:ℕ} (h:(r.spray a g (n+i)).At d f)
  (bd: ∀ t,r.p.B i (f t)):
  (r.spray a g n).At d (fun t=> f t/ r.s^i):=by
 simp only [div_eq_mul_inv,mul_comm _ (r.s^i)⁻¹]
 refine spray_iff.mpr ((spray_iff.mp h).scale (r.p.ts.pow i).inv.down (by omega) ?_)
 exact fun t=> ((r.p.ts.pow i).inv.down.mul (bd t)).mono (by omega)
theorem collect_small (a:r.page.Pole) (pos:0< d) (lim:4*d< J.d^ 2)
  (bd: ∀ t,r.p.B 1 (f t))
  (delta: ∀ g:(Grid J.d),g≠ 0→ (r.spray a g (n+1)).At d (fun t=> f (t+g)-f t)):
  (r.soft n).Fr (d+6) f:=by
 have hs:r.s≠ 0:=r.p.ts.ne
 have h (t):r.p.B 0 (f t/ r.s):=(bd t).div r.p.ts
 simpa [← mul_div_assoc,hs] using collect (n:=n) a pos lim (f:=fun t=> f t/ r.s) h
  (fun g hg=> by
   simpa [sub_div] using spray_div (delta g hg) (fun _=> (bd _).sub (bd _)))
end Rain
end OAI.NumberTheory.RankCircuits.Crystal
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof
open Config
open Flow (Ports Test Read)
variable {P:Flow.Ports} {α β:Type}
lemma test_cases (R:Test P α→ Prop)
  (zero:R 0)
  (add: ∀ t u,R t→ R u→ R (t+u))
  (exact: ∀ (d:ℝ) {A:Type} (f:α→ A),R (.exact d f))
  (probe: ∀ d l f,R (.probe d l f)) (t):R t:=by
 induction t using Test.induction with
 | zero=> exact zero
 | step r t ih=>
  apply add _ _ _ ih
  rcases r with ⟨d,_|l,f⟩
  · exact exact d f
  · exact probe d l f
lemma test_contains {t:Test P α} {r} (hr:r∈ t): ∃ u,t= {r}+ u:=by
 obtain ⟨u,h⟩:=Multiset.exists_cons_of_mem (show _∈ t.reads from hr)
 exact ⟨u,h.trans (Multiset.singleton_add ..).symm⟩
def foldTest {M:Type*} [AddCommMonoid M] (F:Read P α→ M):
  Test P α →+ M where
 toFun t:=(t.reads.map F).sum
 map_zero' :=rfl
 map_add' t u:=by
  rw [show (t+u).reads= t.reads+ u.reads from rfl,
   Multiset.map_add,Multiset.sum_add]
lemma fold_single {M:Type*} [AddCommMonoid M] (F:Read P α→ M) (r):
 foldTest F {r}= F r:=Multiset.sum_singleton _
def tape:Test P α →+ Tape P α:=
 foldTest fun
  | ⟨_,.exact _,_⟩=> 0
  | ⟨d,.probe l,f⟩=> Tape.read d l f
variable (S:Scene) (K:Type) [Field K]
def manifest:Test P α →+ Config S K α:=
 foldTest fun
  | ⟨d,.exact _,f⟩=> send d f
  | ⟨_,.probe _,_⟩=> 0
@[simp] lemma tape_exact (d:ℝ) (f:α→ β):tape (P:=P) (.exact d f)= 0:=by
 rw [tape,Test.exact,fold_single]; rfl
@[simp] lemma tape_probe (d l) (f:α→ P.Val l):
  tape (.probe d l f)= Tape.read d l f:=by
 rw [tape,Test.probe,fold_single]; rfl
@[simp] lemma manifest_exact (d:ℝ) (f:α→ β):
  manifest S K (P:=P) (.exact d f)= send d f:=by
 rw [manifest,Test.exact,fold_single]; rfl
@[simp] lemma manifest_probe (d l) (f:α→ P.Val l):
  manifest S K (.probe d l f)= 0:=by
 rw [manifest,Test.probe,fold_single]; rfl
lemma good_manifest (t:Test P α):(manifest S K t).Good:=by
 induction t using test_cases<;> simp [*]
lemma tape_pull (t:Test P α) (f:β→ α):
  tape (t.pull f)= Tape.pull f (tape t):=by
 induction t using test_cases<;> simp [*,Tape.pull_read]
lemma manifest_pull (t:Test P α) (f:β→ α):
  manifest S K (t.pull f)= pull f (manifest S K t):=by
 induction t using test_cases<;> simp [*]
lemma tape_contains {t:Test P α} {d l f} (h:Read.probe d l f∈ t):
  (⟨d,l,f⟩:Query P α)∈ tape t:=by
 obtain ⟨u,e⟩:=test_contains h
 rw [show t= Test.probe d l f+ u from e,map_add,tape_probe]
 simp [Tape.read]
lemma manifest_holds {t:Test P α} {d} {f:α→ β} (h:Read.exact d f∈ t):
  (manifest S K t).Holds (S.core d) f:=by
 obtain ⟨u,e⟩:=test_contains h
 rw [show t= Test.exact d f+ u from e,map_add,manifest_exact]
 exact holds_record.add
lemma plain_tape (t:Exact α):tape t= 0:=by
 induction t using test_cases with
 | probe _ l=> exact l.elim
 | _=> simp [*]
lemma widen_tape (t:Exact α):tape (P:=P) (widen t)= 0:=by
 induction t using test_cases with
 | probe _ l=> exact l.elim
 | _=> simp [*]
lemma widen_manifest (t:Exact α):
  manifest S K (P:=P) (widen t)= manifest S K t:=by
 induction t using test_cases with
 | probe _ l=> exact l.elim
 | _=> simp [*]
lemma manifest_scale (t:Test P α) {r:ℝ} (hr:0≤ r):
  manifest S K (t.retime (r* ·))= scale r (manifest S K t):=by
 induction t using test_cases with
 | exact=>
  rw [Test.exact_retime,manifest_exact,manifest_exact,scale_send hr]
 | _=> simp [*]
lemma manifest_shift (t:Test P α) (r:ℝ):
  manifest S K (t.shift r)= shift r (manifest S K t):=by
 induction t using test_cases<;> simp [*]
lemma tape_mix (t:Test P α) (s a b:ℝ):
  Tape.Mix s (tape (t.shift a)) (tape (t.shift b)) (tape (t.shift ((1-s)*a+s*b))):=by
 induction t using test_cases with
 | probe d l f=>
  simp only [Test.probe_shift,tape_probe]
  rw [show d+ ((1-s)*a+s*b)= (1-s)*(d+a)+s*(d+b) by ring]
  exact .read ..
 | add _ _ x y=> simpa using x.add y
 | _=> simp [Tape.Mix.refl]
end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
namespace OAI.NumberTheory.RankCircuits.Square.Prism.Estimate64
open NSA Growth
noncomputable section
variable {K:Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {a b c d e f g h:K}
theorem down (p:0≤a) (r:a≤b):Grow 2 a b:=
 Grow.of_abs_le ((abs_of_nonneg p).le.trans (r.trans (le_abs_self _)))
theorem absDown (r:|a|≤b):Grow 2 a b:=Grow.of_abs_le (r.trans (le_abs_self _))
theorem twice (p:Grow 2 a b):Grow 2 (2*a) b:=by rw [two_mul];exact p.add p
theorem four (p:Grow 2 a b):Grow 2 (4*a) b:=by
 rw [show 4*a=2*(2*a) by ring];exact twice (twice p)
theorem dif (p:Grow 2 a e) (q:Grow 2 b e):Grow 2 (a-b) e:=by
 rw [sub_eq_add_neg]
 exact p.add (Grow.trans (Grow.of_abs_le (abs_neg b).le) q)
theorem subOf (p:Grow 2 (a-b) e) (q:Grow 2 b e):Grow 2 a e:=by
 simpa only [sub_add_cancel] using p.add q
theorem laxBound (i:Lax e a b) (p:0≤a) (q:Grow 2 b e):Grow 2 a e:=by
 rcases i with i|i
 · exact (down p i).trans q
 · exact subOf (Much.grow i) q
theorem near (i:¬ Grow 2 e a) (p:b-c≤a):Lax e b c:=by
 rcases le_total b c with h|h
 · exact .inl h
 · exact .inr (Grow.trans_much (down (sub_nonneg.mpr h) p) i)
theorem shift (i:Lax e a b) (p:c-d≤a-b):Lax e c d:=by
 rcases i with i|i
 · exact .inl (sub_nonpos.mp (p.trans (sub_nonpos.mpr i)))
 · exact near i p
theorem plus (i:Lax e a b) (j:Lax e c d) (p:f-g≤a-b+(c-d)):Lax e f g:=
 shift (i.add j) (p.trans_eq (by ring))
theorem flip (i:¬ Grow 2 e a):¬ Grow 2 e (-a):=
 fun q=>i (q.trans (Grow.of_abs_le (abs_neg a).le))
theorem prod (i:¬ Grow 2 e a) (j:Grow 2 b f) (p:f≠0):¬ Grow 2 (e*f) (a*b):=by
 intro h
 apply i
 obtain ⟨n,hn⟩:=h.trans ((Grow.refl a).mul j)
 refine ⟨n,?_⟩
 rw [abs_mul,abs_mul] at hn
 exact le_of_mul_le_mul_right (by simpa only [mul_assoc] using hn) (abs_pos.mpr p)
theorem inverse (h:Grow 2 a b) (p:b≠0):Grow 2 (b⁻¹*a) 1:=by
 simpa only [inv_mul_cancel₀ p] using (Grow.refl b⁻¹).mul h
theorem smallSum (i:¬ Grow 2 e a) (j:¬ Grow 2 e b):¬ Grow 2 e (a+b):=Much.add i j
theorem tinySquare (i:¬ Grow 2 e a) (j:Grow 2 b a) (p:a≠0):¬ Grow 2 (e*a) (b^2):=by
 rw [sq]
 exact Grow.trans_much (j.mul (Grow.refl b)) (prod i j p)
end
end OAI.NumberTheory.RankCircuits.Square.Prism.Estimate64
end
