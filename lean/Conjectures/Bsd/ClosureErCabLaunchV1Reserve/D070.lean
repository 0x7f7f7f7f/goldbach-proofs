import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D067
section
-- SPDX-License-Identifier:Apache-2.0
-- Selected terms adapted from Yao Xu,cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostEq → PE86,AlmostLE → PL86,Much → PM86
open OAI.NumberTheory.RankCircuits.Growth renaming Grow → Gr86
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism
open NumberField DeskTheory Spectrum
open Flow (Ctx Ports Read Test)
variable {p:Nat.Primes}{S:Scene}{α:Type}
variable {K:Type} [Field K][NumberField K][IsGalois ℚ K]
  {ν:FinEmb K p}{J:ℤ}{P:WPrism ν J}
variable {L:Type} [Fintype L]
section
variable {A:Type*} [NormedCommRing A][WBase A][NormedAlgebra (Cp p) A]
lemma over_dvd {φ:L → Node K J} (inj:Function.Injective φ)
    {m:L → ℕ}{x:Over K (W p A)}
    (h:∀ i,P.overMap A (P.β (φ i) ^ m i) ∣ x) :
    P.overMap A (∏ i,P.β (φ i) ^ m i) ∣ x:=by
  let q:=Function.extend φ m (fun _=>0)
  let f:L ↪ Node K J:=⟨φ,inj⟩
  have e (i):q (f i) = m i:=inj.extend_apply ..
  simp_rw [map_pow] at h
  have d:=(P.prod_overMap_beta_dvd (Finset.univ.map f) q x).mpr (by
    intro j mj
    obtain ⟨i,_,rfl⟩:=Finset.mem_map.mp mj
    rw [e]
    exact h i)
  simp_rw [Finset.prod_map,e] at d
  simp_rw [map_prod,map_pow]
  exact d
end
lemma value_stack {D:P.Pane}{w:World S p α}{E:Frame S}{c:Band}
    (j:Node K J) (φ:L → Node K J) (inj:Function.Injective φ)
    (hit:∀ i,P.c j (φ i) = P.e j.1)
    {n:ℕ}{m:L → ℕ} (kn:n + ∑ i,m i ≤ D.k)
    (deep:P.e j.1 * D.k ≤ D.d)
    {f g:α → 𝓞 K}
    (low:∀ i,P.overMap _ (P.β (φ i) ^ m i) ∣ wave w E c f)
    (high:P.overMap _ (P.β j ^ n) ∣ wave w E c g) :
    Value D w E c (solo (f-g)) (((P.e j.1 * n * ∑ i,m i:ℕ):ℝ) * P.μ):=by
  let x:=P.β j ^ n
  let y:=∏ i,P.β (φ i) ^ m i
  have ne (i):j ≠ φ i:=fun e=>
    (P.e_pos j.1).ne ((P.c_self j).symm.trans ((congrArg (P.c j) e).trans (hit i)))
  have eq (i):box (P.β j) (P.β (φ i)) = box (P.β j) (P.U ^ P.e j.1):=by
    rw [P.box_beta (ne i),hit]
  have into {z} (hz:z ∈ box (P.β j) (P.U ^ P.e j.1)):z^D.k ∈ box x y:=
    coat_prod (s:=Finset.univ) (f:=fun i=>P.β (φ i))
      (fun i _=>(eq i).symm ▸ hz) m n D.k (kn.trans (Nat.le_succ _))
  refine solo_box (x:=x) (y:=y) (box_le (into ?_) ?_) ?_ ?_
  · rw [← P.box_switch (P.beta_dvd_X j)]
    exact box_right _ _
  · obtain ⟨a,e⟩:=pow_dvd_pow P.U deep
    rw [e,pow_mul]
    exact Ideal.mul_mem_right _ _ (into (box_right _ _))
  · dsimp only [x,y]
    rw [mult_prod (fun i _=>(P.beta_beta (ne i)).powers n _),
      Finset.mul_sum,← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl (fun i _=>?_)
    rw [(P.beta_beta (ne i)).mult_powers,P.mult_beta_beta (ne i),hit,
      ← pow_mul,mul_assoc]
  · obtain ⟨a,ha⟩:=high
    obtain ⟨b,hb⟩:=over_dvd inj low
    refine ⟨-a,b,?_⟩
    rw [map_sub,hb,ha]
    exact (sub_eq_neg_add _ _).trans (congrArg₂ _
      (mul_neg (P.overMap _ x) a).symm rfl)
end OAI.NumberTheory.RankCircuits.WPrism
end
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Ballet
open NSA ScaleSeq Growth HX Square Assembly Pas Sticky St
open Prism (lane)
variable {G:Scale}{κC:HX.Sig G}{C:HX G κC}{κH:HX.Sig G}{H:HX G κH}{t:Roof G}{w:Curve C H t}
 {V:C.Obj}{V':HPrime→H.Obj}{a:w.Bundle V V'}
variable {d:Recipe}{q:Strip}{ε:(fixed ℝ)}
variable {p:Play d q ε V}{z:G.R}{m K:ℝ}
set_option synthInstance.maxSize 2048 in
structure Session (p:Play d q ε V) (a:w.Bundle V V') (m K:ℝ) (z:G.R)
   (S:ℕ→V.Flag) (r:d.Run) where
 main:V.Flag
 mem:V.Flag
 main_fits:main.Fits t.h
 mem_fits:mem.Fits t.h
 main_in:Span main (p.center (some r)) 0
 mem_in:Span mem (p.store S r.val) 0
 laws:Laws p a m K z
 run:p.Run K S
private lemma sc86 {X:V.Flag}{r u:ℝ} (j:Jog X 0 r) (h:0≤u):Jog (X.scale (std u) (G.mod_std u)) 0 (u*r):=
 j.scale₀ h
private lemma shift86 {a b c d:G.R} (h:PL86 2 a b) (e:c-d=a-b):PL86 2 c d:=by
 rw [PL86,e];exact h
private lemma tiny86 {X Y:V.Flag} (h:Span X Y 0):PM86 2 (X.nd Y) 1:=by
 rw [Span,Capped,EmbedStd.zero,PL86,sub_zero,max_eq_left (X.nd_nonneg Y)] at h
 exact h
namespace Session
variable {S:ℕ→V.Flag}{r:d.Run}
variable (s:Session p a m K z S r)
def origin:=s.main.prod s.mem
def target (_s:Session p a m K z S r):=
 (p.ante (some r)).prod (p.compare (nr r))
def price (X):=cost (a.prod a) ε m X s.target
set_option synthInstance.maxSize 2048 in
structure Reach (x:ℝ) (X:(HX.Obj.prod V V).Flag):Prop where
 move:Jog X s.origin (radius d q x)
 cap:Capped (s.price X - s.price s.origin) (toll d q m K x)
lemma fits:s.origin.Fits t.h:=s.main_fits.prod s.mem_fits
lemma close:
   Span s.mem ((p.M 0).move (p.Y (std (φ d r.val)))) (20*room d q K):=
 s.mem_in.touch ((s.run.approx _ r.isLt.le).move _)
lemma ori:Span s.origin (p.spot r p.y) (24*room d q K):=by
 have R:=room_bounds d q s.laws.fit.one
 refine s.laws.fit.wide.span ?_ ?_
 · exact (s.main_in.touch (s.laws.fit.pin_main p.live_y r)).mono (by linarith [R.1])
 · exact (s.close.trans (s.laws.fit.pin_store p.live_y r (Or.inl rfl))).mono (by linarith)
lemma tgt:Span s.target (p.spot r p.x) (4*room d q K):=
 s.laws.fit.wide.span (s.laws.fit.pin_main p.live_x r)
   (s.laws.fit.pin_store p.live_x r (Or.inr rfl))
lemma idle (x y) (le:x ≤ y) X (re:s.Reach x X):s.Reach y X:=
 ⟨re.move.mono (radius_mono d q le),re.cap.mono (toll_mono d q s.laws.mp s.laws.fit.one le)⟩
variable [C.Compact][w.Graded]
lemma charge {X Y W:(HX.Obj.prod V V).Flag} (wk:Working p a K r W)
   (Xj:Jog X s.origin (50*room d q K))
   (Yj:Jog Y s.target (50*room d q K)) {u:ℝ}
   (lo:0 ≤ u) (hi:u ≤ 2*room d q K):
   Capped (cost (a.prod a) ε m (X+W.scale (std u) (G.mod_std u)) Y - cost (a.prod a) ε m X Y)
     (u*rate d q m K):=
 let pos:=(room_bounds d q s.laws.fit.one).1
 Key.step wk s.laws.floor.pair s.laws.mp.le (Xj.fits s.fits)
   ((Xj.span.trans s.ori).mono (by linarith)) ((Yj.span.trans s.tgt).mono (by linarith)) lo (by linarith)
lemma start:∃ X,s.Reach 0 X∧Span X (p.opening S r) 0:=by
 let u:=Prism.rampAmt d q r.val
 have lo:0 ≤ u:=Prism.rampAmt_nn ..
 have hi:u ≤ 2*(q.δ d*q.C):=
   (Prism.rampAmt_le d q r.isLt.le).trans (by rw [mul_left_comm];exact le_rfl)
 have rb:=room_bounds d q s.laws.fit.one
 refine ⟨s.origin+(p.prime r).scale (std u) (G.mod_std u),⟨?_,?_⟩,?_⟩
 · exact ((sc86 (s.laws.fit.prime_jog r) lo).install _).mono
     (by unfold radius;linarith)
 · have nn:0 ≤ 50*room d q K:=by linarith [rb.1]
   refine (s.charge (s.laws.prime r) ((Jog.refl _).mono nn)
     ((Jog.refl _).mono nn) lo (by linarith [rb.2.2.1])).mono ?_
   unfold toll
   gcongr
   · exact (rate_pos _ _ s.laws.mp s.laws.fit.one).le
   · linarith
 · rw [Play.preload]
   exact (s.laws.fit.wide.span s.main_in s.mem_in).add_right _
lemma half {x X Y} (hx:s.Reach x X) (hy:s.Reach x Y):
   s.Reach x (X.seg Y (std (1/2:ℝ))):=by
 refine ⟨hx.move.half hy.move,?_⟩
 have c:=s.laws.floor.pair.cost_mid (a.prod a) s.laws.mp.le
   (hx.move.fits s.fits) (hy.move.fits s.fits) s.target
 rw [← price,← price,← price] at c
 refine (((hx.cap.add hy.cap).div (b:=2) (by norm_num)).mono (by linarith)).down ?_
 rw [EmbedStd.ofNat]
 exact shift86 c (by ring)
lemma dip_charge {X W:(HX.Obj.prod V V).Flag} (wk:Working p a K r W)
   (Xj:Jog X s.origin (7*room d q K)) (b x h)
   (dip:Jog (p.dip (nr r) b x h) 0 (2*room d q K))
   {u} (lo:0 ≤ u) (hi:u ≤ 2*room d q K):
   Capped (s.price (X+p.dip (nr r) b x h+W.scale (std u) (G.mod_std u) +
     p.dip (nr r) (-b) x h) - s.price X) (u*rate d q m K):=by
 have pos:=(room_bounds d q s.laws.fit.one).1
 have j:=(dip.install X).trans Xj
 have c₁:=s.laws.floor.pair.cost_drag (a.prod a) s.laws.mp.le
   (Xj.fits s.fits) (dip.fits HX.Obj.Flag.fits_zero) s.target
 have c₂:=s.charge wk (j.mono (by linarith))
   ((dip.install s.target).mono (by linarith)) lo hi
 have j':=((sc86 (Key.jog wk) lo).install _).trans j
 have c₃:=s.laws.floor.pair.cost_drag (a.prod a) s.laws.mp.le
   (j'.fits s.fits) ((p.dip_jog (nr r) (-b) x h).fits HX.Obj.Flag.fits_zero)
   (s.target+p.dip (nr r) b x h)
 rw [show s.target+_+_=s.target from p.dip_cancel ..] at c₃
 unfold price
 have v:=s.laws.dip_cancel r b x h
 rw [←sub_zero (_+_)] at v
 refine c₂.down (shift86 (AlmostLE.add (AlmostLE.add c₃ c₁) (AlmostEq.le v)) ?_)
 ring
lemma kick {X W} (wk:Working p a K r W) {x h:ℝ}
   (xn:0 ≤ x) (hn:0 < h) (le:x+h ≤ q.C)
   (re:s.Reach x X) (b:ℝ) (hb:IsSign b):
   s.Reach (x+h) (p.kick (nr r) W b x h X):=by
 obtain ⟨pos,-,bd,-⟩:=room_bounds d q s.laws.fit.one
 have rx:radius d q x ≤ 6*room d q K:=by
   refine (radius_mono d q (show x ≤ q.C by linarith)).trans ?_
   unfold radius
   linarith
 have lo:=mul_nonneg (q.δ_pos d).le hn.le
 have u:q.δ d*h ≤ room d q K:=by nlinarith [q.δ_pos d]
 have hi:q.δ d*h ≤ 2*room d q K:=by linarith
 have j:=((sc86 (s.laws.fit.shake_jog (nr r) b) lo).install X).trans re.move
 rw [hb.abs,mul_one] at j
 constructor
 · have d₁:=j.add_right (p.dip (nr r) b x h)
   have d₂:=(((sc86 (Key.jog wk) lo).install _).trans d₁).add_right
     (p.dip (nr r) (-b) x h)
   rw [show s.origin+_+_=s.origin from p.dip_cancel ..] at d₂
   exact d₂.mono (by unfold radius;apply le_of_eq;ring)
 · have c₁:=s.charge (s.laws.shake r b hb)
     (re.move.mono (by linarith)) ((Jog.refl _).mono (by linarith)) lo hi
   rw [← price,← price] at c₁
   have c₂:=s.dip_charge wk (j.mono (by linarith)) b x h
     ((p.dip_small _ hb xn hn.le le).mono (by linarith)) lo hi
   have c:=(c₂.add c₁).add re.cap
   rw [sub_add_sub_cancel,sub_add_sub_cancel] at c
   exact c.mono (by unfold toll;apply le_of_eq;ring)
lemma paid:∃ Y,s.Reach q.C Y∧Span Y (p.ending S r) 0:=by
 obtain ⟨W,gw,wk⟩:=s.laws.gate r
 have approach:=s.run.approach r W gw s.Reach s.start s.idle
   (fun _ _ x h le _ re=>s.half (s.kick wk x h le re _ (Or.inl rfl))
     (s.kick wk x h le re _ (Or.inr rfl)))
 obtain ⟨Y,j,e,c⟩:=Recovery.close (a:=(a.prod a)) (ε:=ε) (m:=m)
   (X:=s.origin) (U:=s.target) (base:=s.price s.origin)
   (P:=p.ending S r) (bound:=toll d q m K q.C) (r:=radius d q q.C)
   (fun i pos=>
     let ⟨Y,re,ep⟩:=approach i pos
     ⟨Y,re.move,ep,re.cap⟩)
 exact ⟨Y,⟨j,c⟩,.of_tiny e⟩
lemma paid_grade {Y} (re:s.Reach q.C Y):
   Capped
     ((cost a ε m Y.left (p.ante (some r)) - cost a ε m s.main (p.ante (some r))) +
      (cost a ε m Y.right (p.compare (nr r)) - cost a ε m s.mem (p.compare r.val)))
     (bill d q m K):=by
 have switch:Capped
     (cost a ε m s.mem (p.compare (nr r)) - cost a ε m s.mem (p.compare r.val))
     ((m/2)*(41*room d q K*(K*q.δ d))):=by
   rw [cost,cost,add_sub_add_left_eq_sub,← mul_sub]
   exact (s.laws.fit.compare_switch r s.close).scale (by linarith [s.laws.mp])
 have c:=s.laws.floor.cost_grade a s.laws.mp.le (re.move.fits s.fits)
   (p.ante (some r)) (p.compare (nr r))
 have o:=s.laws.floor.cost_prod (m:=m) a s.main_fits s.mem_fits
   (p.ante (some r)) (p.compare (nr r))
 have e:=re.cap
 unfold price target origin at e
 refine ((e.add e).mono (by rw [two_mul]) |>.add switch).down ?_
 have d:=AlmostLE.add c (AlmostEq.le o)
 exact shift86 (AlmostLE.add d d) (by ring)
theorem settle:
   ∃ F U:V.Flag,Jog F s.main (radius d q q.C)∧Jog U s.mem (radius d q q.C) ∧
     Span F (p.goal r) 0∧Span U (p.store S (nr r)) 0 ∧
     Capped
       ((cost a ε m F (p.ante (some r)) - cost a ε m s.main (p.ante (some r))) +
        (cost a ε m U (p.compare (nr r)) - cost a ε m s.mem (p.compare r.val)))
       (bill d q m K):=by
 obtain ⟨Y,re,span⟩:=s.paid
 unfold Play.ending at span
 have h:=s.laws.fit.wide.seat_bound (p.goal r) (p.store S (nr r)) Y
 have l:=tiny86 span
 have j:=Much.mul_bounded l (Much.grow l)
 have m {x:G.R} (b:x^2≤Y.nd ((p.goal r).prod (p.store S (nr r)))^2*2):PM86 2 x 1:=by
   rw [pow_two (Y.nd _),mul_two] at b
   exact D37.sq (Grow.trans_much (K36.rise (sq_nonneg _) b) (Much.add j j))
 refine ⟨_,_,?_,?_,?_,?_,s.paid_grade re⟩
 · rw [← show s.origin.left=s.main from HX.Obj.Flag.left_prod ..]
   exact ⟨re.move.nn,⟨fun u=>(Hom.inl V V).preimage_mono (re.move.2.cut u),
     fun u=>(Hom.inl V V).preimage_mono (re.move.2.back u)⟩⟩
 · rw [← show s.origin.right=s.mem from HX.Obj.Flag.right_prod ..]
   exact ⟨re.move.nn,⟨fun u=>(Hom.snd V V).image_mono (re.move.2.cut u),
     fun u=>(Hom.snd V V).image_mono (re.move.2.back u)⟩⟩
 · exact .of_tiny (m (by nlinarith [sq_nonneg (Y.right.nd (p.store S (nr r)))]))
 · exact .of_tiny (m (by nlinarith [sq_nonneg (Y.left.nd (p.goal r))]))
end Session
end OAI.NumberTheory.RankCircuits.Ballet
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Assembly
open NSA Growth HX HX.Obj Square Igneous Freeze VF
variable [PlaceAPI] {z:Archive}
open SQ Eng St Param Filter Collision ScaleSeq
lemma boot_anchor:Anchor z.torque deskScale boot where
 good:=Slot.good37 boot_good (QS_strictMono.monotone (by decide:50000≤500000))
 thin:=by
  refine ⟨boot_small.1,?_⟩
  rw [boot_spec.2.1]
  intro h
  apply Q_gap (by decide:30000<50000)
  have a:=Grow.change h (QS_cmp 30000).1
  simpa only [one_mul,inv_mul_cancel₀ (Q_pos 50000).ne'] using Grow.mul a (Grow.refl (Q 50000))
 deep:=boot_small.2.2
 cheap:=by
  rw [Fixture.tax,div_eq_mul_inv,mul_comm z.torque.K]
  exact (boot_small.2.1.mul_mod (B35.unif z.torque.K_bounds.2 _)).mul_mod boot_small.2.2.mod
namespace Cab
variable {F:Cab z}{k:Steps z}{ε:(fixed ℝ)}{w:ℝ}
section
omit [PlaceAPI]
lemma marker_rate (G:Gear z.rankR):
   G.m*(rate z (x z.rankR (Gear.m G) 0) - rate z (y 0))=G.charge:=by
 unfold Gear.charge rate
 simp only [x,y,zero_add,Real.exp_zero]
 ring
lemma marker_fee (G:Gear z.rankR) (h:Postmarked k ε w):
   (PL86 (deskScale.v) (std G.m*((postage z (x z.rankR (Gear.m G) 0) k).val - (postage z (y 0) k).val)) (std (G.charge*w)*ε^2+ε^3)):=by
 let ι:=z.main.G.ofReal
 have t:ι G.m*((postage z (x z.rankR (Gear.m G) 0) k) - (postage z (y 0) k)) ≤
       ι (G.charge*w)*(z.main.G.res ε)^2:=by
   unfold ι postage
   rw [cast_mul,←sub_mul,←mul_assoc,←cast_sub,←cast_mul,marker_rate,mul_assoc]
   exact mul_le_mul_of_nonneg_left h.ave_le ((cast_le ..).mpr (G.charge_nonneg z.rankR_pos))
 unfold ι at t
 have m:=B35.unif (Much.grow h.eps.2.1) z.main.G
 have c:=z.main.G.mod_std (G.charge*w)
 rw [←Scale.res_std (x:=G.charge*w),←Scale.res_pow m,←Scale.res_mul c (m.pow 2)] at t
 have s:deskScale≤z.main.G:=(QS_strictMono.monotone (by decide:30000≤1000000)).trans (gS_G z)
 have v:=B35.resLe s (c.mul (m.pow 2)) t
 rw [Scale.R.val_mul,Scale.val_ofReal,Scale.R.val_sub] at v
 exact AlmostLE.trans v (AlmostLE.of_le (le_add_of_nonneg_right (pow_nonneg h.eps.1.le _)))
end
def Freight (F:Cab z) (G:Gear z.rankR) (ε:(fixed ℝ)):Prop:=
 ∀ (k:Steps z) (w:ℝ),Postmarked k ε w →
   AnchorPay z.torque deskScale ε (std G.m) (std (G.charge*w)) boot
     (F.spine (x z.rankR (Gear.m G) 0) k) (F.spine (y 0) k)
set_option maxHeartbeats 520000 in
private lemma cap86 : amplitude ≤ testCap:=by
 have h:amplitude<Q 30000:=K36.cap (K36.same _) (Q_gap (by decide:1100<30000)) (Q_pos _)
 exact h.le.trans (le_mul_of_one_le_left (Q_pos _).le (by norm_num))
set_option maxHeartbeats 520000 in
private lemma desk86:amplitude≤20*deskScale.v:=by
 have h:amplitude<deskScale.v:=B35.far (QS_cmp 1100).2
   (Scale.lt_def.mp (QS_strictMono (by decide:1100<30000))) deskScale.v_pos
 exact h.le.trans (le_mul_of_one_le_left deskScale.v_pos.le (by norm_num))
set_option maxHeartbeats 550000 in
private lemma prune86 [Passage][PassagePlus] (A:(z.main.X boot).Flag) (b:A.box (20*deskScale.v)):
 ∃ Z:(z.main.X boot).Flag,Z.box testCap ∧
   PL86 deskScale.v (z.torque.hEnergy boot Z).val (z.torque.hEnergy boot A).val ∧
   ∀ Y:(z.main.X boot).Flag,Y.box amplitude→(Z.nd Y).val≤(A.nd Y).val:=by
 have m:deskScale.Mod 20:=B35.down ((B35.twoMod _).pow 5) (by norm_num) (by norm_num)
 obtain ⟨Z,u,t,n⟩:=(CalSlot.boot' (z:=z)).prune (k:=amplitude) (b:=20*deskScale.v) (Q_pos _)
   desk86 (m.mul (B35.selfMod _)) b
 exact ⟨Z,u.mono cap86,t,fun Y k=>n Y k⟩
set_option maxHeartbeats 260000 in
private lemma box86 [Passage][PassagePlus] (F:Cab z) (k:Steps z) :
    (F.spine (y 0) k).box amplitude:=
 (F.lamp_box boot (ns_std (y 0))).move _
private lemma transfer86 {r ξ a b u v c ε:fixed ℝ}
    (h:PL86 r ξ (a+c*ε^2*u+ε^3)) (t:PL86 r a b) (n:u≤v) (p:0≤c):
    PL86 r ξ (b+c*ε^2*v+ε^3):=by
 have l:c*ε^2*u≤c*ε^2*v:=mul_le_mul_of_nonneg_left n (mul_nonneg p (sq_nonneg _))
 exact AlmostLE.trans h (AlmostLE.add (AlmostLE.add t (AlmostLE.of_le l)) (AlmostLE.refl (ε^3)))
set_option maxHeartbeats 360000 in
private lemma tailPoint86 [Passage][PassagePlus] (F:Cab z) (k:Steps z) (C:fixed ℝ)
   (p:0≤C) (ε:fixed ℝ)
   (f:∀ Z:(z.main.X boot).Flag,Z.box testCap →
     PL86 deskScale.v (postage z (y 0) k).val ((z.torque.hEnergy boot Z).val +
       C*ε^2*(Z.nd (F.spine (y 0) k)).val+ε^3))
   (A:(z.main.X boot).Flag) (b:A.box (20*deskScale.v)) :
     PL86 deskScale.v (postage z (y 0) k).val ((z.torque.hEnergy boot A).val +
       C*ε^2*(A.nd (F.spine (y 0) k)).val+ε^3):=by
 obtain ⟨Z,u,t,n⟩:=prune86 (z:=z) A b
 exact transfer86 (f Z u) t (n (F.spine (y 0) k) (box86 F k)) p
set_option maxHeartbeats 320000 in
private lemma tail86 [Passage][PassagePlus] (why:Ladder F (y 0) ε) (h:Postmarked k ε w) :
   ∃ C:fixed ℝ,0 ≤ C ∧ Gr86 2 C 1 ∧ ∀ A:(z.main.X boot).Flag,A.box (20*deskScale.v) →
     PL86 deskScale.v (postage z (y 0) k).val ((z.torque.hEnergy boot A).val +
       C*ε^2*(A.nd (F.spine (y 0) k)).val+ε^3):=by
 obtain ⟨C,p,c,f⟩:=why.floor h
 exact ⟨C,p,c,tailPoint86 F k C p ε f⟩
set_option maxHeartbeats 380000 in
theorem Lit.freight [Passage][PassagePlus] (r:F.Lit) (G:Gear z.rankR):
   ∀ᶠ ε in Slow,F.Freight G ε:=by
 have hi:=r.ladder (x z.rankR (Gear.m G) 0) rfl
 have lo:=r.ladder (y 0) rfl
 filter_upwards [hi,lo] with ε ex why
 intro k w h
 have m (p):deskScale.Mod (postage z p k).val:=B35.unif (h.bdd p) _
 exact ⟨grow_std (G.charge*w),(postage z (x z.rankR (Gear.m G) 0) k).val,(postage z (y 0) k).val,
    m (x z.rankR (Gear.m G) 0),m (y 0),marker_fee G h,ex.recover h,why.recover h,tail86 why h⟩
end Cab
end OAI.NumberTheory.RankCircuits.Assembly
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth ScaleSeq Square Igneous Freeze HX HX.Obj VF Assembly Pas
namespace Assembly.Cab
variable [PlaceAPI]
variable {z:Archive}
namespace Duo
open Shore
variable {F:Cab z} (D:Duo F) {H:Slot}{p:HPrime}
variable (hs:H.Good gS) (hp:InPacket p) (i:Shore)
set_option synthInstance.maxSize 2048 in
def level (hs:H.Good gS) (hp:InPacket p) (i:Shore) (x:(NSA.fixed ℝ)):((z.main.G)).R:=
  let h:=i.hold z hs hp
  h.vaulted.room.ribbon (D.first.launch h.landing) (D.second.launch h.landing) x /
    ((z.main.G)).res (spaceDeep H p)
set_option synthInstance.maxSize 2048 in
lemma regular:Legal (D.level hs hp i):=by
  let j:=i.hold z hs hp
  refine legal_fun fun _ _ h=>?_
  exact (Scale.legal_div_const _).map ((j.vaulted.room.legal_ribbon _ _).map h)
lemma climbed :
    (PE86 ((z.main.G.res gS.v)) (D.level hs hp i H.b - D.level hs hp i H.a) (D.reach (Shore.hold (i) z hs hp) ^ 2)):=by
  dsimp only [level]
  rw [← sub_div,Station.Room.jump,D.first.reach_eq,D.second.reach_eq]
  have m:=D.reach_mod (Shore.hold (i) z hs hp)
  have t:=Grow.mul m m
  rw [←sq,one_mul] at t
  have v:=AlmostEq.mul_left (i.volume z hs hp) t
  rw [mul_one,← mul_div_assoc] at v
  unfold reach at v ⊢
  nth_rw 1 [Flag.nd_sq_chord,div_mul_cancel₀ _ (volumeUnit_pos _).ne'] at v
  exact v
set_option synthInstance.maxSize 2048 in
def steepness (hs:H.Good gS) (hp:InPacket p) (i:Shore) (T:Slot):=
  (D.level hs hp i T.b - D.level hs hp i T.a) / ((z.main.G)).res (spanFrac T H)
variable {L T:Slot}{k:(NSA.fixed ℕ)} (a:Arrival z L T H p k)
set_option synthInstance.maxSize 2048 in
lemma steep_sandwich (w:L.t = lampWidth) :
    (PL86 ((z.main.G.res gS.v)) (D.steepness hs hp inside T) (D.highSq a hp)) ∧
    (PL86 ((z.main.G.res gS.v)) (D.highSq a hp) (D.steepness hs hp outside T)):=by
  obtain ⟨l,u⟩:=a.sandwich hp w
  dsimp only [steepness,level,highSq]
  rw [← sub_div,← sub_div,div_div,div_div,mul_comm,
    a.nominal_res hp w,Flag.nd_sq_chord,Voice.high,Voice.high,← Hom.energy_eq]
  have div {x y} (e:(PL86 (((z.main.G)).res pin.v) (x) (y))) :
      (PL86 ((z.main.G.res gS.v)) (x / (z.main.Lens L T p).volumeUnit) (y / (z.main.Lens L T p).volumeUnit)):=by
    rw [div_eq_mul_inv,div_eq_mul_inv]
    have m:(Gr86 (((z.main.G)).res pin.v) ((z.main.Lens L T p).volumeUnit⁻¹) (1)):=by
      rw [a.unit_lens,a.dim_lens]
      rw [← Scale.res_inv (a.sized.2.1.mono (pin_G z)) (C38.nz (a.sized.2.2.mono (pin_G z)) a.sized.1)]
      exact D37.grow (pin_G z) (B35.resMod (pin_G z) a.sized.2.2)
    have t:=AlmostLE.mul_right_nonneg e (inv_nonneg.mpr (volumeUnit_pos _).le) m
    exact fun h=>t (Grow.change h (D37.grow (pin_G z) (B35.resMod (pin_G z)
      (Scale.le_def.mp (QS_strictMono.monotone (by decide:1000000≤30000000))))))
  exact ⟨div (((Shore.hold (inside) z hs hp)).vaulted.room.inner
      (D.first.ignited (Shore.hold (inside) z hs hp)) (D.second.ignited (Shore.hold (inside) z hs hp)) a.sub a.pair (AlmostLE.of_le l)),
    div (((Shore.hold (outside) z hs hp)).vaulted.room.outer
      (D.first.ignited (Shore.hold (outside) z hs hp)) (D.second.ignited (Shore.hold (outside) z hs hp)) a.sub a.pair (AlmostLE.of_le u))⟩
end Duo
end Assembly.Cab
end OAI.NumberTheory.RankCircuits
namespace OAI.NumberTheory.RankCircuits
open NSA Growth ScaleSeq Square Igneous Freeze HX HX.Obj VF Assembly Pas
open Shore
variable [PlaceAPI]
omit [PlaceAPI] in
lemma Pas.root_ale {G:Scale}{x y r:G.R}
    (h:(PL86 (r) (x^2) (y^2))) (n:0 ≤ y):(PL86 (r) (x) (y)):=by
  have h':=Spill.root n zero_le_one (show (PL86 (r) (x^2) (1*y^2)) by rwa [one_mul])
  have s:(1:G.R).sqrt = 1:=by
    obtain ⟨u,v⟩:=(1:G.R).sqrt_props
    rw [max_eq_left zero_le_one] at v
    nlinarith
  rwa [s,one_mul] at h'
end OAI.NumberTheory.RankCircuits
namespace OAI.NumberTheory.RankCircuits
open NSA Growth ScaleSeq Square Igneous Freeze HX HX.Obj VF Assembly Pas
namespace Assembly.Cab
variable [PlaceAPI]
variable {z:Archive}
namespace Duo
open Shore
variable {F:Cab z} (D:Duo F) {H:Slot}{p:HPrime}
variable (hs:H.Good gS) (hp:InPacket p) (i:Shore)
variable {L T:Slot}{k:(NSA.fixed ℕ)} (a:Arrival z L T H p k)
theorem downgrade (q:D.signal H p) (j:Jump p k)
    {u v} (b:D.Backed u v) :
    ∃ L T,Arrival z L T H p k ∧
      (PL86 (z.main.G.res gS.v) ((D.tag k).reach (inside.hold z hs hp)) (D.cold u v L)):=by
  let C:=D.tag k
  obtain ⟨T,r,e⟩:=seek_bar (C.regular hs hp inside) hs
  obtain ⟨L,a,w⟩:=r.arrive z hs hp j
  have u:C.level hs hp inside H.b-C.level hs hp inside H.a ≤ C.steepness hs hp inside T:=
    (le_div_iff₀' a.stride_pos).mpr e
  have s:=AlmostLE.trans (AlmostEq.le (AlmostEq.symm (C.climbed hs hp inside)))
    (AlmostLE.trans (AlmostLE.of_le u) (AlmostLE.trans (C.steep_sandwich hs hp a w).1
    (AlmostLE.trans (AlmostEq.le (AlmostEq.symm (D.cross a hp q))) (D.low_cold a hp b))))
  exact ⟨L,T,a,root_ale s (nd_nonneg ..)⟩
variable {H': Slot}
private lemma high_thick {T'} (a': Arrival z L T' H' p k) (le:T ≤ T')
    (q:D.signal H p) (q': D.signal H' p) :
    (PL86 (z.main.G.res gS.v) (D.highSq a hp) (D.highSq a' hp)):=by
  rw [← D.untag (k:(NSA.fixed ℤ))]
  let C:=D.tag (-(k:(NSA.fixed ℤ)))
  exact AlmostLE.trans (AlmostEq.le (AlmostEq.symm (C.cross a hp q)))
    (AlmostLE.trans (C.low_thick a hp a' le) (AlmostEq.le (C.cross a' hp q')))
theorem deepen (q:D.signal H p) (hs': H'.Good gS) (q': D.signal H' p)
    (band:H.I = H'.I) (le:H.t ≤ H'.t) :
    (PL86 (z.main.G.res gS.v) (D.reach (inside.hold z hs hp)) (D.reach (outside.hold z hs' hp))):=by
  let f:=D.level hs hp inside
  let g:=D.level hs' hp outside
  have lf:Legal f:=D.regular hs hp inside
  have lg:Legal g:=D.regular hs' hp outside
  obtain ⟨T,r,e⟩:=seek_bar (f:=fun x=>f x - g x) (legal_fun fun _ _ h=>(Scale.legal_sub.map (lf.map h)).app (lg.map h)) hs
  obtain ⟨L,a,w⟩:=r.arrive z hs hp (Jump.stdTag hp (j:=1) (by decide))
  obtain ⟨T',r',u⟩:=r.reprint band
  have a':=a.replay hs' r' u
  have l:T ≤ T':=by
    rw [Slot.le_def,r.1.t,r'.1.t,u,HB.subset]
    exact ⟨⟨le_rfl,le_rfl⟩,le⟩
  have b:(PL86 (z.main.G.res gS.v) (D.steepness hs hp inside T) (D.steepness hs' hp outside T')):=
    AlmostLE.trans (D.steep_sandwich hs hp a w).1
      (AlmostLE.trans (D.high_thick hp a a' l q q') (D.steep_sandwich hs' hp a' w).2)
  have c:f H.b - f H.a - (g H'.b - g H'.a) ≤
      D.steepness hs hp inside T - D.steepness hs' hp outside T':=by
    rw [steepness,steepness,← spanFrac_eq r.1 r'.1 band u,← sub_div,
      le_div_iff₀' a.stride_pos]
    unfold Slot.a Slot.b
    rw [← band,← u]
    rw [sub_sub_sub_comm (f H.b),sub_sub_sub_comm (f T.b)]
    exact e
  apply root_ale _ (D.reach_nonneg _)
  refine AlmostLE.trans (AlmostEq.le (AlmostEq.symm (D.climbed hs hp inside)))
    (AlmostLE.trans ?_ (AlmostEq.le (D.climbed hs' hp outside)))
  let v:=g H'.b-g H'.a-D.steepness hs' hp outside T'
  have d:=AlmostLE.add b (AlmostLE.refl v)
  rw [show D.steepness hs' hp outside T'+v=g H'.b-g H'.a by unfold v;ring] at d
  exact AlmostLE.trans (AlmostLE.of_le (by unfold v;linarith only [c])) d
end Duo
end Assembly.Cab
end OAI.NumberTheory.RankCircuits
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism
open NumberField DeskTheory Spectrum
open Flow (Ctx Ports Read Test)
variable {p:Nat.Primes}{S:Scene}{α:Type}
variable {F:Type} [Field F][NumberField F] {G:Setup F S}
  {C:Ctx G.flow}{v:FinEmb F p}
variable {K:Type} [Field K][NumberField K][IsGalois ℚ K]
  {ν:FinEmb K p}{J:ℤ}{P:WPrism ν J}
open Module Analytic Sharp
variable {L:Type} [Fintype L] {A:L → Band}{B:Band}
  {m:L → ℕ}{n k:ℕ}{s:ℝ}{x:Desk G α}
  {ι:L → K →+* F}{κ:K →+* F}{f y:α → 𝓞 K}{Q:L → Finset ℕ}
lemma active_multi
    (ui:Unram K p)
    (sep:Pairwise (fun j l=>(A j).b < (A l).a ∨ (A l).b < (A j).a))
    (low:∀ j,PowerTag (ι j) (A j) (m j) x f) (high:PowerTag κ B n x y)
    (hk:k = n + ∑ j,m j) (hs:0 ≤ s) (big:k*ell p ≤ s*B.a)
    (pos:∀ j,∀ q ∈ Q j,0 < q)
    (hit:∀ j,∀ q ∈ Q j,∀ a:𝓞 K,‖v (κ a) - v (ι j a) ^ (p.val ^ q)‖ < 1)
    (b:B.b ≤ rho p J) (P:WPrism (v.comp κ) J)
    (g:Mesh p) (E:Frame S) {i:g.Tile} (ia:i ∈ g.active B) :
    Value ((g.scanner P E k s).pane i) (x.world ⟨p,v⟩) E (g.cell i) (solo (f-y))
      (n * ell p / rho p (g.lap B i) * ∑ j ∈ g.hooks B A Q i,(m j:ℝ)):=by
  let t:=g.hooks B A Q i
  let z:Shift J:=⟨g.lap B i,(Mesh.lap_at ia).bound b⟩
  let highNode:Node K J:=(z,1)
  have active:g.At B i z.val:=Mesh.lap_at ia
  have lowNode (j:t):∃ d:Node K J,g.At (A j) i d.1.val ∧
      color (v.comp κ) d = v.comp (ι j) ∧ P.c highNode d = P.e z:=by
    obtain ⟨q,mq,lo⟩:=g.hooked j.prop
    obtain ⟨σ,e⟩:=hasColor (v.comp κ) (v.comp (ι j))
    let d:Node K J:=(⟨z.val - q,(sub_le_self _ (by positivity)).trans z.prop⟩,σ)
    change color (v.comp κ) d = _ at e
    refine ⟨d,lo,e,P.contact_one ui d z (pos _ q mq) (sub_add_cancel ..).symm ?_⟩
    rw [e]
    exact hit j q mq
  choose φ inside eq contact using lowNode
  have inj:Function.Injective φ:=by
    intro j l e
    by_contra ne
    have a:=inside j
    have d:=inside l
    rw [e] at a
    exact (sep (fun h=>ne (Subtype.ext h))).elim (fun h=>(a.sep d h.le).false)
      (fun h=>(d.sep a h.le).false)
  have val:(((P.e z * n * ∑ j:t,m j:ℕ):ℝ) * P.μ) =
      n * ell p / rho p (g.lap B i) * ∑ j ∈ t,(m j:ℝ):=by
    push_cast
    rw [mul_div_assoc,← P.e_rate z,(show Finset.univ = t.attach from rfl),Finset.sum_attach t (fun j=>(m j:ℝ))]
    ring
  rw [← val]
  refine value_stack highNode φ inj contact ?_ ?_
    (fun j=>at_tag v x _ (inside j) E (low j) (eq j))
    (at_tag v x _ active E high (RingHom.ext fun _=>rfl))
  · change n + ∑ j:t,m j ≤ k
    rw [hk,(show Finset.univ = t.attach from rfl),Finset.sum_attach t m]
    exact Nat.add_le_add_left (Finset.sum_le_sum_of_subset (Finset.subset_univ _)) n
  · change P.e z * k ≤ g.depth P s i
    have mul:(k * (P.e z:ℝ)) * P.μ ≤ (g.depth P s i) * P.μ:=calc
      _ = k * ell p / rho p z.val:=by rw [mul_assoc,P.e_rate,mul_div_assoc]
      _ ≤ s * (g.cell i).a:=by
        rw [div_le_iff₀ (rho_pos ..),mul_assoc,mul_comm (g.cell i).a]
        exact big.trans (mul_le_mul_of_nonneg_left active.left.le hs)
      _ ≤ (g.cell i).b * s:=(mul_comm ..).le.trans
        (mul_le_mul_of_nonneg_right (g.cell i).lt.le hs)
      _ ≤ _:=g.depth_fit ..
    rw [mul_comm]
    exact_mod_cast (le_of_mul_le_mul_right mul P.μ_pos)
variable [PrismAPI][Flow.Laws G.flow][Probing G]
lemma multi_rebate (slim:∀ j,Slim p (A j)) (slim': Slim p B)
    (ui:Unram K p)
    (sep:Pairwise (fun j l=>(A j).b < (A l).a ∨ (A l).b < (A j).a))
    (low:∀ j,PowerTag (ι j) (A j) (m j) x f) (high:PowerTag κ B n x y)
    (hk:k = n + ∑ j,m j) (hs:0 ≤ s) (big:k*ell p ≤ s*B.a)
    (pos:∀ j,∀ q ∈ Q j,0 < q)
    (hit:∀ j,∀ q ∈ Q j,∀ a:𝓞 K,‖v (κ a) - v (ι j a) ^ (p.val ^ q)‖ < 1) :
    Local.AddBound x ⟨p,v⟩ k s (f-y)
      (s * (finrank ℚ K * k * ell p) - n * ell p *
        ∑ j,(m j:ℝ) * ∑ q ∈ Q j,(A j).overlapMu B ((p.val:ℝ)^q)):=by
  obtain ⟨J,b⟩:=rho_high p B.b
  rw [mul_comm s,mul_assoc _ (ell p) s]
  apply solo_limit x hs (f-y) (v.comp κ) J
    (n * ell p * ∑ j,(m j:ℝ) * ∑ _q ∈ Q j,(2/B.a))
  intro g P
  let E:=Classical.ofNonempty (α:=Frame S)
  refine solo_coupon g E (g.active B) _
    (fun i a=>active_multi ui sep low high hk hs big pos hit b P g E a) ?_
  rw [mul_left_comm g.err,← mul_sub]
  refine (mul_le_mul_of_nonneg_left (g.gathered A slim slim' Q m)
    (mul_nonneg (by positivity) (ell_pos _).le)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun i _=>le_of_eq ?_)
  rw [Mesh.dropWeight]
  ring
theorem rebates:Rebates G where
  rebate _ _ _ _ _ ui v:=
    { tag:=fun x _ slim _ _ _ tag _ h small=>
        tag_rebate v x (slim_two _ slim) tag h.le small.le
      multi:=fun _ _ _ slim sl sep _ _ _ _ _ _ _ low high _ hk _ h big _ pos hit=>
        multi_rebate (fun j=>slim_two _ (slim j)) (slim_two _ sl)
          ui sep low high hk h.le big.le pos hit }
end OAI.NumberTheory.RankCircuits.WPrism
end
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Ballet
open NSA ScaleSeq Growth HX Square Assembly Pas Sticky St
open Prism (lane)
variable {G:Scale}{κC:HX.Sig G}{C:HX G κC}{κH:HX.Sig G}{H:HX G κH}{t:Roof G}{w:Curve C H t}
 {V:C.Obj}{V':HPrime→H.Obj}{a:w.Bundle V V'}
variable {d:Recipe}{q:Strip}{ε:(fixed ℝ)}
variable {p:Play d q ε V}{z:G.R}{m K:ℝ}
lemma Jog.chain {n} (U:Fin (n+1)→V.Flag) {b}
   (h:∀ i:Fin n,Jog (U i.succ) (U i.castSucc) b):
   Jog (U (Fin.last n)) (U 0) (n*b):=by
 suffices ∀ i,Jog (U i) (U 0) ((i.val:ℝ)*b) from this _
 intro i;induction i using Fin.induction with
 | zero=>simpa using Jog.refl (U 0)
 | succ i ih=>exact ((h i).trans ih).mono (by simp;linarith)
lemma telescope {n} (U:Fin (n+1)→G.R) (F:Fin n→G.R) {c}
   (h:∀ i:Fin n,Capped (F i+(U i.succ - U i.castSucc)) c):
   Capped ((U (Fin.last n) - U 0) + ∑ i,F i) (n*c):=by
 have s:=Capped.sum Finset.univ (fun i _=>h i)
 rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at s
 refine s.down (AlmostLE.of_le ?_)
 linear_combination (Fin.sum_univ_succ U) - (Fin.sum_univ_castSucc U)
lemma Span.tiny {X Y:V.Flag} (h:Span X Y 0):PM86 2 (X.nd Y) (1):=by
 exact tiny86 h
private lemma choose_chain {n} (M:Fin (n+1)→Type*) (x:M 0)
   (R:∀ i:Fin n,M i.castSucc→M i.succ→Prop)
   (h:∀ i u,∃ v,R i u v):
   ∃ f:∀ i,M i,f 0=x∧∀ i,R i (f _) (f _):=by
 choose g hg using h
 refine ⟨Fin.induction x g,Fin.induction_zero ..,fun i=>?_⟩
 beta_reduce
 rw [Fin.induction_succ]
 exact hg ..
theorem Laws.perform [C.Compact][w.Graded]
   (h:Laws p a m K z) {S} (run:p.Run K S):
   p.Perform a m (factor m K):=by
 intro F fits close
 let M (i:Fin (d.N+1)):=
   {U:V.Flag // U.Fits t.h∧Span U (p.store S i.val) 0}
 let start:M 0:=
   ⟨F none,fits none,(Span.of_tiny (close none)).touch ((run.zero.move _).symm)⟩
 let main (r:d.Run) (X:V.Flag):=
   cost a ε m X (p.ante (some r)) - cost a ε m (F (some r)) (p.ante (some r))
 let mem (i) (u:M i):=cost a ε m u.val (p.compare i.val)
 let R (r:Fin d.N) (u:M r.castSucc) (v:M r.succ):=
   Jog v.val u.val (radius d q q.C) ∧
   ∃ X,Jog X (F (some r)) (radius d q q.C)∧Span X (p.goal r) 0 ∧
     Capped (main r X+(mem _ v - mem _ u)) (bill d q m K)
 have step (r u):∃ v,R r u v:=by
   let s:Session p a m K z S r:=
     ⟨_,_,fits (some r),u.property.1,Span.of_tiny (close (some r)),u.property.2,h,run⟩
   obtain ⟨X,V,j,k,x,v,c⟩:=s.settle
   exact ⟨⟨_,k.fits u.property.1,v⟩,k,X,j,x,c⟩
 obtain ⟨u,e,path⟩:=choose_chain M start R step
 choose X move span cap using fun r=>(path r).2
 refine ⟨fun r=>r.elim (u (Fin.last d.N)).val X,?_,fun j=>(span j).tiny,?_⟩
 · rintro (_|r)
   · have j:=Jog.chain (fun i=>(u i).val) (fun r=>(path r).1)
     rw [e] at j
     exact (j.mono (mul_le_mul_of_nonneg_left (radius_final d q)
       (Nat.cast_nonneg _))).2
   · exact ((move r).mono (radius_final d q)).2
 · rw [Fintype.sum_option,← h.fit.compare_final,← h.fit.compare_zero]
   have tel:=telescope (fun i=>mem i (u i)) (fun i=>main i (X i)) cap
   rw [e] at tel
   exact tel.mono (total_bill d q h.mp h.fit.one)
theorem of_run (have_run:
   ∀ {G:Scale}{κC:HX.Sig G}{C:HX G κC}{V:C.Obj}
     {d:Recipe}{q:Strip}{ε:(fixed ℝ)}{p:Play d q ε V}{z K},
     Fit p z K→∃ S,p.Run K S):
   Theorem:=by
 intro m mp K kp
 refine ⟨factor m K,factor_one mp kp,?_⟩
 intro G κC C κH H t w _ _ V V' d q ε p z a floor pack angle quota
 have h:Laws p a m K z:=
   ⟨⟨floor.small,floor.large,floor.wide,pack,angle,kp⟩,floor,mp,quota⟩
 obtain ⟨_,run⟩:=have_run h.fit
 exact h.perform run
end OAI.NumberTheory.RankCircuits.Ballet
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Assembly
open NSA Growth HX HX.Obj Square Igneous Freeze VF
variable [PlaceAPI] {z:Archive}
open SQ Eng Param Collision ScaleSeq Pas Prism
variable {ε:(fixed ℝ)} (d:Recipe) (q:Strip) (j:d.Reg)
def Pace (ε:(fixed ℝ)):Prop:=
 0 < ε∧(PM86 2 (ε) 1)∧deskScale.Mod ε⁻¹
section
omit [PlaceAPI]
lemma Pace.eps (p:Pace ε):Eps ε:=
 ⟨p.1,Much.grow p.2.1,p.2.2.mono (QS_strictMono.monotone (by decide:30000≤1000000))⟩
lemma Recipe.rush_sq:
   ((|(beat d (d.number j):ℝ)| + d.η)/d.N)^2 ≤ d.rush j:=by
 cases j with
 | none=>
   rw [rush,fee,number,beat,ite_eq_left rfl]
   rw [div_pow]
   apply (div_le_self (sq_nonneg _) (one_le_pow₀ (by linarith [d.casts]))).trans
   cases d.rank <;> norm_num <;> nlinarith [d.jitter,d.small]
 | some i=>
   rw [rush,peak,number,beat,ite_eq_right (by omega),tag]
   have:(0:ℝ) ≤ i.val:=by positivity
   split <;> push_cast <;> refine pow_le_pow_left₀ (div_nonneg (add_nonneg (abs_nonneg _) d.jitter.le)
     (zero_le_one.trans d.casts)) (div_le_div_of_nonneg_right ?_ (zero_le_one.trans d.casts)) 2
   · rw [abs_of_nonneg (by linarith)]
     linarith [d.small]
   · rw [abs_zero]
     linarith [d.small]
lemma marker_phase_sq (p:Pace ε) (i):
   phase 1 (marker d q (d.number j) ε i)^2 ≤ std (d.rush j)*ε^2:=by
 have h:=marker_bound d q (d.number j) p.1.le i
 have sb:0<shearBase:=Pas.K.s
 have e:hsqrt 1=1:=by
   obtain ⟨p,b⟩:=trop_hsqrt 1
   rw [max_eq_left zero_le_one] at b
   nlinarith
 rw [phase,e,div_one]
 refine le_trans ?_ (mul_le_mul_of_nonneg_right (std_le.mpr (d.rush_sq j)) (sq_nonneg ε))
 rw [std_pow,std_div,div_pow,div_le_iff₀ (sq_pos_of_pos sb)]
 convert sq_le_sq.mpr (h.trans (le_abs_self _)) using 1
 ring
end
namespace Cab
lemma postmarked_word (F:Cab z) (p:Pace ε):
   Postmarked (F.word d q (d.number j) ε) ε (d.rush j) where
 eps:=p
 load:=F.word_load _ _ _ _ p.eps
 pos:=(sq_nonneg _).trans (d.rush_sq j)
 phases i:=by rw [word_eq,icomp_apply];exact marker_phase_sq d q j p _
theorem Freight.seal_pay {F:Cab z}{G:Gear z.rankR}
   (f:F.Freight G ε) (p:Pace ε):
   AnchorPay z.torque deskScale ε (std G.m) (std (G.charge*d.rush j)) boot
     ((F.seal d q j p.eps).atSlot boot • F.lamp boot (std (x z.rankR G.m 0)))
     ((F.seal d q j p.eps).atSlot boot • F.lamp boot (std (y 0))):=
 f _ _ (postmarked_word d q j F p)
end Cab
end OAI.NumberTheory.RankCircuits.Assembly
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth ScaleSeq Square Igneous Freeze HX HX.Obj VF Assembly Pas
namespace Assembly.Cab
variable [PlaceAPI]
variable {z:Archive}
open Shore
variable {F:Cab z}{s:Slot}{p:HPrime}{q r:HParam}
set_option synthInstance.maxSize 2048 in
structure Radar (F:Cab z) (s:Slot) (p:HPrime) (q:HParam):Prop where
  good:s.Good gS
  narrow:PM86 (2) (s.ell) (1)
  packet:InPacket p
  ns:NS q
  signal:Signal (F.ret q) s p
set_option maxHeartbeats 700000 in
lemma catches (F:Cab z) (hs:s.Good gS) (hn:PM86 (2) (s.ell) (1)) (hq:NS q) :
    ∃ S,Pas.Pool S ∧ ∀ p ∈ S,F.Radar s p q:=by
  obtain ⟨B,c,v⟩:=(F.dawn_ret hq).signals hs
  have pos:(0:NSA.fixed ℝ) ≤ HFinset.card B:=by
    rw [← show (hnatCast 0:Hy ℝ)=0 from hnatCast_zero,hnatCast_le]
    exact zero_le
  have k:Gr86 (Q 10000001) (hnatCast (HFinset.card B)) (1:NSA.fixed ℝ):=by
    refine ⟨5,?_⟩
    rw [abs_of_nonneg pos,abs_one,mul_one]
    rw [wickRatio,inv_inv] at c
    exact c.trans (pow_le_pow_left₀ (Q_pos _).le ((Q_strictMono (by decide:10000000<10000001)).le.trans
      ((le_abs_self _).trans (le_max_right ..))) _)
  refine ⟨_,pool_packet.erase (T:=B) k,fun p hp=>?_⟩
  obtain ⟨h,b⟩:=HFinset.mem_sdiff.mp hp
  have w:=(inPacket p h).1.1
  refine ⟨hs,hn,inPacket p h,hq,v p (fun u=>?_ ) b⟩
  have v:=Grow.trans (Grow.of_abs_le (by rw [abs_of_nonneg (trop_hsqrt _).1,abs_of_pos (HPrime.num_pos p)];exact w.le :
    |hsqrt packetMax| ≤ |HPrime.num p|)) u
  have t:=Grow.mul v v
  rw [←sq,(trop_hsqrt _).2,max_eq_left (Q_pos 10000003).le,one_mul] at t
  exact (Q_large 10000003).2 t
namespace Radar
variable (h:F.Radar s p q)
include h
lemma hold (i:Shore):Hold z s p i.deep:=i.hold z h.good h.packet
abbrev deck:=(h.hold .inside).deck
variable {u:SlotDriver z}{w:DeckDriver z}
lemma direct (k:F.Radar s p r) {j:(NSA.fixed ℕ)} (jump:Jump p j) (c:Caravan u w) :
    ∃ L T,Arrival z L T s p j ∧
      PL86 ((z.main.G.res gS.v)) ((w _ _ (h.deck.retag j) • (z.main.engrave s p inside.deep) (F.lamp s q)).nd
         ((z.main.engrave s p inside.deep) (F.lamp s r))) (
          (u L • F.lamp L q).nd (F.lamp L r)):=by
  let D:Duo F:=⟨⟨_,h.ns,_,c.toConvoy⟩,⟨_,k.ns,_,Convoy.one z⟩⟩
  obtain ⟨L,T,a,e⟩:=D.downgrade h.good h.packet ⟨h.signal,k.signal⟩ jump
    (u:=u) (v:=fun _=>1) ⟨c,Caravan.one z⟩
  refine ⟨_,_,a,?_⟩
  dsimp only [D,Duo.tag,Duo.reach,Duo.cold,Voice.tag,Voice.reach,Voice.cold] at e
  rw [one_smul,one_smul] at e
  exact e
lemma thicker (k:F.Radar s p r)
    {t} (h': F.Radar t p q) (k': F.Radar t p r)
    (band:s.I = t.I) (le:s.t ≤ t.t)
    (c:Caravan u w) :
    PL86 ((z.main.G.res gS.v)) (
          ((z.main.engrave s p inside.deep) (u s • F.lamp s q)).nd ((z.main.engrave s p inside.deep) (F.lamp s r))) (
          ((z.main.engrave t p outside.deep) (u t • F.lamp t q)).nd ((z.main.engrave t p outside.deep) (F.lamp t r))):=by
  let D:Duo F:=⟨⟨_,h.ns,_,c.toConvoy⟩,⟨_,k.ns,_,Convoy.one z⟩⟩
  have e:=D.deepen h.good h.packet ⟨h.signal,k.signal⟩ h'.good ⟨h'.signal,k'.signal⟩ band le
  dsimp only [D,Duo.reach,Voice.reach] at e
  rw [one_smul,one_smul] at e
  rw [c.engrave (h.hold .inside).landing,c.engrave (h'.hold .outside).landing]
  exact e
omit h
end Radar
lemma catches_pair
    (F:Cab z) (hs:s.Good gS) (hn:PM86 (2) (s.ell) (1)) (hq:NS q) (hr:NS r) :
    ∃ S,Pas.Pool S ∧ ∀ p ∈ S,F.Radar s p q ∧ F.Radar s p r:=by
  obtain ⟨_,a,b⟩:=F.catches hs hn hq
  obtain ⟨_,c,d⟩:=F.catches hs hn hr
  exact ⟨_,a.inter c,fun p m=>
    ⟨b p (HFinset.mem_inter.mp m).1,d p (HFinset.mem_inter.mp m).2⟩⟩
end Assembly.Cab
end OAI.NumberTheory.RankCircuits
end
end
end
section
-- SPDX-License-Identifier:Apache-2.0
-- Selected terms adapted from Yao Xu,cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
open OAI.NumberTheory.RankCircuits.Growth renaming Grow → gR
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostEq → pE, AlmostLE → pL, Much → pM
open OAI.NumberTheory.RankCircuits.NSA.Plot renaming app → pA, asLegal → pK
open OAI.NumberTheory.RankCircuits.NSA.Legal renaming map → lM, app → lB
open OAI.NumberTheory.RankCircuits.NSA renaming legal_auto → lC, legal_ieval_const → lI, plot_fun → pF, legal_fun → lF, fixed → Hf
noncomputable section
namespace OAI.NumberTheory
namespace RankCircuits.Bisque
open Square Igneous NSA Growth ScaleSeq HX HX.Obj Archive Tally
variable {z:Archive}
open Igneous.Radio Ramp
open scoped Rack
namespace Needle
open NSA.Pin21 hiding ad ask im
open NSA.Pin25
private def hit87 {A B:Obj.{0}} (k:A):Arr B (ProdObj A B):=
  (im (ad (ad (ad start A) B) k) _).pick fun t i=>(t.2,i)
private def push87 {J I:Obj.{0}} (p:HPerm J) (f:Arr J I):Arr J I:=by
  refine (im (ad (ad (ad (ad start J) I) f) p) _).pick ?_
  rintro ⟨⟨_,g⟩,q⟩ i
  exact g (q.symm i)
set_option maxHeartbeats 210000 in
private lemma hit87_eq {A B:Obj.{0}} (k:A) (i:B):hit87 k i=ipair k i:=by
 refine (ask (ad (ad (ad (ad start A) B) k) i) _).use ?_
 intro
 rfl
set_option maxHeartbeats 290000 in
private lemma push87_eq {J I:Obj.{0}} (p:HPerm J) (f:Arr J I) (i:J):
    push87 p f (p i)=f i:=by
 refine (ask (ad (ad (ad (ad (ad start J) I) f) p) i) _).use ?_
 rintro ⟨⟨⟨_,f⟩,p⟩,i⟩
 exact congrArg f (p.symm_apply_apply i)
private abbrev context87 (E:EC.Env):=ad (ad sx Igneous.rack) (Igneous.job E)
variable [z.Ukulele][z.Paver][z.PaverOK]
variable (n:Needle z)
open Classical in
def dot (c:Chip z.E):Pebble z:=
 (n.tune (if Soft (select (ifst c)) then select (ifst c) else silence z.E)).val (isnd c)
open NSA.Transfer.Prog in
theorem legal_dot:Legal n.dot:=by
 classical
 refine lF fun I x h => ?_
 have a : Plot (fun i => select (ifst (x i))) := by
   apply plot_read
   apply plot_push
   · exact legal_auto _ I
   · exact legal_ifst.map h
 have b := legal_auto (silence z.E) I
 have c : Plot (fun i => XTR.sigma (select (ifst (x i))) (silence z.E)) := by
   unfold XTR.sigma
   exact Lift.plot_map₂ _ (legal_auto (Button z.E) I)
     (Lift.plot_map₂ Prod.mk (plot_ibox a) (plot_ibox b))
 have d := legal_truth.map (Lift.plot_map₂ (fun a b : ℝ => a ≤ b)
     (Lift.plot_map₂ (fun a b : ℝ => a * b) (legal_auto Ramp.alpha I) c)
     (legal_auto (Q 977) I))
 exact (plot_val (n.legal_tune.map (plot_ite d a b))).app (legal_isnd.map h)
theorem pure_dot (c t):z.PureCut ((n.dot c).val.val.cut t):=
 n.clean ..
theorem box_dot (c):(n.dot c).val.Box short:=by
 unfold dot tune
 apply n.thin
 split
 · assumption
 · rw [Soft,hush];exact (Q_pos _).le
set_option maxHeartbeats 540000 in
theorem dot_blank:(n.dot (blank z.E)).val=Dust.null z:=by
 unfold dot
 have e:select (ifst (blank z.E)) = silence z.E:=by
   refine (ask (context87 z.E) _).use ?_
   intro u
   funext i
   simp
 simp only [e,ite_self]
 exact n.flake_silence _
def lick (s:SongChip z.E):Spot z:=⟨fun i=>n.dot (s i),lF fun _ _ h => n.legal_dot.map ((legal_ieval_const s).map h)⟩
theorem legal_lick:Legal n.lick:=by
 refine lF fun _ _ h => plot_subtype_mk (plot_fun fun I r _ a => ?_)
 exact n.legal_dot.map ((((legal_ieval.map (legal_auto (Ear z.E) I)).app
   (legal_auto (Chip z.E) I)).app (h.reindex r)).app a)
def chip (s):=(n.lick s).play
theorem legal_chip:Legal n.chip:=lF fun _ _ a => Spot.legal_play.map (n.legal_lick.map a)
theorem box_chip (s):(n.chip s).box cueBox:=
 (n.lick s).pile.plant_box _ (by decide) fun _=>n.box_dot _
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 540000 in
theorem hit_chip (k) (soft:Soft (select k)):n.chip (hit k) = n.air (select k):=by
 unfold chip air
 congr 1;refine Subtype.ext (funext fun i=>?_)
 change n.dot (hit k i) = _
 have ht:hit k i=ipair k i:=hit87_eq k i
 rw [dot,ht,ifst_ipair,isnd_ipair,ite_eq_left soft]
theorem blank_chip:n.chip (opack fun _=>blank z.E) = 0:=by
 have h (i:Ear z.E):(n.dot (opack (fun _=>blank z.E) i)).val=Dust.null z:=by
   rw [show opack (fun _=>blank z.E) i=blank z.E from ipack_apply_of_internal (isInternal_const _ _) i,dot_blank]
 exact (n.lick (opack fun _=>blank z.E)).pile.blank fun i=>h (listen i)
theorem grain_lick (s i):(n.lick s).grain i = (n.dot (s i)).val:=rfl
set_option maxHeartbeats 540000 in
theorem act_chip (p s):action z p (n.chip s) = n.chip (hpush p s):=by
 unfold chip;apply Spot.act
 intro i
 rw [grain_lick,grain_lick,show hpush p s (p i) = s i from push87_eq p s i]
end Needle
end RankCircuits.Bisque
namespace EllipticRank.Flux
open Gems FQ RankCircuits NSA HX Growth
open NSA renaming legal_auto→lA
variable {z:FQ.Input}
variable {m:Mill z}{X Y Z W:m.C.Obj}
variable {I:NSA.Obj.{0}} [z.G.Small I] {A B:I →m.C.Obj}
namespace Clean
variable {f:HX.Hom X Y}
theorem pair {g:HX.Hom X Z} (hf:Clean f) (hg:Clean g)
   (hx:Bare X) (hy:Bare Y) (hz:Bare Z) :
   Clean (f.pair g):=by
 let a:=Spell.fst X ((HX.Obj.prod (Y) (Z)))
 let b:=Spell.snd X ((HX.Obj.prod (Y) (Z)))
 have x:=hx.prod (hy.prod hz)
 have h:=hf.washed_graph.viaPre (a.pair ((Spell.fst Y Z).comp b)) x
 have k:=hg.washed_graph.viaPre (a.pair ((Spell.snd Y Z).comp b)) x
 change Washed (f.pair g).graph
 convert h.inf k using 1
 apply HX.Obj.Sub.ext;intro;simp [HX.Obj.El.ext_iff,Hom.mem_preimage]
theorem comp {g:HX.Hom Y Z} (hg:Clean g) (hf:Clean f)
   (hx:Bare X) (hz:Bare Z):Clean (g.comp f):=by
 have hy:Bare Y:=⟨hg.zero_num,hf.zero_den⟩
 let p:=Spell.fst X ((HX.Obj.prod (Y) (Z)))
 let q:=Spell.snd X ((HX.Obj.prod (Y) (Z)))
 let r:=(Spell.fst Y Z).comp q
 let s:=(Spell.snd Y Z).comp q
 have x:=hx.prod (hy.prod hz)
 have t:=((hf.washed_graph.viaPre (p.pair r) x).inf
   (hg.washed_graph.viaPre q x)).viaImage (p.pair s) (hx.prod hz)
 change Washed (g.comp f).graph
 convert t using 1
 apply HX.Obj.Sub.ext;intro
 simp [Hom.mem_image,Hom.mem_preimage,HX.Obj.El.exists_pair,HX.Obj.El.ext_iff,and_assoc]
set_option maxHeartbeats 510000 in
theorem pi {g:∀ i,HX.Hom X (A i)} (h:∀ i,Clean (g i))
   (hx:Bare X) (ha:∀ i,Bare (A i))
   (hA:Legal A:=by solve_by_elim [legal_auto,Legal.app,Legal.map,Plot.app]) (hg:Legal g:=by solve_by_elim [legal_auto,Legal.app,Legal.map,Plot.app]) :
 Clean (Hom.pi g):=by
 let D:=HX.Obj.pi A
 let V:=X.prod D
 let p:=Spell.fst X D
 let q:=Spell.snd X D
 have j:Legal (fun i=>X.prod (A i)):=lF fun W _ r=>
   (HX.Obj.legal_prod.map (lA X W)).app (hA.map r)
 have l:Legal (fun i=>(g i).graph):=lF fun W _ r=>
   ((Hom.legal_graph.map (lA X W)).app (hA.map r)).app (hg.map r)
 have e:=((Hom.legal_eval.app (lA I)).app (lA (inferInstance:z.G.Small I))).app hA
 have d:=((Spell.legal_eval.app (lA I)).app (lA (inferInstance:z.G.Small I))).app hA
 have t:Legal (fun i=>p.pair ((Spell.eval A i).comp q)):=by
   refine lF fun W _ r=>?_
   have v:=lA V W
   have b:=lA D W
   have a:=hA.map r
   have u:=lA (Hom.snd X D) W
   have k:=(Hom.legal_comp.map v).app b
   have c:=((k.app a).app (e.map r)).app u
   have y:=((((((Spell.legal_comp.map v).app b).app a).app u).app (e.map r)).app (d.map r)).app (lA q W)
   exact ((((((Spell.legal_pair.map v).app (lA X W)).app a).app
     (lA (Hom.fst X D) W)).app c).app (lA p W)).app y
 have k:=(Washed.pi (fun i=>(h i).washed_graph) j l).viaPre
   (Spell.pi (fun i=>p.pair ((Spell.eval A i).comp q)) j t) (hx.prod (Bare.pi ha hA))
 change Washed (Hom.pi g).graph
 convert k using 1
 apply HX.Obj.Sub.ext;intro
 have w:Legal (fun i=>(Hom.fst X D).pair ((Hom.eval A i).comp (Hom.snd X D))):=by
   refine lF fun W _ r=>?_
   have v:=lA V W
   have a:=hA.map r
   exact ((((Hom.legal_pair.map v).app (lA X W)).app a).app (lA (Hom.fst X D) W)).app
     (((((Hom.legal_comp.map v).app (lA D W)).app a).app (e.map r)).app (lA (Hom.snd X D) W))
 have eq {x y:D.El ⊤}:x=y ↔ ∀ i,x.eval i=y.eval i:=
   ⟨fun a _=>a ▸ rfl,fun a=>HX.Obj.El.pi_ext a⟩
 erw [Hom.mem_graph,Hom.mem_preimage,HX.Obj.Sub.mem_pi j l,eq]
 simp [Hom.eval_pi hA hg,Hom.eval_pi j w];erw [Hom.snd_apply]
theorem block {g:∀ i,(HX.Hom (A i) (B i))} (h:∀ i,Clean (g i))
   (ha:∀ i,Bare (A i)) (hb:∀ i,Bare (B i))
   (hA:Legal A:=by solve_by_elim [lA,Legal.app,Legal.map,Plot.app]) (hB:Legal B:=by solve_by_elim [lA,Legal.app,Legal.map,Plot.app])
   (hg:Legal g:=by solve_by_elim [lA,Legal.app,Legal.map,Plot.app]) :
 Clean (Hom.block g):=
 have x:=Bare.pi ha hA
 have e:=((Hom.legal_eval.app (lA I)).app (lA (inferInstance:z.G.Small I))).app hA
 pi (fun i=>(h i).comp (.spell (.eval A i) x (ha i)) x (hb i)) x hb hB
   (lF fun W _ r=>((((Hom.legal_comp.map (lA (HX.Obj.pi A) W)).app
     (hA.map r)).app (hB.map r)).app (hg.map r)).app (e.map r))
theorem pow (hf:Clean f) (hx:Bare X) (hy:Bare Y) (I:NSA.Obj.{0}) [z.G.Small I] :
   Clean (f.pow I):=
 block (fun _=>hf) (fun _=>hx) (fun _=>hy)
   (lF fun _ _ _=>lA X _) (lF fun _ _ _=>lA Y _)
   (lF fun _ _ _=>lA f _)
theorem add {g:HX.Hom X Y} (hf:Clean f) (hg:Clean g)
   (hx:Bare X) (hy:Bare Y) :
   Clean (f+g):=
 have hp:Clean (Hom.plus Y):=
   spell (Spell.ofDesc ((Descends.fst Y Y).add (Descends.snd Y Y))) (hy.prod hy) hy
 hp.comp (hf.pair hg hx hy hy) hx hy
theorem neg (hf:Clean f) (hx:Bare X) (hy:Bare Y) :
   Clean (-f):=by
 have t:=hf.comp (Clean.spell (Spell.id X).neg hx hx) hx hy
 rwa [show f.comp (-(Hom.id X)) = -f by apply Hom.ext;intro;simp] at t
theorem sub {g:HX.Hom X Y} (hf:Clean f) (hg:Clean g)
   (hx:Bare X) (hy:Bare Y) :
   Clean (f-g):=by
 rw [sub_eq_add_neg]
 exact hf.add (hg.neg hx hy) hx hy
theorem charge_image (h:Clean f) (hf:f.Injective) (U:X.Sub) :
   charge m (f.image U) = charge m U:=
 le_antisymm (h.charge_image_le U) (by
   have s:=h.charge_preimage_le (f.image U)
   rwa [hf.preimage_image] at s)
theorem charge_preimage (h:Clean f) (hf:f.Surjective) (V:Y.Sub) :
   charge m (f.preimage V) = charge m V:=
 le_antisymm (h.charge_preimage_le V) (by
   have s:=h.charge_image_le (f.preimage V)
   rwa [hf.image_preimage] at s)
theorem bare_src (h:Clean f) (hf:f.Injective):Bare X:=by
 have s:=h.charge_image hf ⊥
 rw [Hom.image_bot,h.zero_den] at s
 exact ⟨h.zero_num,s.symm⟩
theorem bare_dst (h:Clean f) (hf:f.Surjective):Bare Y:=by
 have s:=h.charge_preimage hf ⊤
 rw [Hom.preimage_top,h.zero_num] at s
 exact ⟨s.symm,h.zero_den⟩
theorem symm {e:(HX.Obj.Iso (X) (Y))} (h:Clean e.hom):Clean e.symm.hom:=by
 have k:=h.washed_graph.viaPre ((Spell.snd Y X).pair (Spell.fst Y X))
   ((h.bare_dst e.surjective).prod (h.bare_src e.injective))
 change Washed e.symm.hom.graph
 convert k using 1
 apply HX.Obj.Sub.ext;intro;simp [Hom.mem_preimage]
 rw [←e.apply_inj,e.apply_symm_apply]
 exact eq_comm
end Clean
end EllipticRank.Flux
namespace RankCircuits
open NSA Growth Square Curve Bundle HX HX.Obj
open Tally
open VF Square Igneous Freeze ScaleSeq Pas Assembly
open scoped Square.CastFees
variable {z:Archive}{s:Slot}
namespace Ink
variable {p:HPrime}
def tare (z:Archive) (s:Slot) (H X:(z.main.X s).Flag) (p:HPrime):=
 2*(lens z s p X).ntr - (lens z s p X).npair (lens z s p H)
def tax (z:Archive) (s:Slot) (H X Y:(z.main.X s).Flag) (p:HPrime):=
 tare z s H (X+Y) p - tare z s H X p - tare z s H Y p
lemma legal_tare (z:Archive):Legal (tare z):=by
 refine lF fun _ a0 ha=>pF fun _ q1 h0 hh=>pF fun _ q2 x0 hx=>pF fun P q3 j0 hj=>?_
 have a:=(((ha.reindex q1).reindex q2).reindex q3)
 have h:=((hh.reindex q2).reindex q3)
 have x:=(hx.reindex q3)
 have j:=hj
 have b:=((legal_lens z).map a).app j
 have c:=((legal_film z).map a).app j
 exact (Scale.legal_sub.map ((Scale.legal_mul.map (lC 2 P)).app ((Flag.legal_ntr.map c).app (b.app x)))).app
   (((Flag.legal_npair.map c).app (b.app x)).app (b.app h))
lemma legal_tax (z:Archive):Legal (tax z):=by
 refine lF fun _ a0 ha=>pF fun _ q1 h0 hh=>pF fun _ q2 x0 hx=>pF fun _ q3 y0 hy=>pF fun P q4 j0 hj=>?_
 have a:=((((ha.reindex q1).reindex q2).reindex q3).reindex q4)
 have h:=(((hh.reindex q2).reindex q3).reindex q4)
 have x:=((hx.reindex q3).reindex q4)
 have y:=(hy.reindex q4)
 have j:=hj
 have d:=((legal_tare z).map a).app h
 have e:=((Flag.legal_add.map (z.main.legal_X.map a)).app x).app y
 exact (Scale.legal_sub.map ((Scale.legal_sub.map ((d.app e).app j)).app ((d.app x).app j))).app ((d.app y).app j)
private lemma legalTax87 (H X Y:(z.main.X s).Flag):Legal (tax z s H X Y):=
 ((((legal_tax z).app (lC s)).app (lC H)).app (lC X)).app (lC Y)
private lemma four87 {F:Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]:Grow (2:F) 4 1:=by
 have h:Grow (2:F) 2 1:=Grow.base_of_le le_rfl
 simpa only [show (2:F)+2=4 by norm_num] using h.add h
variable {X X' Y H:(z.main.X s).Flag}
lemma tare_lip (h:Shot z s p) (b:H.box 2) (X X'):
   |tare z s H X p - tare z s H X' p| ≤ 4*((lens z s p) X).nd₁ ((lens z s p) X'):=by
 have e: |((lens z s p) X).npair ((lens z s p) H) - ((lens z s p) X').npair ((lens z s p) H)| ≤
     2*((lens z s p) X).nd₁ ((lens z s p) X'):=by
   rw [Flag.npair_eq,Flag.npair_eq,←sub_div,abs_div,abs_of_pos (volumeUnit_pos _),
     Flag.nd₁_eq,←mul_div_assoc]
   refine div_le_div_of_nonneg_right ?_ (volumeUnit_pos _).le
   have l:=(h.box b).pair_lip ((lens z s p) X) ((lens z s p) X') (mb:=by simpa only [one_add_one_eq_two] using z.main.G.mod_one.add z.main.G.mod_one)
   rwa [show z.main.G.res 2=2 by simp] at l
 unfold tare
 have v:=((lens z s p) X).abs_ntr_sub_le_nd₁ ((lens z s p) X')
 rcases abs_le.mp e with ⟨i,j⟩
 rcases abs_le.mp v with ⟨u,w⟩
 exact abs_le.mpr ⟨by linarith only [u,j],by linarith only [w,i]⟩
lemma tax_lip (h:Shot z s p) (b:H.box 2) (X X' Y):
   tax z s H X Y p≤tax z s H X' Y p +
     4*(((lens z s p) X).nd₁ ((lens z s p) X')+((lens z s p) (X+Y)).nd₁ ((lens z s p) (X'+Y))):=by
 unfold tax
 linarith only [(abs_le.mp (tare_lip h b X X')).1,(abs_le.mp (tare_lip h b (X+Y) (X'+Y))).2]
section
open Filter NSA.ShelfModel NSA.Lift NSA.Transfer NSA.Transfer.Prog
private theorem ceilRep87 {j : Stage} {x : Hy ℝ} {a : Sample → ℝ} (h : Rep j x a) :
    Rep j (hnceil x) (fun i => ⌈a i⌉₊) :=
  rep_read _ (fun _ : (_ : PUnit.{1}) × ℝ => ℕ) (fun ρ => ⌈ρ.2⌉₊) _
    (fixed ℕ) _ _ (models_push _ (fun _ => ℝ) (fixed ℝ) _ x _ _ models_empty h)
private lemma legalD87 (z:Archive):Legal (depth z):=by
  have c:hnceil=Lift.map (fun x:ℝ=>⌈x⌉₊):=by
    funext x
    obtain ⟨j,X,e⟩:=exists_rep_hy x
    exact (ceilRep87 e).unique (Lift.rep_map _ e)
  have n:HPrime.num=Lift.map (fun x:Nat.Primes=>(x.val:ℝ)):=by
    funext p
    obtain ⟨j,P,e⟩:=exists_rep_hy p
    exact (phnat (α:=ℝ) (Lift.rep_map (fun p:Nat.Primes=>p.val) e)).unique (Lift.rep_map _ e)
  unfold depth
  simp only [n,c]
  refine legal_fun fun I _ a=>plot_fun fun J r _ b=>?_
  exact Lift.plot_map _ (PV.mul (legal_auto _ J)
    (PV.div (PV.div (Lift.plot_map Band.a (Lift.plot_map Stamp.toBand (a.reindex r)))
      (Lift.plot_map (fun x:Nat.Primes=>(x.val:ℝ)) b)) (legal_auto _ J)))
end
variable [PlaceAPI]
namespace Lot
variable (L:Lot z s)
set_option maxHeartbeats 2400000 in
private lemma waive (b:H.box 2):
   ∃ φ,(z.fixture.bank s).Waives φ∧∀ X Y,
     Scale.sumOn L.k (fun p=>weight z s p*tax z s H X Y p) =
       4*((X+Y).lift φ - X.lift φ - Y.lift φ):=by
 let q (p:HPrime):=
   (z.main.vl s p (depth z s p)).comp
     (z.main.changeY s p (z.fixture.base p) .canon)
 have cuts (p:HPrime) (m:p ∈ L.k) (B r):
     (lens z s p B).cut r=(q p).image ((z.fixture.bank s).red p (B.cut r)):=by
   have h:=L.shot m
   have e:=z.fixture.base_big (p:=p) (by
     intro v
     have r:gS.Mod packetMax:=by
       have m:=B35.down (show gS.Mod p.num from Grow.weaken v) (trop_hsqrt packetMax).1 h.large.1.1.le
       have a:=m.pow 2
       rwa [(trop_hsqrt packetMax).2,max_eq_left (Q_pos _).le] at a
     exact Q_gap (by decide:1000000<10000003) (Grow.change r (QS_cmp _).1))
   have l:=h.vault.room.live
   have v:z.main.Valid (z.fixture.base p):=by rw [e];exact z.main.valid_canon
   unfold lens SQ.Fixture.bank q
   rw [z.main.cut_engrave _ _ h.has,z.main.slot_red l h.has 0 v,e,
     z.main.changeY_self l h.has z.main.valid_canon,Hom.comp_id]
   rfl
 have ly:Legal (Film z s):=(legal_film z).app (lC s)
 have lv:Legal (lens z s):=(legal_lens z).app (lC s)
 have lf:Legal (fun p=>lens z s p H):=lF fun P _ j=>(lv.map j).app (lC H P)
 have lq:Legal q:=by
   refine lF fun P _ j=>?_
   have a:=lC s P
   have d:=((legalD87 z).map a).app j
   have y:=((z.main.legal_Y.map a).app j).app (lC Mode.canon P)
   have f:=((z.main.legal_vl.map a).app j).app d
   have b:=((z.fixture.bank s).legal_hot.map j)
   have e:=(((z.main.legal_changeY.map a).app j).app ((lC z.fixture.base P).app j)).app (lC Mode.canon P)
   exact ((((Hom.legal_comp.map b).app y).app (ly.map j)).app f).app e
 obtain ⟨φ,w,u⟩:=(z.fixture.bank s).tangent_waiver
   L.k L.pays q (lens z s) cuts (fun _ m=>(L.shot m).zero)
   (fun p=>lens z s p H) (fun _ m=>(L.shot m).box b) ly lq lv lf
 refine ⟨φ,w,fun X Y=>?_⟩
 rw [u,u,u]
 let R (B:(z.main.X s).Flag) (p:HPrime):=(2*(lens z s p B).tr-(lens z s p B).pair (lens z s p H))/4
 have lr (B):Legal (R B):=by
   refine lF fun P _ j=>?_
   have f:=(lv.map j).app (lC B P)
   have a:=ly.map j
   simp only [R,div_eq_mul_inv]
   exact (Scale.legal_mul.map ((Scale.legal_sub.map ((Scale.legal_mul.map (lC 2 P)).app
     ((Flag.legal_tr.map a).app f))).app (((Flag.legal_pair.map a).app f).app (lf.map j)))).app (lC (4⁻¹) P)
 have sub {a b:HPrime→z.main.G.R} (i:Legal a) (j:Legal b):Legal (fun p=>a p-b p):=
   lF fun _ _ h=>(Scale.legal_sub.map (i.map h)).app (j.map h)
 have e:=sub (lr (X+Y)) (lr X)
 rw [←Scale.sumOn_sub L.k (lr (X+Y)) (lr X),←Scale.sumOn_sub L.k e (lr Y),←Scale.sumOn_mul L.k 4 (sub e (lr Y))]
 refine Scale.sumOn_congr L.k (lF fun _ _ j=>(Scale.legal_mul.map (((legal_weight z).app (lC s)).map j)).app
   ((legalTax87 H X Y).map j)) (lF fun P _ j=>(Scale.legal_mul.map (lC 4 P)).app ((sub e (lr Y)).map j)) ?_
 intro p _
 unfold R
 unfold weight tax tare
 simp only [Flag.ntr_eq,Flag.npair_eq]
 have n:=(volumeUnit_pos (Film z s p)).ne'
 field_simp <;> ring
lemma upper_back {lo hi} (a:Back z s X lo hi) (b:H.box 2) (pay:Paid z s Y):
   pL 2 (L.draw.mean (tax z s H X Y)) (0):=by
 obtain ⟨φ,w,u⟩:=L.waive b
 have n:pL 2 (L.draw.mean (tax z s H hi Y)) (0):=by
   change pL 2 (Scale.sumOn L.k (fun p=>weight z s p*_)/Scale.sumOn L.k (weight z s)) 0
   rw [u]
   have v:=a.calm.waived pay.cheap w
   have t:=L.total
   intro k
   apply v
   let r:=(hi+Y).lift φ-hi.lift φ-Y.lift φ
   let D:=Scale.sumOn L.k (weight z s)
   have pos:0<D:=t.1.trans_le t.2
   change gR 2 1 (max (4*r/D-0) 0) at k
   have hr:0≤r:=by
     by_contra! u
     apply (one_ne_zero (α:=z.main.G.R))
     exact (show gR (2:z.main.G.R) 1 0 from by simpa only [sub_zero,max_eq_right (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num:(0:z.main.G.R)<4) u) pos).le] using k).eq_zero
   have g:gR 2 1 (4*r/D):=by
     simpa only [sub_zero,max_eq_left (div_nonneg (mul_nonneg (by norm_num:(0:z.main.G.R)≤4) hr) pos.le)] using k
   have j:gR 2 D (4*r):=by simpa only [one_mul,div_mul_cancel₀ _ pos.ne'] using g.mul (Grow.refl D)
   have n:gR 2 (flood z s) D:=Grow.of_abs_le (by rw [abs_of_pos t.1,abs_of_pos pos];exact t.2)
   apply (n.trans j).trans
   rw [max_eq_left hr]
   simpa only [one_mul] using Grow.mul four87 (Grow.refl r)
 refine AlmostLE.trans (L.draw.mean_mono (f:=tax z s H X Y) (g:=tax z s H hi Y)
   (c:=0) (legalTax87 H X Y) (legalTax87 H hi Y) ?_) ?_
 swap
 · rw [add_zero];exact n
 intro p m
 have h:=L.shot m
 have l:=tax_lip h b X hi Y
 rw [Flag.nd₁_comm,Flag.nd₁_comm (lens z s p (X+Y))] at l
 have t:=Much.add (h.lining a) (h.lining (a.add pay))
 have red {a b:z.main.G.R} (v:Much 2 b 1) (j:a≤4*b):AlmostLE 2 a 0:=by
   intro k
   apply v
   have m:gR 2 (4*b) b:=by simpa only [one_mul] using Grow.mul four87 (Grow.refl b)
   refine (k.trans (Grow.of_abs_le ?_)).trans m
   rw [sub_zero,abs_of_nonneg (le_max_right ..)]
   exact max_le (j.trans (le_abs_self _)) (abs_nonneg _)
 refine AlmostLE.trans (AlmostLE.of_le l) (AlmostLE.add (AlmostLE.refl _) ?_)
 exact red t le_rfl
lemma upper (a:Floats z s X) (b:H.box 2) (pay:Paid z s Y):
   pL 2 (L.draw.mean (tax z s H X Y)) (0):=by
 apply L.draw.upper (legalTax87 H X Y)
 intro e pos u v
 have half {a:z.main.G.R} (h:gR 2 1 a):gR 2 1 (a/2):=by
   have t:=Grow.refl (g:=(2:z.main.G.R)) (a/2)
   exact h.trans (by simpa only [add_halves] using t.add t)
 have uu:gR 2 1 (e/8):=by rw [show e/8=e/2/2/2 by ring];exact half (half (half u))
 obtain ⟨V,_,_,back,d⟩:=a.approx (e/8) (by positivity) uu
 refine ⟨tax z s H V Y,legalTax87 H V Y,L.upper_back back b pay,?_⟩
 intro p m
 have h:=L.shot m
 have d':(X+Y).nd₁ (V+Y) ≤ X.nd₁ V:=by
   rw [Flag.nd₁_eq,Flag.nd₁_eq]
   exact div_le_div_of_nonneg_right (by simpa using X.d₁_add_add V Y Y)
     (volumeUnit_pos _).le
 have g {x:z.main.G.R} (n:0≤x) (l:x≤e/8):gR 2 x 1:=
   (Grow.of_abs_le (by rw [abs_of_nonneg n,abs_of_pos pos];linarith only [pos,l])).trans v
 have i:=h.d₁ a.toStill back.toStill (g (X.nd₁_nonneg V) d)
 have j:=h.d₁ (a.add pay).toStill (back.add pay).toStill (g ((X+Y).nd₁_nonneg (V+Y)) (d'.trans d))
 refine AlmostLE.trans (AlmostLE.of_le (tax_lip h b X V Y)) (AlmostLE.add (AlmostLE.refl _) ?_)
 exact AlmostLE.trans (AlmostLE.mul_left_nonneg (AlmostLE.add i j) (by norm_num) four87) (AlmostLE.of_le (by linarith only [d,d']))
end Lot
end Ink
end RankCircuits
namespace RankCircuits.Bisque
open Square Igneous NSA Growth ScaleSeq HX HX.Obj Archive Tally
variable {z:Archive}
open Igneous.Radio Ramp
open scoped Rack
open scoped Bench Kilnbits
namespace Needle
variable [z.Ukulele][z.Paver][z.PaverOK]
variable (n:Needle z)
open NSA.Transfer NSA.Transfer.Prog in
private theorem val87 {b:Hy ℕ}:Legal (@hval b):=
  legal_fun fun J x t => plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun _ => ℕ) (fun ρ => ρ.2.val)
    (plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2)
      (legal_auto (push PUnit.{1} (fun _ => ℕ) (fixed ℕ) empty b) J) t)
structure Press where
 T:NSA.Obj.{3}
 stock:T
 read:(Hf ℕ) →T →z.rawDeck.Flag
 legal:Legal read
 band (t x):Banded t (read t x)
 feed:(NSA.Arr (((NSA.ProdObj (Beat) ((NSA.ProdObj (Chip z.E) (T)))))) (T))
 fold:(NSA.Arr (((NSA.ProdObj (Beat) ((NSA.ProdObj (fixed Bool) ((NSA.ProdObj (T) (T)))))))) (T))
 rise (i c x):
   read (hval i+1) (feed (ipair i (ipair c x)))=read (hval i) x+(n.dot c).val.val
 step (i b x y):
   read (hval i+1) (fold (ipair i (ipair b (ipair x y)))) =
     (read (hval i+1) x).halve (read (hval i+1) y) b
private lemma pc87 {J:NSA.Obj.{3}} {T:Type*} {S:Space} [Law T S] {v:T} (a:Legal v):Petit (fun _:J=>v):=
 (show Legal (fun _:fixed Unit=>v) from lF fun P _ _=>a P).petit.pull (fun _:J=>std ()) (isInternal_const _ _)
open NSA.Transfer NSA.Transfer.Prog in
private lemma floor87:Legal (fun x=>(hfloor x:fixed ℝ)):=
 lF fun I x hx=>Lift.plot_map (fun z:ℤ=>(z:ℝ)) (show Plot (fun i=>hfloor (x i)) by
   unfold hfloor
   exact plot_read _ _ _ (plot_push _ _ (lC empty I) hx))
private lemma clip87 [z.Paver] [z.main.C.FullStock] {J:NSA.Obj.{3}}
   {x:J→z.rawDeck.Flag} {b:J→fixed ℕ} (hx:Richly x) (hb:Petit b):
   Richly (fun j=>roll (b j) (x j)):=by
 have l:Legal (fun t:fixed ℕ=>(band t:fixed ℝ)):=by
   refine lF fun I _ k=>?_
   have t:=Lift.plot_map₂ min k (lC (breaths+1) I)
   exact Lift.plot_map (fun i:ℤ=>(i:ℝ)) (Lift.plot_map₂ (·*·) (Lift.plot_map (fun i:ℕ=>(i:ℤ)) t) (lC short I))
 unfold roll Flag.zfloor
 apply Flag.rich_rescore _ (pc87 floor87)
 exact Flag.rich_clip hx ⟨lF fun _ _ u=>l.map (hb.legal.map u),
   hb.small.mp (fun i j e=>by rw [eq_of_heq e])⟩
set_option maxHeartbeats 2400000 in
theorem press [z.main.C.FullStock]:Nonempty (Press n):=by
 let o:=(std false:fixed Bool)
 obtain ⟨m⟩:=Flag.minted_on (fun _:fixed Bool=>z.rawDeck) (fun _=>net z) (legalK _) (legalK _)
 let get:=m.get o
 have rg:Richly get:=m.rich (fun _=>o) (fun x=>x) (isInternal_const _ o) ⟨iid _,funext fun i=>(iid_apply i).symm⟩
 have lg:=rg.legal
 let read t x:=roll t (get x).val
 have b (t x):Banded t (read t x):=roll_box ..
 have lift (J:NSA.Obj.{3}) (i:J →Beat) (f:J →z.rawDeck.Flag)
     (r:Richly f) (w:∀ j,Banded (hval (i j)+1) (f j)):
     ∃ s:(NSA.Arr (J) (m.T)),∀ j,read (hval (i j)+1) (s j)=f j:=by
   obtain ⟨_,⟨s,rfl⟩,e⟩:=m.lift (fun _=>o)
     (fun j=>⟨f j,(w j).on⟩) (isInternal_const _ _) (Richly.of_subtype_val r)
   refine ⟨s,fun j=>?_⟩
   have a:(get (s j)).val=f j:=congrArg Subtype.val (congrFun e.symm j)
   unfold read
   rw [a,rolled (w j)]
 obtain ⟨feed,e⟩:=lift ((NSA.ProdObj (Beat) ((NSA.ProdObj (Chip z.E) (m.T))))) (fun j=>ifst j)
   (fun j=>read (hval (ifst j)) (isnd (isnd j))+(n.dot (ifst (isnd j))).val.val)
   (by
     let D:=ProdObj Beat (ProdObj (Chip z.E) m.T)
     have c:Legal (fun k:Chip z.E=>(n.dot k).val.val):=lF fun _ _ a=>plot_val (plot_val (n.legal_dot.map a))
     have t:=c.petit.pull (fun i:D=>ifst (isnd i)) (first_internal.comp second_internal)
     have j:=rg.subtype_val.pull (fun i:D=>isnd (isnd i)) (second_internal.comp second_internal)
     have w:=val87.petit.pull (fun i:D=>ifst i) first_internal
     exact Flag.rich_add (clip87 j w) (Flag.rich_petit (pc87 (lC z.rawDeck)) t))
   (fun j=>(b ..).add (by exact (count_le (jobRow (ifst j) 0)).trans_eq (by rfl) |>.trans' (by rw [count_job];exact le_of_lt (hnat_lt.mpr le_rfl))) (n.box_dot _))
 obtain ⟨fold,v⟩:=lift ((NSA.ProdObj (Beat) ((NSA.ProdObj (fixed Bool) ((NSA.ProdObj (m.T) (m.T))))))) (fun j=>ifst j)
   (fun j=>(read (hval (ifst j)+1) (ifst (isnd (isnd j)))).halve
     (read (hval (ifst j)+1) (isnd (isnd (isnd j)))) (ifst (isnd j)))
   (by
     let D:=ProdObj Beat (ProdObj (fixed Bool) (ProdObj m.T m.T))
     have t:Legal (fun i:Beat=>hval i+1):=lF fun P _ h=>Lift.plot_map₂ (·+·) (val87.map h) (lC 1 P)
     have w:=t.petit.pull (fun i:D=>ifst i) first_internal
     have a:=rg.subtype_val.pull (fun i:D=>ifst (isnd (isnd i))) (first_internal.comp (second_internal.comp second_internal))
     have b:=rg.subtype_val.pull (fun i:D=>isnd (isnd (isnd i))) (second_internal.comp (second_internal.comp second_internal))
     have l:Legal (fun u:fixed Bool=>if u=std true then (1/2:fixed ℝ) else 0):=by
       refine lF fun P _ h=>?_
       exact plot_ite (((legal_internal_eq.map (lC (fixed Bool) P)).app h).app (lC (std true) P)) (lC _ P) (lC _ P)
     unfold Flag.halve Flag.zfloor
     apply Flag.rich_rescore _ (pc87 floor87)
     apply Flag.rich_shift _ (l.petit.pull (fun i:D=>ifst (isnd i)) (first_internal.comp second_internal))
     exact Flag.rich_scale (Flag.rich_add (clip87 a w) (clip87 b w)) (pc87 (lC (1/2:fixed ℝ))))
   (fun _=>Flag.ZOn.halve (b ..) (b ..) _)
 refine ⟨⟨m.T,Classical.choice m.ne,read,lF fun _ _ a=>pF fun _ r _ c=>(legal_roll.map (a.reindex r)).app (plot_val (lg.map c)),b,feed,fold,fun i c x=>?_,
   fun i d x y=>?_⟩⟩
 · simpa using e (ipair i (ipair c x))
 · simpa using v (ipair i (ipair d (ipair x y)))
end Needle
end RankCircuits.Bisque
namespace EllipticRank.Flux
open Gems FQ RankCircuits NSA HX Growth
open scoped OAI.NumberTheory.EllipticRank.FQ
variable {z:FQ.Input}
variable {m:Mill z}{r:Pool z}{X Y:m.C.Obj}
variable {I:NSA.Obj.{0}} [z.G.Small I] {A:I →m.C.Obj}
abbrev Shade (r:Pool z) (U:X.Sub):=
 {d:r.Paint X.wire // d.read m=U.zone}
abbrev Canvas (r:Pool z) (X:m.C.Obj):=
 Shade r (⊤ :X.Sub) × Shade r (⊥ :X.Sub)
theorem Plain.canvas (h:Plain r X):Nonempty (Canvas r X):=by
 rcases h with ⟨⟨d,hd⟩,⟨e,he⟩⟩
 exact ⟨⟨⟨d,hd⟩,⟨e,he⟩⟩⟩
namespace Shade
open Pool
variable {U:X.Sub}{V:Y.Sub}
def move {T:X.Sub} (d:Shade r U) (e:U=T):Shade r T:=
 ⟨d.1,by subst T;exact d.2⟩
def prod (d:Shade r U) (e:Shade r V):Shade r (U.prod V):=
 ⟨d.1.prod e.1,by rw [Paint.read_prod,d.2,e.2];rfl⟩
def pi {T:∀ i,(A i).Sub} (d:∀ i,Shade r (T i))
   (hA:Legal A:=by solve_by_elim [lC,lB,lM,pA]) (hT:Legal T:=by solve_by_elim [lC,lB,lM,pA]) (hd:Legal d:=by solve_by_elim [lC,lB,lM,pA]):
   Shade r (HX.Obj.Sub.pi T):=
 ⟨Paint.pi (fun i=>(d i).val) (lF fun _ _ a=>Obj.legal_wire.map (hA.map a)) (lF fun _ _ a=>plot_val (hd.map a)),by
   rw [Paint.read_pi,HX.Obj.Sub.zone_pi hA hT]
   simp only [show ∀ i,_ from fun i=>(d i).prop]⟩
def pow (d:Shade r U) (I:NSA.Obj.{0}) [z.G.Small I]:Shade r (U.pow I):=
 Shade.pi (fun _=>d) (legalK X) (legalK U) (legalK d)
def image {f:(HX.Hom (X) (Y))} (d:Shade r U) (p:Spell f) (cy:Shade r (⊥ :Y.Sub)):
   Shade r (f.image U):=
 ⟨(d.val.map p.val).join cy.val,by
   rw [Paint.read_join,Paint.read_map,d.2,cy.2]
   exact (by simpa only [p.hom] using! (p.desc.zone_image U).symm)⟩
def preimage {f:(HX.Hom (X) (Y))} (d:Shade r V) (p:Spell f) (cx:Shade r (⊤ :X.Sub)):
   Shade r (f.preimage V):=
 ⟨cx.val.requireIn p.val d.val,by
   rw [Paint.read_requireIn,d.2,cx.2]
   exact (by simpa only [p.hom] using! (p.desc.zone_preimage V).symm)⟩
set_option maxHeartbeats 3200000 in
theorem legal_move:Legal (@move z m r):=by
 refine lF fun _ x0 hx=>pF fun _ q1 u0 hu=>pF fun _ q2 t0 ht=>pF fun _ q3 d0 hd=>pF fun P q4 e0 he=>?_
 have d:=(hd.reindex q4)
 exact d
set_option maxHeartbeats 3200000 in
theorem legal_prod:Legal (@prod z m r):=by
 refine lF fun _ x0 hx=>pF fun _ q1 y0 hy=>pF fun _ q2 u0 hu=>pF fun _ q3 v0 hv=>pF fun _ q4 d0 hd=>pF fun P q5 e0 he=>?_
 have x:=(((((hx.reindex q1).reindex q2).reindex q3).reindex q4).reindex q5)
 have y:=((((hy.reindex q2).reindex q3).reindex q4).reindex q5)
 have d:=(hd.reindex q5)
 have e:=he
 exact ((((Paint.legal_prod (r:=r)).map (Obj.legal_wire.map x)).app (Obj.legal_wire.map y)).app (plot_val d)).app (plot_val e)
set_option maxHeartbeats 3200000 in
theorem legal_pi:Legal (@pi z m r):=by
 refine lF fun _ ii0 hii=>pF fun _ q1 ss0 hss=>pF fun _ q2 a0 ha=>pF fun _ q3 t0 ht=>pF fun _ q4 d0 hd=>pF fun _ q5 la0 hla=>pF fun _ q6 lt0 hlt=>pF fun P q7 ld0 hld=>?_
 have ii:=(((((((hii.reindex q1).reindex q2).reindex q3).reindex q4).reindex q5).reindex q6).reindex q7)
 have ss:=((((((hss.reindex q2).reindex q3).reindex q4).reindex q5).reindex q6).reindex q7)
 have a:=(((((ha.reindex q3).reindex q4).reindex q5).reindex q6).reindex q7)
 let a_:=(fun i:P=>a0 (q3 (q4 (q5 (q6 (q7 i))))))
 let t_:=(fun i:P=>t0 (q4 (q5 (q6 (q7 i)))))
 have d:=(((hd.reindex q5).reindex q6).reindex q7)
 let d_:=(fun i:P=>d0 (q5 (q6 (q7 i))))
 let la_:=(fun i:P=>la0 (q6 (q7 i)))
 let ld_:=(fun i:P=>ld0 i)
 have w:Plot (fun i j=>(a_ i j).wire):=pF fun _ q _ k=>Obj.legal_wire.map ((a.reindex q).app k)
 have e:Plot (fun i j=>(d_ i j).val):=pF fun _ q _ k=>plot_val ((d.reindex q).app k)
 have u:∀ i,Legal (fun j=>(a_ i j).wire):=fun i=>lF fun _ _ k=>Obj.legal_wire.map ((la_ i).map k)
 have l:∀ i,Legal (fun j=>(d_ i j).val):=fun i=>lF fun _ _ k=>plot_val ((ld_ i).map k)
 exact ((((((Paint.legal_pi (r:=r)).map ii).app ss).app w).app e).app (plot_proof u)).app (plot_proof l)
set_option maxHeartbeats 3200000 in
theorem legal_pow:Legal (@pow z m r):=by
 refine lF fun _ x0 hx=>pF fun _ q1 u0 hu=>pF fun _ q2 d0 hd=>pF fun _ q3 ii0 hii=>pF fun P q4 ss0 hss=>?_
 have x:=((((hx.reindex q1).reindex q2).reindex q3).reindex q4)
 let x_:=(fun i:P=>x0 (q1 (q2 (q3 (q4 i)))))
 have u:=(((hu.reindex q2).reindex q3).reindex q4)
 let u_:=(fun i:P=>u0 (q2 (q3 (q4 i))))
 have d:=((hd.reindex q3).reindex q4)
 let d_:=(fun i:P=>d0 (q3 (q4 i)))
 have ii:=(hii.reindex q4)
 let ii_:=(fun i:P=>ii0 (q4 i))
 have ss:=hss
 have c:Plot (fun i (_:ii_ i)=>x_ i):=pF fun _ q _ _=>x.reindex q
 have a:Plot (fun i (_:ii_ i)=>u_ i):=pF fun _ q _ _=>u.reindex q
 have b:Plot (fun i (_:ii_ i)=>d_ i):=pF fun _ q _ _=>d.reindex q
 exact ((((((((legal_pi (r:=r) (m:=m)).map ii).app ss).app c).app a).app b).app
   (plot_proof fun i=>legalK (x_ i))).app (plot_proof fun i=>legalK (u_ i))).app (plot_proof fun i=>legalK (d_ i))
set_option maxHeartbeats 3200000 in
theorem legal_image:Legal (@image z m r):=by
 refine lF fun _ x0 hx=>pF fun _ q1 y0 hy=>pF fun _ q2 u0 hu=>pF fun _ q3 f0 hf=>pF fun _ q4 d0 hd=>pF fun _ q5 p0 hp=>pF fun P q6 c0 hc=>?_
 have x:=((((((hx.reindex q1).reindex q2).reindex q3).reindex q4).reindex q5).reindex q6)
 have y:=(((((hy.reindex q2).reindex q3).reindex q4).reindex q5).reindex q6)
 have d:=((hd.reindex q5).reindex q6)
 have p:=(hp.reindex q6)
 have c:=hc
 have w:=Obj.legal_wire.map y
 have a:=((((Paint.legal_map (r:=r)).map (Obj.legal_wire.map x)).app w).app (plot_val d)).app (plot_val p)
 exact (((Paint.legal_join (r:=r)).map w).app a).app (plot_val c)
set_option maxHeartbeats 3200000 in
theorem legal_preimage:Legal (@preimage z m r):=by
 refine lF fun _ x0 hx=>pF fun _ q1 y0 hy=>pF fun _ q2 v0 hv=>pF fun _ q3 f0 hf=>pF fun _ q4 d0 hd=>pF fun _ q5 p0 hp=>pF fun P q6 c0 hc=>?_
 have x:=((((((hx.reindex q1).reindex q2).reindex q3).reindex q4).reindex q5).reindex q6)
 have y:=(((((hy.reindex q2).reindex q3).reindex q4).reindex q5).reindex q6)
 have d:=((hd.reindex q5).reindex q6)
 have p:=(hp.reindex q6)
 have c:=hc
 exact (((((Paint.legal_requireIn (r:=r)).map (Obj.legal_wire.map x)).app (Obj.legal_wire.map y)).app
   (plot_val c)).app (plot_val p)).app (plot_val d)
end Shade
namespace Canvas
def prod (c:Canvas r X) (d:Canvas r Y):Canvas r ((HX.Obj.prod (X) (Y))):=
 (c.1.prod d.1,c.2.prod d.2)
def pi (c:∀ i,Canvas r (A i)) (hA:Legal A:=by solve_by_elim [lC,lB,lM,pA]) (hc:Legal c:=by solve_by_elim [lC,lB,lM,pA]):
   Canvas r ((RankCircuits.HX.Obj.pi (fun i=>A i))):=
 ((Shade.pi (fun i=>(c i).1) hA
    (lF fun _ _ a=>HX.Obj.Sub.legal_top.map (hA.map a)) (lF fun _ _ a=>(hc.map a).1)).move (HX.Obj.Sub.pi_top hA),
   (Shade.pi (fun i=>(c i).2) hA
    (lF fun _ _ a=>HX.Obj.Sub.legal_bot.map (hA.map a)) (lF fun _ _ a=>(hc.map a).2)).move HX.Obj.Sub.pi_bot)
def pow (c:Canvas r X) (I:NSA.Obj.{0}) [z.G.Small I]:
   Canvas r (X.pow I):=
 pi (fun _=>c) (legalK X) (legalK c)
def graph {f:(HX.Hom (X) (Y))} (c:Canvas r X) (d:Canvas r Y) (p:Spell f):Shade r f.graph:=
 (c.1.image ((Spell.id X).pair p) (c.prod d).2).move (by
   apply HX.Obj.Sub.ext;intro x;simp [Hom.mem_graph,Hom.mem_image,Hom.mem_range,HX.Obj.El.ext_iff])
def source {f:(HX.Hom (X) (Y))} (g:Shade r f.graph) (d:Shade r (⊥ :X.Sub)):
   Canvas r X:=
 ⟨(g.image (.fst ..) d).move (by apply HX.Obj.Sub.ext;intro x;simp [Hom.mem_graph,Hom.mem_image,HX.Obj.El.exists_pair]),d⟩
set_option maxHeartbeats 3200000 in
theorem legal_prod:Legal (@prod z m r):=by
 refine lF fun _ x0 hx=>pF fun _ q1 y0 hy=>pF fun _ q2 c0 hc=>pF fun P q3 d0 hd=>?_
 have x:=(((hx.reindex q1).reindex q2).reindex q3)
 have y:=((hy.reindex q2).reindex q3)
 have c:=(hc.reindex q3)
 have d:=hd
 have p:=((Shade.legal_prod (r:=r) (m:=m)).map x).app y
 exact ⟨(((p.app (Obj.Sub.legal_top.map x)).app (Obj.Sub.legal_top.map y)).app (plot_fst c)).app (plot_fst d),
    (((p.app (Obj.Sub.legal_bot.map x)).app (Obj.Sub.legal_bot.map y)).app (plot_snd c)).app (plot_snd d)⟩
set_option maxHeartbeats 3200000 in
theorem legal_pi:Legal (@pi z m r):=by
 refine lF fun _ ii0 hii=>pF fun _ q1 ss0 hss=>pF fun _ q2 a0 ha=>pF fun _ q3 c0 hc=>pF fun _ q4 la0 hla=>pF fun P q5 lc0 hlc=>?_
 have ii:=(((((hii.reindex q1).reindex q2).reindex q3).reindex q4).reindex q5)
 have ss:=((((hss.reindex q2).reindex q3).reindex q4).reindex q5)
 have a:=(((ha.reindex q3).reindex q4).reindex q5)
 let a_:=(fun i:P=>a0 (q3 (q4 (q5 i))))
 have c:=((hc.reindex q4).reindex q5)
 let c_:=(fun i:P=>c0 (q4 (q5 i)))
 have la:=(hla.reindex q5)
 let la_:=(fun i:P=>la0 (q5 i))
 let lc_:=(fun i:P=>lc0 i)
 have p:=(((Shade.legal_pi (r:=r) (m:=m)).map ii).app ss).app a
 have h:Plot (fun i j=>(⊤ :(a_ i j).Sub)):=pF fun _ q _ k=>Obj.Sub.legal_top.map ((a.reindex q).app k)
 have l:Plot (fun i j=>(⊥ :(a_ i j).Sub)):=pF fun _ q _ k=>Obj.Sub.legal_bot.map ((a.reindex q).app k)
 have u:Plot (fun i j=>(c_ i j).1):=pF fun _ q _ k=>plot_fst ((c.reindex q).app k)
 have v:Plot (fun i j=>(c_ i j).2):=pF fun _ q _ k=>plot_snd ((c.reindex q).app k)
 exact ⟨((((p.app h).app u).app la).app (plot_proof fun i=>lF fun _ _ k=>Obj.Sub.legal_top.map ((la_ i).map k))).app
   (plot_proof fun i=>lF fun _ _ k=>plot_fst ((lc_ i).map k)),
   ((((p.app l).app v).app la).app (plot_proof fun i=>lF fun _ _ k=>Obj.Sub.legal_bot.map ((la_ i).map k))).app
   (plot_proof fun i=>lF fun _ _ k=>plot_snd ((lc_ i).map k))⟩
set_option maxHeartbeats 3200000 in
theorem legal_pow:Legal (@pow z m r):=by
 refine lF fun _ x0 hx=>pF fun _ q1 c0 hc=>pF fun _ q2 ii0 hii=>pF fun P q3 ss0 hss=>?_
 have x:=(((hx.reindex q1).reindex q2).reindex q3)
 let x_:=(fun i:P=>x0 (q1 (q2 (q3 i))))
 have c:=((hc.reindex q2).reindex q3)
 let c_:=(fun i:P=>c0 (q2 (q3 i)))
 have ii:=(hii.reindex q3)
 let ii_:=(fun i:P=>ii0 (q3 i))
 have ss:=hss
 have a:Plot (fun i (_:ii_ i)=>x_ i):=pF fun _ q _ _=>x.reindex q
 have b:Plot (fun i (_:ii_ i)=>c_ i):=pF fun _ q _ _=>c.reindex q
 exact ((((((legal_pi (r:=r) (m:=m)).map ii).app ss).app a).app b).app
   (plot_proof fun i=>legalK (x_ i))).app (plot_proof fun i=>legalK (c_ i))
set_option maxHeartbeats 3200000 in
theorem legal_graph:Legal (@graph z m r):=by
 refine lF fun _ x0 hx=>pF fun _ q1 y0 hy=>pF fun _ q2 f0 hf=>pF fun _ q3 c0 hc=>pF fun _ q4 d0 hd=>pF fun P q5 p0 hp=>?_
 have x:=(((((hx.reindex q1).reindex q2).reindex q3).reindex q4).reindex q5)
 have y:=((((hy.reindex q2).reindex q3).reindex q4).reindex q5)
 have f:=(((hf.reindex q3).reindex q4).reindex q5)
 have c:=((hc.reindex q4).reindex q5)
 have d:=(hd.reindex q5)
 have p:=hp
 have k:=(Obj.legal_prod.map x).app y
 have a:=(((legal_prod (m:=m) (r:=r)).map x).app y).app c
 have b:=((((Hom.legal_pair.map x).app x).app y).app (Hom.legal_id.map x)).app f
 have e:=((((((Spell.legal_pair.map x).app x).app y).app (Hom.legal_id.map x)).app f).app (Spell.legal_id.map x)).app p
 exact (((((((Shade.legal_image (m:=m) (r:=r)).map x).app k).app (Obj.Sub.legal_top.map x)).app b).app
   (plot_fst c)).app e).app (plot_snd (a.app d))
set_option maxHeartbeats 3200000 in
theorem legal_source:Legal (@source z m r):=by
 refine lF fun _ x0 hx=>pF fun _ q1 y0 hy=>pF fun _ q2 f0 hf=>pF fun _ q3 g0 hg=>pF fun P q4 d0 hd=>?_
 have x:=((((hx.reindex q1).reindex q2).reindex q3).reindex q4)
 have y:=(((hy.reindex q2).reindex q3).reindex q4)
 have f:=((hf.reindex q3).reindex q4)
 have g:=(hg.reindex q4)
 have d:=hd
 have k:=(Obj.legal_prod.map x).app y
 have a:=((Hom.legal_graph.map x).app y).app f
 exact ⟨(((((((Shade.legal_image (m:=m) (r:=r)).map k).app x).app a).app ((Hom.legal_fst.map x).app y)).app g).app
   ((Spell.legal_fst.map x).app y)).app d,d⟩
end Canvas
end EllipticRank.Flux
namespace RankCircuits
open NSA Growth Square Curve Bundle HX HX.Obj
open Tally
namespace HX.Obj.Flag
variable {G:Scale}{κC:HX.Sig G}{C:HX G κC}{V:C.Obj}
 (X Y H:V.Flag)
lemma nd_scale_add_sq {c:(Hf ℝ)} (m:G.Mod c) (p:0≤G.res c):
   (X+H.scale c m).nd Y^2≤X.nd Y^2+(G.res c)^2*H.nnorm^2
     + 2*((G.res c*X.npair H) - (G.res c*Y.npair H)):=by
 unfold nd nnorm npair
 rw [unitPt_add,unitPt_scale]
 simpa [mul_pow,max_eq_left p] using
   X.unitPt.d_add_sq Y.unitPt (G.res c • H.unitPt) 0
lemma npair_scaled_self {c:(Hf ℝ)} (m:G.Mod c) (p:0≤G.res c):
   (H.scale c m).npair H=G.res c*H.nnorm ^ 2:=by
 unfold npair nnorm
 simp [unitPt_scale H m,max_eq_left p]
lemma ntr_add_flags:(X+Y).ntr=X.ntr+Y.ntr:=by simp [ntr,unitPt_add]
end HX.Obj.Flag
open VF Square Igneous Freeze ScaleSeq Pas Assembly
open scoped Square.CastFees
variable {z:Archive}{s:Slot}
namespace Ink
variable {p:HPrime}
variable [PlaceAPI]
variable {X Y H:(z.main.X s).Flag}
def drift (z:Archive) (s:Slot) (H X Y:(z.main.X s).Flag) (p:HPrime):=
 ((lens z s p X).npair (lens z s p H) -
   (lens z s p Y).npair (lens z s p H)) - (X.npair H - Y.npair H)
omit [PlaceAPI] in
lemma legal_drift (z:Archive):Legal (drift z):=by
 refine lF fun _ a0 ha=>pF fun _ q1 h0 hh=>pF fun _ q2 x0 hx=>pF fun _ q3 y0 hy=>pF fun P q4 j0 hj=>?_
 have a:=((((ha.reindex q1).reindex q2).reindex q3).reindex q4)
 have h:=(((hh.reindex q2).reindex q3).reindex q4)
 have x:=((hx.reindex q3).reindex q4)
 have y:=(hy.reindex q4)
 have j:=hj
 have b:=((legal_lens z).map a).app j
 have c:=Flag.legal_npair.map (((legal_film z).map a).app j)
 have d:=Flag.legal_npair.map (z.main.legal_X.map a)
 exact (Scale.legal_sub.map ((Scale.legal_sub.map ((c.app (b.app x)).app (b.app h))).app
   ((c.app (b.app y)).app (b.app h)))).app ((Scale.legal_sub.map ((d.app x).app h)).app ((d.app y).app h))
private lemma shift87 {F:Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
   {a b x y:F} (h:AlmostLE 2 a b) (l:x-y≤a-b):AlmostLE 2 x y:=by
 intro k
 apply h
 apply k.trans
 apply Grow.of_abs_le
 rw [abs_of_nonneg (le_max_right ..),abs_of_nonneg (le_max_right ..)]
 exact max_le_max_right _ l
private lemma res87 {k:Hy ℝ} (G:Scale) (f:gR 2 k 1):gR 2 (G.res k) 1:=by
 have e:=B35.resMod (bot_le:(⊥:Scale)≤G) (show (⊥:Scale).Mod k by rwa [Scale.Mod,Scale.v_bot])
 rw [Scale.Mod,Scale.v_bot] at e
 rwa [RTrop.grow,Scale.R.val_ofNat,Scale.R.val_one]
private lemma high87 {k:Hy ℝ} (G:Scale) (f:gR 2 k 1) (u:gR 2 1 k):gR 2 1 (G.res k):=by
 have n:=resBig68 (bot_le:(⊥:Scale)≤G) (show (⊥:Scale).Mod k by rwa [Scale.Mod,Scale.v_bot]) (by rwa [Scale.v_bot])
 rw [Scale.v_bot] at n
 simpa using n
private lemma double87 {F:Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {x:F} (f:gR 2 x 1):gR 2 (2*x) 1:=by
 rw [two_mul]
 exact f.add f
set_option maxHeartbeats 700000 in
private lemma close87 {F:Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
 {r a b c k x y u v d e m w q l t i j:F}
 (f:gR 2 r 1) (s:AlmostLE 2 k b)
 (h:AlmostEq 2 (x-y) (u+v-u)) (z:AlmostEq 2 w v) (o:AlmostEq 2 i j)
 (r1:b≤c+r^2*j+2*(r*d-r*e)) (r2:a≤k+r^2*i+2*(r*q-r*l)) (y1:t=r*i):
 AlmostLE 2 a (c+2*r*(2*x-l-(2*y-m)-(2*w-t)-((m-q)-(d-e)))):=by
 have h1:=AlmostEq.mul_left (AlmostEq.sub h z) (double87 (double87 f))
 have h2:=AlmostEq.mul_left o (by simpa only [one_pow] using f.pow 2 : gR 2 (r^2) 1)
 have g:=AlmostLE.add (AlmostLE.add s (AlmostEq.symm h1).le) (AlmostEq.symm h2).le
 apply shift87 g
 rw [y1]
 linarith only [r1,r2]
set_option maxHeartbeats 2800000 in
lemma Shot.catchup (h:Shot z s p)
   (x:Still z s X) (y:Still z s Y) (m:gR 2 (X.nd Y) 1)
   (i:Paid z s H) {c:(Hf ℝ)} (f:gR 2 (c) 1) (pos:0 ≤ ((z.main.G)).res c):
   pL 2 (((lens z s p) (X+H.scale c (Grow.weaken f))).nd ((lens z s p) Y+((lens z s p) H).scale c (Grow.weaken f))^2) (
         X.nd Y^2+2*((z.main.G)).res c*(tax z s H X (H.scale c (Grow.weaken f)) p - drift z s H X Y p)):=by
 let Z:=H.scale c (Grow.weaken f)
 have j:Paid z s Z:=i.scale f
 have hz:=x.add j.still
 have close:=j.cheap.close X
 have mm:gR 2 ((X+Z).nd Y) (1):=by
   refine Grow.trans (Grow.of_abs_le ?_) (Grow.add close.nd m)
   rw [abs_of_nonneg ((X+Z).nd_nonneg Y),abs_of_nonneg (add_nonneg ((X+Z).nd_nonneg X) (X.nd_nonneg Y))]
   exact (X+Z).nd_triangle X Y
 have cz:Z.Close 0:=by simpa using j.cheap.close 0
 have ci:H.Close 0:=by simpa using i.cheap.close 0
 have t:=h.trace_gap hz x close
 rw [Flag.ntr_add_flags] at t
 have tr:=h.trace j.still cz
 have v:=h.self i.still ci
 have sq:=h.sq hz y mm
 have mc:z.main.G.Mod c:=Grow.weaken f
 let T:=lens z s p
 have hl:(T Z).npair (T H)=z.main.G.res c * (T H).nnorm^2:=
   (congrArg (fun W=>(W.npair (T H))) (show T Z=(T H).scale c mc from h.scale H c mc)).trans
    ((T H).npair_scaled_self mc pos)
 have e1:=X.nd_scale_add_sq Y H mc pos
 have e2:=(T Y).nd_scale_add_sq (T (X+Z)) (T H) mc pos
 rw [Flag.nd_comm] at sq
 rw [Flag.nd_comm]
 exact close87 (m:=(T X).npair (T H)) (res87 z.main.G f) sq t tr v e1 e2 hl
namespace Lot
variable (L:Lot z s) (x:Floats z s X) (i:Paid z s H)
 (b:H.box 2)
include x i b
omit b in
private lemma tax_nn {c:(Hf ℝ)} (f:gR 2 (c) 1) (u:gR 2 1 (c))
   (pos:0 ≤ ((z.main.G)).res c) (m:p ∈ L.k):
   pL 2 0 (tax z s H X (H.scale c (Grow.weaken f)) p):=by
 have w:=(L.shot m).catchup x.toStill x.toStill
   (by rw [Flag.nd_self];exact Grow.zero _) i f pos
 unfold drift at w
 simp only [Flag.nd_self,sub_self,sub_zero,zero_pow (by decide:2≠0),zero_add] at w
 have u1:=high87 z.main.G f u
 have big:gR 2 1 (2*z.main.G.res c):=u1.trans (Grow.of_abs_le (by
   rw [abs_of_nonneg pos,abs_of_nonneg (by positivity:0≤2*z.main.G.res c)]
   linarith))
 have k:=AlmostLE.trans (AlmostLE.of_le (sq_nonneg _)) w
 have t:=AlmostLE.mul_left_nonneg k (inv_nonneg.mpr (by positivity:0≤2*z.main.G.res c)) (Grow.inv_bounded big)
 have ne:2*z.main.G.res c≠0:=by intro e;rw [e] at big;exact one_ne_zero big.eq_zero
 simp only [mul_zero,inv_mul_cancel_left₀ ne] at t
 exact t
lemma affine {c:(Hf ℝ)} (f:gR 2 (c) 1) (u:gR 2 1 (c)) (n:0≤ c):
   ∀ᶠ p in L.typical,
     pM 2 ((lens z s p (X+H.scale c (Grow.weaken f))).nd (lens z s p X+(lens z s p H).scale c (Grow.weaken f))) (1):=by
 have pos:0 ≤ ((z.main.G)).res c:=B35.nonneg (Grow.weaken f) n
 have loss:L.draw.Loss (tax z s H X (H.scale c (Grow.weaken f))):=
   ⟨legalTax87 H X _,fun _ m=>L.tax_nn x i f u pos m,L.upper x b (i.scale f)⟩
 filter_upwards [L.support,loss.thin] with p m t
 have w:=(L.shot m).catchup x.toStill x.toStill
   (by rw [Flag.nd_self];exact Grow.zero _) i f pos
 unfold drift at w
 simp only [Flag.nd_self,sub_self,sub_zero,zero_pow (by decide:2≠0),zero_add] at w
 have tiny:AlmostEq 2 (tax z s H X (H.scale c (Grow.weaken f)) p) 0:=by
   rw [AlmostEq,sub_zero];exact t
 have q:=AlmostLE.trans w (AlmostEq.mul_left tiny (double87 (res87 z.main.G f))).le
 rw [mul_zero] at q
 intro k
 apply q
 rw [sub_zero,max_eq_left (sq_nonneg _)]
 simpa only [one_pow] using Grow.pow k 2
set_option maxHeartbeats 730000 in
private lemma recover_high
   (y:Still z s Y) (d:gR 2 (X.nd Y) 1):
   ∀ᶠ p in L.typical,pM 2 (max (drift z s H X Y p) 0) (1):=by
 apply Meter.Loss.thin
 have l:Legal (fun p=>max (drift z s H X Y p) 0):=by
   have k:=((((legal_drift z).app (lC s)).app (lC H)).app (lC X)).app (lC Y)
   exact lF fun P _ j=>(Scale.legal_max.map (k.map j)).app (lC 0 P)
 refine ⟨l,fun _ _=>.of_le (le_max_right ..),?_⟩
 apply L.draw.upper l
 intro e ep eu ef
 let a:=(1+X.nd Y ^ 2)/e
 have aa:0 < a∧gR 2 1 (a)∧gR 2 (a) (1):=by
   unfold a
   have n:gR 2 (X.nd Y ^ 2) 1:=by simpa only [one_pow] using d.pow 2
   have l:gR 2 1 (1+X.nd Y ^ 2):=Grow.of_abs_le (by rw [abs_one,abs_of_nonneg (by positivity)];exact le_add_of_nonneg_right (sq_nonneg _))
   refine ⟨by positivity,?_,?_⟩
   · have q:=ef.mul (Grow.refl (g:=2) e⁻¹)
     rw [mul_inv_cancel₀ ep.ne',one_mul] at q
     simpa only [one_mul,div_eq_mul_inv] using l.mul q
   · simpa only [mul_one,div_eq_mul_inv] using (Grow.add (Grow.refl _) n).mul (Grow.inv_bounded eu)
 have f:gR 2 (a.val) (1):=by
   have t:=aa.2.2
   rwa [RTrop.grow,Scale.R.val_ofNat,Scale.R.val_one] at t
 have u:gR 2 1 (a.val):=by
   have t:=aa.2.1
   rwa [RTrop.grow,Scale.R.val_ofNat,Scale.R.val_one] at t
 refine ⟨_,legalTax87 H X _,L.upper x b (i.scale f),?_⟩
 intro p m
 have pos:0 ≤ ((z.main.G)).res a.val:=by rw [Scale.res_val];exact aa.1.le
 have nn:=L.tax_nn x i f u pos m
 have w:=(L.shot m).catchup x.toStill y d i f pos
 rw [Scale.res_val] at w
 have ae:a*e=1+X.nd Y^2:=div_mul_cancel₀ _ ep.ne'
 have pos2:0<2*a:=mul_pos (by norm_num) aa.1
 rcases le_total (drift z s H X Y p) 0 with le|ge
 · rw [max_eq_right le]
   exact AlmostLE.trans nn (AlmostLE.of_le (le_add_of_nonneg_right ep.le))
 rw [max_eq_left ge]
 have b2:gR 2 1 (2*a):=aa.2.1.trans (Grow.of_abs_le (by
   rw [abs_of_pos aa.1,abs_of_pos pos2,two_mul];exact le_add_of_nonneg_right aa.1.le))
 have n:=AlmostLE.trans (AlmostLE.of_le (sq_nonneg _)) w
 have k:=AlmostLE.mul_left_nonneg n (inv_pos.mpr pos2).le (Grow.inv_bounded b2)
 apply shift87 k
 apply le_of_mul_le_mul_left _ pos2
 rw [mul_sub,mul_sub,mul_inv_cancel_left₀ pos2.ne',mul_inv_cancel_left₀ pos2.ne']
 linarith only [ae,sq_nonneg (X.nd Y)]
lemma recover (y:Floats z s Y) (d:gR 2 (X.nd Y) 1):
   ∀ᶠ p in L.typical,
     pE 2 ((lens z s p X).npair (lens z s p H) - (lens z s p Y).npair (lens z s p H)) (
         X.npair H - Y.npair H):=by
 filter_upwards [L.recover_high x i b y.toStill d,
   L.recover_high y i b x.toStill (by rwa [Flag.nd_comm])] with p a e
 unfold drift at a e
 apply AlmostLE.antisymm
 · exact a
 · have q:(lens z s p Y).npair (lens z s p H) - (lens z s p X).npair (lens z s p H) - (Y.npair H-X.npair H)=
     X.npair H-Y.npair H-((lens z s p X).npair (lens z s p H)-(lens z s p Y).npair (lens z s p H)):=by abel
   rw [q] at e
   exact e
end Lot
end Ink
end RankCircuits
namespace RankCircuits.Bisque
open Square Igneous NSA Growth ScaleSeq HX HX.Obj Archive Tally
variable {z:Archive}
open Igneous.Radio Ramp
open scoped Rack
open scoped Bench Kilnbits
namespace Needle
variable [z.Ukulele][z.Paver][z.PaverOK]
variable (n:Needle z)
private def spot (B D t k:ℕ):Fin (B+1) × Fin (D+1):=
 (⟨min t B,by omega⟩,⟨min k D,by omega⟩)
private theorem chain (B D:ℕ) {A:Type*} (a:A) (f g:Fin B →A →A):
   ∃ x:Fin (B+1) × Fin (D+1) →A,
     (∀ i:Fin B,x (spot B D (i.val+1) D)=f i (x (spot B D i.val 0))) ∧
     (∀ (i:Fin B) k,k < D →
       x (spot B D (i.val+1) k)=g i (x (spot B D (i.val+1) (k+1)))):=by
 let step (t:ℕ) (p:ℕ →A) (k:ℕ):=
   if h:t < B then (g ⟨t,h⟩)^[D-k] (f ⟨t,h⟩ (p 0)) else a
 let y:ℕ →ℕ →A:=Nat.rec (fun _=>a) step
 let x (r:Fin (B+1) × Fin (D+1)):=y r.1.val r.2.val
 have e t k (l:t≤B) (m:k≤D):x (spot B D t k)=y t k:=by
   simp [x,spot,min_eq_left l,min_eq_left m]
 have z (i:Fin B) k:y (i.val+1) k=(g i)^[D-k] (f i (y i.val 0)):=by
   change step i.val (y i.val) k=_
   simp [step]
 refine ⟨x,fun i=>?_,fun i k l=>?_⟩
 · rw [e _ _ i.isLt le_rfl,e _ _ i.isLt.le (by omega),z];simp
 · rw [e _ _ i.isLt l.le,e _ _ i.isLt l,z,z,
     show D-k=D-(k+1)+1 by omega,Function.iterate_succ_apply']
section
open NSA.ShelfModel hiding full
open NSA.Transfer Filter
private lemma extFin87 {n:fixed ℕ}{i k:HFin n}(e:hval i=hval k):i=k:=by
 obtain ⟨j,a,h⟩:=exists_rep_hy n
 obtain ⟨r,b,u⟩:=(rep_hfin h).exists_rep i
 obtain ⟨s,c,v⟩:=((rep_hfin h).reidx r).exists_rep k
 have f:=(h.reidx r).reidx s
 exact ((u.reidx s).eq_iff v).mpr (((rep_hval f (u.reidx s)).eq_iff (rep_hval f v)).mp e |>.mono fun _ q=>Fin.ext q)
private lemma ixEx87 {j:Stage} {n x:Hy ℕ} {N X:Sample→ℕ} (b:Rep j n N) (t:Rep j x X):
    ∃i:HFin (n+1),hval i=min x n:=by
 obtain ⟨y,g⟩:=(rep_hfin (pa b (po j))).exists_represented (fun i=>⟨min (X i) (N i),Nat.lt_succ_of_le (min_le_right ..)⟩)
 exact ⟨y,(rep_hval (pa b (po j)) g).unique (Lift.rep_map₂ min t b)⟩
private lemma ixRep87 {j:Stage} {n x:Hy ℕ} {N X:Sample→ℕ} (b:Rep j n N) (t:Rep j x X):
    Rep j (ixEx87 b t).choose (fun i=>(⟨min (X i) (N i),Nat.lt_succ_of_le (min_le_right ..)⟩:Fin (N i+1))):=by
 obtain ⟨y,g⟩:=(rep_hfin (pa b (po j))).exists_represented (fun i=>⟨min (X i) (N i),Nat.lt_succ_of_le (min_le_right ..)⟩)
 have l:=(rep_hval (pa b (po j)) g).unique (Lift.rep_map₂ min t b)
 rw [extFin87 ((ixEx87 b t).choose_spec.trans l.symm)]
 exact g
private lemma rowRep87 {j:Stage} {t k:Hy ℕ} {B D T K:Sample→ℕ}
    (b:Rep j breaths B) (d:Rep j full D) (u:Rep j t T) (v:Rep j k K):
    Rep j (row t k) (fun i=>spot (B i) (D i) (T i) (K i)):=
 rep_ipair (rep_hfin (pa b (po j))) (rep_hfin (pa d (po j))) (ixRep87 b u) (ixRep87 d v)
set_option maxHeartbeats 2500000 in
private theorem chain_star (A:NSA.Obj) (a:A) (f g:(NSA.Arr (Beat) ((NSA.Arr (A) (A))))):
   ∃ x:(NSA.Arr (StageRow) (A)),
     (∀ i,x (jobRow i full)=f i (x (row (hval i) 0))) ∧
     (∀ i k,k < full →x (jobRow i k)=g i (x (jobRow i (k+1)))):=by
 obtain ⟨j,B,D,b,d⟩:=pair_rep_hy breaths full
 obtain ⟨r,U,t⟩:=(rep_std j (Type _)).exists_rep A
 obtain ⟨m,x,xx⟩:=t.exists_rep a
 have T:=t.reidx m
 have w:=(b.reidx r).reidx m
 have v:=(d.reidx r).reidx m
 obtain ⟨q,F,e⟩:=(rep_arr (rep_hfin w) (rep_arr T T)).exists_rep f
 have T':=T.reidx q
 obtain ⟨l,G,z⟩:=(rep_arr (rep_hfin (w.reidx q)) (rep_arr T' T')).exists_rep g
 have bn:=(w.reidx q).reidx l
 have dn:=(v.reidx q).reidx l
 have at':=T'.reidx l
 have se:=rep_prod (rep_hfin (pa bn (po _))) (rep_hfin (pa dn (po _)))
 let S (i:Sample):=chain (B (r (m (q (l i))))) (D (r (m (q (l i))))) (x (q (l i))) (F (l i)) (G i)
 obtain ⟨y,hy⟩:=(rep_arr se at').exists_represented (fun i=>(S i).choose)
 refine ⟨y,?_,?_⟩
 · intro i
   obtain ⟨p,I,hi⟩:=(rep_hfin bn).exists_rep i
   have b1:=bn.reidx p
   have d1:=dn.reidx p
   have a1:=at'.reidx p
   have u:=rep_hval b1 hi
   have r1:=rep_ieval (se.reidx p) a1 (hy.reidx p) (rowRep87 b1 d1 (pa u (po _)) d1)
   have r2:=rep_ieval (se.reidx p) a1 (hy.reidx p) (rowRep87 b1 d1 u (pz _))
   have r3:=rep_ieval (rep_hfin b1) (rep_arr a1 a1) ((e.reidx l).reidx p) hi
   exact (r1.eq_iff (rep_ieval a1 a1 r3 r2)).mpr
     (Eventually.of_forall fun a=>(S (p a)).choose_spec.1 (I a))
 intro i k lt
 obtain ⟨p,I,hi⟩:=(rep_hfin bn).exists_rep i
 obtain ⟨a,K,hk⟩:=(rep_std p.stage ℕ).exists_rep k
 have b1:=(bn.reidx p).reidx a
 have d1:=(dn.reidx p).reidx a
 have a1:=(at'.reidx p).reidx a
 have s1:=(se.reidx p).reidx a
 have y1:=(hy.reidx p).reidx a
 have u:=pa (rep_hval b1 (hi.reidx a)) (po _)
 have r1:=rep_ieval s1 a1 y1 (rowRep87 b1 d1 u hk)
 have r2:=rep_ieval s1 a1 y1 (rowRep87 b1 d1 u (pa hk (po _)))
 have r3:=rep_ieval (rep_hfin b1) (rep_arr a1 a1) ((z.reidx p).reidx a) (hi.reidx a)
 exact (r1.eq_iff (rep_ieval a1 a1 r3 r2)).mpr
   (((plt hk d1).mp lt).mono fun j h=>(S (p (a j))).choose_spec.2 (I (a j)) (K j) h)
end
structure Cast where
 blob:Coat z.E →StageRow →Pipe →z.rawDeck.Flag
 legal:Legal blob
 band (c r j):Banded (count r) (blob c r j)
 rise (c i j):
   blob c (jobRow i full) j=blob c (row (hval i) 0) j+(n.dot (c i j)).val.val
 step (c i k) (l:k < full) (j):
   blob c (jobRow i k) j=(blob c (jobRow i (k+1)) (below j)).halve
     (blob c (jobRow i (k+1)) (above j)) (side j)
section
open NSA.ShelfModel NSA.Transfer Filter
universe u v w l d
variable {A:NSA.Obj.{u}} {B:NSA.Obj.{v}} {C:NSA.Obj.{w}} {D:NSA.Obj.{l}} {E:NSA.Obj.{d}}
private theorem p87pair {f:A→B} {g:A→C} (p:IsInternal f) (q:IsInternal g):
    IsInternal (fun x=>ipair (f x) (g x)):=by
  obtain ⟨f,rfl⟩:=p
  obtain ⟨g,rfl⟩:=q
  obtain ⟨j,_,_,a,b⟩:=pair_rep_hy A B
  obtain ⟨r,_,c⟩:=(rep_std j (Type w)).exists_rep C
  obtain ⟨t,y,h⟩:=(rep_arr (a.reidx r) (b.reidx r)).exists_rep f
  obtain ⟨s,z,k⟩:=(rep_arr ((a.reidx r).reidx t) (c.reidx t)).exists_rep g
  have a:=((a.reidx r).reidx t).reidx s
  have b:=((b.reidx r).reidx t).reidx s
  have c:=(c.reidx t).reidx s
  obtain ⟨F,e⟩:=(rep_arr a (rep_prod b c)).exists_represented (fun i x=>(y (s i) x,z i x))
  refine ⟨F,funext fun x=>?_⟩
  obtain ⟨l,_,u⟩:=a.exists_rep x
  have a:=a.reidx l
  have b:=b.reidx l
  have c:=c.reidx l
  exact ((rep_ipair b c (rep_ieval a b ((h.reidx s).reidx l) u)
    (rep_ieval a c (k.reidx l) u)).eq_iff (rep_ieval a (rep_prod b c) (e.reidx l) u)).mpr
    (Eventually.of_forall fun _=>rfl)
private theorem p87curry (f:Arr (ProdObj A B) C):
    ∃ k:Arr A (Arr B C),∀ x y,k x y=f (ipair x y):=by
  obtain ⟨j,_,_,a,b⟩:=pair_rep_hy A B
  obtain ⟨r,_,c⟩:=(rep_std j (Type w)).exists_rep C
  obtain ⟨t,y,h⟩:=(rep_arr (rep_prod (a.reidx r) (b.reidx r)) c).exists_rep f
  have a:=(a.reidx r).reidx t
  have b:=(b.reidx r).reidx t
  have c:=c.reidx t
  obtain ⟨k,e⟩:=(rep_arr a (rep_arr b c)).exists_represented (fun i x z=>y i (x,z))
  refine ⟨k,fun x z=>?_⟩
  obtain ⟨s,_,p⟩:=a.exists_rep x
  obtain ⟨l,_,q⟩:=(b.reidx s).exists_rep z
  have a:=(a.reidx s).reidx l
  have b:=(b.reidx s).reidx l
  have c:=(c.reidx s).reidx l
  have p:=p.reidx l
  exact ((rep_ieval b c (rep_ieval a (rep_arr b c) ((e.reidx s).reidx l) p) q).eq_iff
    (rep_ieval (rep_prod a b) c ((h.reidx s).reidx l) (rep_ipair a b p q))).mpr (Eventually.of_forall fun _=>rfl)
private theorem p87eval {f:A→Arr B C} {g:A→B} (hf:IsInternal f) (hg:IsInternal g):
    IsInternal (fun x=>f x (g x)):=by
  obtain ⟨f,rfl⟩:=hf
  obtain ⟨g,rfl⟩:=hg
  obtain ⟨j,_,_,a,b⟩:=pair_rep_hy A B
  obtain ⟨r,_,c⟩:=(rep_std j (Type w)).exists_rep C
  obtain ⟨t,y,h⟩:=(rep_arr (a.reidx r) (rep_arr (b.reidx r) c)).exists_rep f
  obtain ⟨s,z,k⟩:=(rep_arr ((a.reidx r).reidx t) ((b.reidx r).reidx t)).exists_rep g
  have a:=((a.reidx r).reidx t).reidx s
  have b:=((b.reidx r).reidx t).reidx s
  have c:=(c.reidx t).reidx s
  obtain ⟨F,e⟩:=(rep_arr a c).exists_represented (fun i x=>y (s i) x (z i x))
  refine ⟨F,funext fun x=>?_⟩
  obtain ⟨l,_,u⟩:=a.exists_rep x
  have a:=a.reidx l
  have b:=b.reidx l
  have c:=c.reidx l
  exact ((rep_ieval b c (rep_ieval a (rep_arr b c) ((h.reidx s).reidx l) u)
    (rep_ieval a b (k.reidx l) u)).eq_iff (rep_ieval a c (e.reidx l) u)).mpr (Eventually.of_forall fun _=>rfl)
private lemma quad87 (f:A→B→C→D→E)
    (h:IsInternal (fun i:ProdObj (ProdObj (ProdObj A B) C) D=>
      f (ifst (ifst (ifst i))) (isnd (ifst (ifst i))) (isnd (ifst i)) (isnd i))):
    ∃ t:Arr A (Arr B (Arr C (Arr D E))),∀ a b c d,t a b c d=f a b c d:=by
 obtain ⟨k,hk⟩:=h
 obtain ⟨r,hr⟩:=p87curry k
 obtain ⟨s,hs⟩:=p87curry r
 obtain ⟨t,ht⟩:=p87curry s
 refine ⟨t,fun a b c d=>?_⟩
 rw [ht,hs,hr]
 exact (congrFun hk _).symm.trans (by simp only [ifst_ipair,isnd_ipair])
end
set_option maxHeartbeats 1200000 in
theorem cast [z.main.C.FullStock]:Nonempty (Cast n):=by
 obtain ⟨p⟩:=n.press
 let A:=(NSA.Arr (Coat z.E) ((NSA.Arr (Pipe) (p.T))))
 let a:A:=(iconst _ (iconst _ p.stock))
 let U:=ProdObj (ProdObj (ProdObj Beat A) (Coat z.E)) Pipe
 have hi:IsInternal (fun j:U=>ifst (ifst (ifst j))):=first_internal.comp (first_internal.comp first_internal)
 have hv:IsInternal (fun j:U=>isnd (ifst (ifst j))):=second_internal.comp (first_internal.comp first_internal)
 have hc:IsInternal (fun j:U=>isnd (ifst j)):=second_internal.comp first_internal
 have hj:IsInternal (fun j:U=>isnd j):=second_internal
 have sy:IsInternal side:=by unfold side;exact isInternal_arr _
 have by':IsInternal below:=by unfold below;exact isInternal_arr _
 have ay:IsInternal above:=by unfold above;exact isInternal_arr _
 have rc:=p87eval hv hc
 obtain ⟨f,evf⟩:=quad87 (fun (i:Beat) (v:A) (c:Coat z.E) (j:Pipe)=>p.feed (ipair i (ipair (c i j) (v c j))))
   ((isInternal_arr p.feed).comp (p87pair hi (p87pair (p87eval (p87eval hc hi) hj) (p87eval rc hj))))
 obtain ⟨g,evg⟩:=quad87 (fun (i:Beat) (v:A) (c:Coat z.E) (j:Pipe)=>
     p.fold (ipair i (ipair (side j) (ipair (v c (below j)) (v c (above j))))))
   ((isInternal_arr p.fold).comp (p87pair hi (p87pair (sy.comp hj)
     (p87pair (p87eval rc (by'.comp hj)) (p87eval rc (ay.comp hj))))))
 obtain ⟨x,e,h⟩:=chain_star A a f g
 refine ⟨⟨fun c r j=>p.read (count r) (x r c j),by
     refine lF fun _ _ h=>pF fun _ q _ a=>pF fun P l _ j=>?_
     have d:=a.reindex l
     have c:=(h.reindex q).reindex l
     have z:=(legal_ieval_const x).map d
     have w:=(((legal_ieval.map (lC (Coat _) P)).app (lC (Arr Pipe p.T) P)).app z).app c
     exact (p.legal.map (val87.map (legal_ifst.map d))).app
       ((((legal_ieval.map (lC Pipe P)).app (lC p.T P)).app w).app j),
   fun _ _ _=>p.band ..,fun c i j=>?_,fun c i k l j=>?_⟩⟩
 · rw [count_job,count_start,e,evf,p.rise]
 · rw [count_job,count_job,h i k l,evg,p.step]
end Needle
end RankCircuits.Bisque
namespace EllipticRank.Desk
open RankCircuits NSA Growth HX Flux FQ
variable {z:Input}{m:Mill z}{r:Pool z}{X Y Z W:m.C.Obj}
structure Dress (r:Pool z) (f:(HX.Hom (X) (Y))) where
 src:Canvas r X
 dst:Canvas r Y
 map:Shade r f.graph
abbrev pigment:Space:=(internalSpace Dyn.{1}).prod ((internalSpace Dyn.{1}).prod
 ((internalSpace Dyn.{1}).prod ((internalSpace Dyn.{0}).prod (internalSpace Dyn.{0}))))
abbrev silk:=pigment.prod pigment
abbrev basket:=silk.prod (silk.prod pigment)
variable {f:(HX.Hom (X) (Y))}
instance:Law (Dress r f) basket:=
 Law.pull (β:=Canvas r X × Canvas r Y × Shade r f.graph) (fun a=>(a.src,a.dst,a.map))
instance:AllLegal (Dress r f):=
 ⟨fun a i=>⟨legal_all a.src i,legal_all a.dst i,legal_all a.map i⟩⟩
namespace Dress
theorem legal_mk:Legal (fun X Y=>@Dress.mk z m X Y r):=
 lF fun _ _ _=>pF fun _ _ _ _=>pF fun _ _ _ _=>pF fun _ _ _ a=>pF fun _ r _ b=>pF fun _ s _ c=>⟨(a.reindex r).reindex s,b.reindex s,c⟩
theorem legal_src:Legal (fun X Y=>@Dress.src z m X Y r):=
 lF fun _ _ _=>pF fun _ _ _ _=>pF fun _ _ _ _=>pF fun _ _ _ h=>h.1
theorem legal_dst:Legal (fun X Y=>@Dress.dst z m X Y r):=
 lF fun _ _ _=>pF fun _ _ _ _=>pF fun _ _ _ _=>pF fun _ _ _ h=>h.2.1
theorem legal_map:Legal (fun X Y=>@Dress.map z m X Y r):=
 lF fun _ _ _=>pF fun _ _ _ _=>pF fun _ _ _ _=>pF fun _ _ _ h=>h.2.2
def spell (cx:Canvas r X) (cy:Canvas r Y) (a:Spell f):Dress r f:=
 ⟨cx,cy,cx.graph cy a⟩
def id (cx:Canvas r X):Dress r (Hom.id X):=spell cx cx (Spell.id X)
def move {g:(HX.Hom (X) (Y))} (a:Dress r f) (_e:f=g):Dress r g:=
 ⟨a.src,a.dst,a.map.move (by rw [_e])⟩
def meet {U V:X.Sub} (a:Shade r U) (b:Shade r V):Shade r (U ⊓ V):=
 ⟨a.val.meet b.val,by rw [Pool.Paint.read_meet,a.prop,b.prop];rfl⟩
def comp {g:(HX.Hom (Y) (Z))} (b:Dress r g) (a:Dress r f):Dress r (g.comp f):=
 let c:=a.src.prod (b.src.prod b.dst)
 let l:=Spell.fst X ((HX.Obj.prod (Y) (Z)))
 let rt:=Spell.snd X ((HX.Obj.prod (Y) (Z)))
 let d:=meet (a.map.preimage (l.pair ((Spell.fst Y Z).comp rt)) c.1)
   (b.map.preimage rt c.1)
 ⟨a.src,b.dst,(d.image (l.pair ((Spell.snd Y Z).comp rt)) (a.src.prod b.dst).2).move (by
   apply HX.Obj.Sub.ext;intro
   simp [Hom.mem_image,Hom.mem_preimage,Obj.El.ext_iff,Obj.El.exists_pair,and_assoc])⟩
def twin {g:(HX.Hom (Z) (W))} (a:Dress r f) (b:Dress r g):Dress r (f.prod g):=
 let c:=a.src.prod b.src
 let d:=a.dst.prod b.dst
 let l:=Spell.fst ((HX.Obj.prod (X) (Z))) ((HX.Obj.prod (Y) (W)))
 let rt:=Spell.snd ((HX.Obj.prod (X) (Z))) ((HX.Obj.prod (Y) (W)))
 let p:=((Spell.fst X Z).comp l).pair ((Spell.fst Y W).comp rt)
 let q:=((Spell.snd X Z).comp l).pair ((Spell.snd Y W).comp rt)
 ⟨c,d,((a.map.prod b.map).preimage (p.pair q) (c.prod d).1).move
   (by apply HX.Obj.Sub.ext;intro;simp [Hom.mem_preimage,Obj.El.ext_iff])⟩
def copair {g:(HX.Hom (Z) (Y))} (a:Dress r f) (b:Dress r g):Dress r (f.copair g):=
 ((spell (a.dst.prod b.dst) a.dst ((Spell.fst Y Y).add (Spell.snd Y Y))).comp (a.twin b)).move
   (Hom.ext fun _=>by simp)
def neg (a:Dress r f):Dress r (-f):=
 ((spell a.dst a.dst (Spell.id Y).neg).comp a).move (Hom.ext fun _=>by simp)
def inverse (a:Dress r f) (h:f.Bijective):Dress r (f.inv h):=
 ⟨a.dst,a.src,(a.map.preimage ((Spell.snd Y X).pair (Spell.fst Y X)) (a.dst.prod a.src).1).move (by
   apply HX.Obj.Sub.ext;intro u;simp [Hom.mem_preimage]
   constructor
   · intro e;rw [←e];simp
   · intro e;rw [←e];simp)⟩
theorem legal_spell:Legal (@spell z m r):=by unfold spell;exact fun I=>pF fun J r_1 x a=>pF fun J_1 r_2 x_1 a_1=>pF fun J_2 r_3 x_2 a_2=>pF fun J_3 r_4 x_3 a_3=>pF fun J_4 r_5 x_4 a_4=>pF fun J_5 r_6 x_5 a_5=>(pA (pA (pA (pA (pA (pA (legal_mk J_5) (pA (pK a J_5) (pA (lI r_2 J_5) (pA (lI r_3 J_5) (pA (lI r_4 J_5) (pA (lI r_5 J_5) (pA (lI r_6 J_5) (plot_id J_5):):):):):):):) (pA (pK a_1 J_5) (pA (lI r_3 J_5) (pA (lI r_4 J_5) (pA (lI r_5 J_5) (pA (lI r_6 J_5) (plot_id J_5):):):):):):) (pA (pK a_2 J_5) (pA (lI r_4 J_5) (pA (lI r_5 J_5) (pA (lI r_6 J_5) (plot_id J_5):):):):):) (pA (pK a_3 J_5) (pA (lI r_5 J_5) (pA (lI r_6 J_5) (plot_id J_5):):):):) (pA (pK a_4 J_5) (pA (lI r_6 J_5) (plot_id J_5):):):) (pA (pA (pA (pA (pA (pA (Canvas.legal_graph J_5) (pA (pK a J_5) (pA (lI r_2 J_5) (pA (lI r_3 J_5) (pA (lI r_4 J_5) (pA (lI r_5 J_5) (pA (lI r_6 J_5) (plot_id J_5):):):):):):):) (pA (pK a_1 J_5) (pA (lI r_3 J_5) (pA (lI r_4 J_5) (pA (lI r_5 J_5) (pA (lI r_6 J_5) (plot_id J_5):):):):):):) (pA (pK a_2 J_5) (pA (lI r_4 J_5) (pA (lI r_5 J_5) (pA (lI r_6 J_5) (plot_id J_5):):):):):) (pA (pK a_3 J_5) (pA (lI r_5 J_5) (pA (lI r_6 J_5) (plot_id J_5):):):):) (pA (pK a_4 J_5) (pA (lI r_6 J_5) (plot_id J_5):):):) a_5:):)
theorem legal_id:Legal (@id z m r):=by unfold id;exact fun I=>pF fun J r_1 x a=>pF fun J_1 r_2 x_1 a_1 => (pA (pA (pA (pA (pA (pA (legal_spell J_1) (pA (pK a J_1) (pA (lI r_2 J_1) (plot_id J_1):):):) (pA (pK a J_1) (pA (lI r_2 J_1) (plot_id J_1):):):) (pA (Hom.legal_id J_1) (pA (pK a J_1) (pA (lI r_2 J_1) (plot_id J_1):):):):) a_1:) a_1:) (pA (Spell.legal_id J_1) (pA (pK a J_1) (pA (lI r_2 J_1) (plot_id J_1):):):):)
set_option maxHeartbeats 3200000 in
theorem legal_move:Legal (@move z m r):=by
 refine lF fun _ x0 hx=>pF fun _ q1 y0 hy=>pF fun _ q2 f0 hf=>pF fun _ q3 g0 hg=>pF fun _ q4 a0 ha=>pF fun P q5 e0 he=>?_
 have a:=(ha.reindex q5)
 exact a
set_option maxHeartbeats 3200000 in
theorem legal_meet:Legal (@meet z m r):=by
 refine lF fun _ x0 hx=>pF fun _ q1 u0 hu=>pF fun _ q2 v0 hv=>pF fun _ q3 a0 ha=>pF fun P q4 b0 hb=>?_
 have x:=((((hx.reindex q1).reindex q2).reindex q3).reindex q4)
 have a:=(ha.reindex q4)
 have b:=hb
 exact (((Pool.Paint.legal_meet (r:=r)).map (Obj.legal_wire.map x)).app (plot_val a)).app (plot_val b)
set_option maxHeartbeats 600000 in
private theorem compPlot87 {P:Probe} {X Y Z:P→m.C.Obj}
 {F:∀i,HX.Hom (X i) (Y i)} {G:∀i,HX.Hom (Y i) (Z i)}
 {A:∀i,Dress r (F i)} {B:∀i,Dress r (G i)}
 (x:Plot X) (y:Plot Y) (z:Plot Z) (f:Plot F) (g:Plot G) (a:Plot A) (b:Plot B):
 Plot (fun i=>(B i).comp (A i)):=by
 have srca:= ((((legal_src (r:=r) (m:=m)).map x).app y).app f).app a
 have mapa:= ((((legal_map (r:=r) (m:=m)).map x).app y).app f).app a
 have srcb:= ((((legal_src (r:=r) (m:=m)).map y).app z).app g).app b
 have dstb:= ((((legal_dst (r:=r) (m:=m)).map y).app z).app g).app b
 have mapb:= ((((legal_map (r:=r) (m:=m)).map y).app z).app g).app b
 let p0:=(Obj.legal_prod.map y).app z
 let p1:=((((Canvas.legal_prod (r:=r) (m:=m)).map y).app z).app srcb).app dstb
 let p2:=((((Canvas.legal_prod (r:=r) (m:=m)).map x).app p0).app srca).app p1
 let p3:=(Obj.legal_prod.map x).app p0
 let p4:=(Hom.legal_fst.map x).app p0
 let p5:=(Spell.legal_fst.map x).app p0
 let p6:=(Hom.legal_snd.map x).app p0
 let p7:=(Spell.legal_snd.map x).app p0
 let p8:=(Hom.legal_fst.map y).app z
 let p9:=(Spell.legal_fst.map y).app z
 let p10:=(Hom.legal_snd.map y).app z
 let p11:=(Spell.legal_snd.map y).app z
 let p12:=((((Hom.legal_comp.map p3).app p0).app y).app p8).app p6
 let p13:=((((((Spell.legal_comp.map p3).app p0).app y).app p6).app p8).app p9).app p7
 let p14:=(Obj.legal_prod.map x).app y
 let p16:=((((((Spell.legal_pair.map p3).app x).app y).app p4).app p12).app p5).app p13
 let p18:=(((((Pool.Paint.legal_requireIn (r:=r)).map (Obj.legal_wire.map p3)).app (Obj.legal_wire.map p14)).app (plot_val (plot_fst p2))).app (plot_val p16)).app (plot_val mapa)
 let p20:=(((((Pool.Paint.legal_requireIn (r:=r)).map (Obj.legal_wire.map p3)).app (Obj.legal_wire.map p0)).app (plot_val (plot_fst p2))).app (plot_val p7)).app (plot_val mapb)
 let p21:=(((Pool.Paint.legal_meet (r:=r)).map (Obj.legal_wire.map p3)).app p18).app p20
 let p22:=((((Hom.legal_comp.map p3).app p0).app z).app p10).app p6
 let p23:=((((((Spell.legal_comp.map p3).app p0).app z).app p6).app p10).app p11).app p7
 let p24:=(Obj.legal_prod.map x).app z
 let p26:=((((((Spell.legal_pair.map p3).app x).app z).app p4).app p22).app p5).app p23
 let p27:=((((Canvas.legal_prod (r:=r) (m:=m)).map x).app z).app srca).app dstb
 let p28:=((((Pool.Paint.legal_map (r:=r)).map (Obj.legal_wire.map p3)).app (Obj.legal_wire.map p24)).app p21).app (plot_val p26)
 let p29:=(((Pool.Paint.legal_join (r:=r)).map (Obj.legal_wire.map p24)).app p28).app (plot_val (plot_snd p27))
 exact ⟨srca,dstb,p29⟩
set_option maxHeartbeats 3200000 in
theorem legal_comp:Legal (@comp z m r):=by
 refine lF fun _ x0 hx=>pF fun _ q1 y0 hy=>pF fun _ q2 z0 hz=>pF fun _ q3 f0 hf=>pF fun _ q4 g0 hg=>pF fun _ q5 b0 hb=>pF fun P q6 a0 ha=>?_
 have x:=((((((hx.reindex q1).reindex q2).reindex q3).reindex q4).reindex q5).reindex q6)
 have y:=(((((hy.reindex q2).reindex q3).reindex q4).reindex q5).reindex q6)
 have z:=((((hz.reindex q3).reindex q4).reindex q5).reindex q6)
 have b:=(hb.reindex q6)
 have a:=ha
 have f:=(((hf.reindex q4).reindex q5).reindex q6)
 have g:=((hg.reindex q5).reindex q6)
 exact compPlot87 x y z f g a b
set_option maxHeartbeats 600000 in
private theorem twinPlot87 {P:Probe} {X Y Z W:P→m.C.Obj}
 {F:∀i,HX.Hom (X i) (Y i)} {G:∀i,HX.Hom (Z i) (W i)}
 {A:∀i,Dress r (F i)} {B:∀i,Dress r (G i)}
 (x:Plot X) (y:Plot Y) (z:Plot Z) (w:Plot W) (f:Plot F) (g:Plot G) (a:Plot A) (b:Plot B):
 Plot (fun i=>(A i).twin (B i)):=by
 have srca:= ((((legal_src (r:=r) (m:=m)).map x).app y).app f).app a
 have dsta:= ((((legal_dst (r:=r) (m:=m)).map x).app y).app f).app a
 have mapa:= ((((legal_map (r:=r) (m:=m)).map x).app y).app f).app a
 have srcb:= ((((legal_src (r:=r) (m:=m)).map z).app w).app g).app b
 have dstb:= ((((legal_dst (r:=r) (m:=m)).map z).app w).app g).app b
 have mapb:= ((((legal_map (r:=r) (m:=m)).map z).app w).app g).app b
 let p0:=((((Canvas.legal_prod (r:=r) (m:=m)).map x).app z).app srca).app srcb
 let p1:=((((Canvas.legal_prod (r:=r) (m:=m)).map y).app w).app dsta).app dstb
 let p2:=(Obj.legal_prod.map x).app z
 let p3:=(Hom.legal_fst.map x).app z
 let p4:=(Spell.legal_fst.map x).app z
 let p5:=(Hom.legal_snd.map x).app z
 let p6:=(Spell.legal_snd.map x).app z
 let p7:=(Obj.legal_prod.map y).app w
 let p8:=(Hom.legal_fst.map y).app w
 let p9:=(Spell.legal_fst.map y).app w
 let p10:=(Hom.legal_snd.map y).app w
 let p11:=(Spell.legal_snd.map y).app w
 let p12:=(Obj.legal_prod.map p2).app p7
 let p13:=(Hom.legal_fst.map p2).app p7
 let p14:=(Spell.legal_fst.map p2).app p7
 let p15:=(Hom.legal_snd.map p2).app p7
 let p16:=(Spell.legal_snd.map p2).app p7
 let p17:=((((Hom.legal_comp.map p12).app p2).app x).app p3).app p13
 let p18:=((((((Spell.legal_comp.map p12).app p2).app x).app p13).app p3).app p4).app p14
 let p19:=((((Hom.legal_comp.map p12).app p7).app y).app p8).app p15
 let p20:=((((((Spell.legal_comp.map p12).app p7).app y).app p15).app p8).app p9).app p16
 let p21:=(Obj.legal_prod.map x).app y
 let p22:=((((Hom.legal_pair.map p12).app x).app y).app p17).app p19
 let p23:=((((((Spell.legal_pair.map p12).app x).app y).app p17).app p19).app p18).app p20
 let p24:=((((Hom.legal_comp.map p12).app p2).app z).app p5).app p13
 let p25:=((((((Spell.legal_comp.map p12).app p2).app z).app p13).app p5).app p6).app p14
 let p26:=((((Hom.legal_comp.map p12).app p7).app w).app p10).app p15
 let p27:=((((((Spell.legal_comp.map p12).app p7).app w).app p15).app p10).app p11).app p16
 let p28:=(Obj.legal_prod.map z).app w
 let p29:=((((Hom.legal_pair.map p12).app z).app w).app p24).app p26
 let p30:=((((((Spell.legal_pair.map p12).app z).app w).app p24).app p26).app p25).app p27
 let p31:=(Obj.legal_prod.map p21).app p28
 let p33:=((((((Spell.legal_pair.map p12).app p21).app p28).app p22).app p29).app p23).app p30
 let p37:=((((Pool.Paint.legal_prod (r:=r)).map (Obj.legal_wire.map p21)).app (Obj.legal_wire.map p28)).app (plot_val mapa)).app (plot_val mapb)
 let p38:=((((Canvas.legal_prod (r:=r) (m:=m)).map p2).app p7).app p0).app p1
 let p39:=(((((Pool.Paint.legal_requireIn (r:=r)).map (Obj.legal_wire.map p12)).app (Obj.legal_wire.map p31)).app (plot_val (plot_fst p38))).app (plot_val p33)).app p37
 exact ⟨p0,p1,p39⟩
private theorem shiftPlot87 {P:Probe} {X Y:P→m.C.Obj}
 {F G:∀i,HX.Hom (X i) (Y i)} {A:∀i,Dress r (F i)} {e:∀i,F i=G i} (h:Plot A):
 Plot (fun i=>(A i).move (e i)):=h
set_option maxHeartbeats 3200000 in
theorem legal_twin:Legal (@twin z m r):=by
 refine lF fun _ x0 hx=>pF fun _ q1 y0 hy=>pF fun _ q2 z0 hz=>pF fun _ q3 w0 hw=>pF fun _ q4 f0 hf=>pF fun _ q5 g0 hg=>pF fun _ q6 a0 ha=>pF fun P q7 b0 hb=>?_
 have x:=(((((((hx.reindex q1).reindex q2).reindex q3).reindex q4).reindex q5).reindex q6).reindex q7)
 have y:=((((((hy.reindex q2).reindex q3).reindex q4).reindex q5).reindex q6).reindex q7)
 have z:=(((((hz.reindex q3).reindex q4).reindex q5).reindex q6).reindex q7)
 have w:=((((hw.reindex q4).reindex q5).reindex q6).reindex q7)
 have a:=(ha.reindex q7)
 have b:=hb
 have f:=(((hf.reindex q5).reindex q6).reindex q7)
 have g:=((hg.reindex q6).reindex q7)
 exact twinPlot87 x y z w f g a b
set_option maxHeartbeats 3200000 in
theorem legal_copair:Legal (@copair z m r):=by
 refine lF fun _ x0 hx=>pF fun _ q1 y0 hy=>pF fun _ q2 z0 hz=>pF fun _ q3 f0 hf=>pF fun _ q4 g0 hg=>pF fun _ q5 a0 ha=>pF fun P q6 b0 hb=>?_
 have x:=((((((hx.reindex q1).reindex q2).reindex q3).reindex q4).reindex q5).reindex q6)
 have y:=(((((hy.reindex q2).reindex q3).reindex q4).reindex q5).reindex q6)
 have z:=((((hz.reindex q3).reindex q4).reindex q5).reindex q6)
 have f:=(((hf.reindex q4).reindex q5).reindex q6)
 have g:=((hg.reindex q5).reindex q6)
 have a:=(ha.reindex q6)
 have b:=hb
 have p0:=(Obj.legal_prod.map y).app y
 have p1:=(Hom.legal_fst.map y).app y
 have p2:=(Spell.legal_fst.map y).app y
 have p3:=(Hom.legal_snd.map y).app y
 have p4:=(Spell.legal_snd.map y).app y
 have p5:=((((((((legal_twin (m:=m) (r:=r)).map x).app y).app z).app y).app f).app g).app a).app b
 have p6:=(((((Hom.legal_prod.map x).app y).app z).app y).app f).app g
 have p7:=(((Hom.legal_add.map p0).app y).app p1).app p3
 have p8:=(((((Spell.legal_add.map p0).app y).app p1).app p3).app p2).app p4
 have p9:=((((Canvas.legal_prod (r:=r) (m:=m)).map y).app y).app a.2.1).app b.2.1
 have p10:=((((((legal_spell (m:=m) (r:=r)).map p0).app y).app p7).app p9).app a.2.1).app p8
 have p11:=(Obj.legal_prod.map x).app z
 have p12:=(((((((legal_comp (m:=m) (r:=r)).map p11).app p0).app y).app p6).app p7).app p10).app p5
 unfold copair
 apply shiftPlot87
 exact p12
set_option maxHeartbeats 3200000 in
theorem legal_neg:Legal (@neg z m r):=by
 refine lF fun _ x0 hx=>pF fun _ q1 y0 hy=>pF fun _ q2 f0 hf=>pF fun P q3 a0 ha=>?_
 have x:=(((hx.reindex q1).reindex q2).reindex q3)
 have y:=((hy.reindex q2).reindex q3)
 have f:=(hf.reindex q3)
 have a:=ha
 have p0:=Hom.legal_id.map y
 have p1:=((Hom.legal_neg.map y).app y).app p0
 have p2:=Spell.legal_id.map y
 have p3:=(((Spell.legal_neg.map y).app y).app p0).app p2
 have p4:=((((((legal_spell (m:=m) (r:=r)).map y).app y).app p1).app a.2.1).app a.2.1).app p3
 have p5:=(((((((legal_comp (m:=m) (r:=r)).map x).app y).app y).app f).app p1).app p4).app a
 unfold neg
 apply shiftPlot87
 exact p5
set_option maxHeartbeats 3200000 in
theorem legal_inverse:Legal (@inverse z m r):=by
 refine lF fun _ x0 hx=>pF fun _ q1 y0 hy=>pF fun _ q2 f0 hf=>pF fun _ q3 a0 ha=>pF fun P q4 e0 he=>?_
 have x:=((((hx.reindex q1).reindex q2).reindex q3).reindex q4)
 have y:=(((hy.reindex q2).reindex q3).reindex q4)
 have a:=(ha.reindex q4)
 have p0:=(Obj.legal_prod.map y).app x
 have p1:=(Hom.legal_fst.map y).app x
 have p2:=(Spell.legal_fst.map y).app x
 have p3:=(Hom.legal_snd.map y).app x
 have p4:=(Spell.legal_snd.map y).app x
 have p5:=(Obj.legal_prod.map x).app y
 have p7:=((((((Spell.legal_pair.map p0).app x).app y).app p3).app p1).app p4).app p2
 have p9:=((((Canvas.legal_prod (r:=r) (m:=m)).map y).app x).app a.2.1).app a.1
 have p10:=(((((Pool.Paint.legal_requireIn (r:=r)).map (Obj.legal_wire.map p0)).app (Obj.legal_wire.map p5)).app (plot_val (plot_fst p9))).app (plot_val p7)).app (plot_val a.2.2)
 exact ⟨a.2.1,a.1,p10⟩
variable {I:NSA.Obj.{0}} [z.G.Small I]
set_option maxHeartbeats 3200000 in
def block {g:I →(HX.Hom (X) (Y))} (a:∀ i,Dress r (g i))
   (hg:Legal g:=by solve_by_elim [lC,lB,lM,pA]) (ha:Legal a:=by solve_by_elim [lC,lB,lM,pA]):
   Dress r (Hom.block (A:=fun _=>X) (B:=fun _=>Y) g):=
 let c:=Canvas.pi (A:=fun _=>X) (fun i=>(a i).src) (legalK X) (lF fun _ _ j=>(ha.map j).1)
 let d:=Canvas.pi (A:=fun _=>Y) (fun i=>(a i).dst) (legalK Y) (lF fun _ _ j=>(ha.map j).2.1)
 let l:=Spell.fst (X.pow I) (Y.pow I)
 let rt:=Spell.snd (X.pow I) (Y.pow I)
 let V:=(X.pow I).prod (Y.pow I)
 let A (i:I):=X.prod Y
 let e (i:I):=Hom.eval (fun _=>X) i
 let t (i:I):=Hom.eval (fun _=>Y) i
 let h (i:I):=(e i).comp (Hom.fst (X.pow I) (Y.pow I))
 let k (i:I):=(t i).comp (Hom.snd (X.pow I) (Y.pow I))
 let f (i:I):=(h i).pair (k i)
 let v (i:I):Spell (f i):=((Spell.eval (fun _=>X) i).comp l).pair ((Spell.eval (fun _=>Y) i).comp rt)
 have le:Legal e:=((Hom.legal_eval.app (lC I)).app (lC (inferInstance:z.G.Small I))).app (legalK X)
 have lt:Legal t:=((Hom.legal_eval.app (lC I)).app (lC (inferInstance:z.G.Small I))).app (legalK Y)
 have lh:Legal h:=lF fun P _ j=>((((Hom.legal_comp.map (lC V P)).app (lC (X.pow I) P)).app (lC X P)).app (le.map j)).app (lC (Hom.fst (X.pow I) (Y.pow I)) P)
 have lk:Legal k:=lF fun P _ j=>((((Hom.legal_comp.map (lC V P)).app (lC (Y.pow I) P)).app (lC Y P)).app (lt.map j)).app (lC (Hom.snd (X.pow I) (Y.pow I)) P)
 have lf:Legal f:=lF fun P _ j=>((((Hom.legal_pair.map (lC V P)).app (lC X P)).app (lC Y P)).app (lh.map j)).app (lk.map j)
 have lv:Legal v:=by
   refine lF fun P _ j=>?_
   have b:=((Spell.legal_eval.app (lC I)).app (lC (inferInstance:z.G.Small I))).app (legalK X)
   have w:=((Spell.legal_eval.app (lC I)).app (lC (inferInstance:z.G.Small I))).app (legalK Y)
   have r1:=((((((Spell.legal_comp.map (lC V P)).app (lC (X.pow I) P)).app (lC X P)).app
     (lC (Hom.fst (X.pow I) (Y.pow I)) P)).app (le.map j)).app (b.map j)).app (lC l P)
   have r2:=((((((Spell.legal_comp.map (lC V P)).app (lC (Y.pow I) P)).app (lC Y P)).app
     (lC (Hom.snd (X.pow I) (Y.pow I)) P)).app (lt.map j)).app (w.map j)).app (lC rt P)
   exact ((((((Spell.legal_pair.map (lC V P)).app (lC X P)).app (lC Y P)).app (lh.map j)).app (lk.map j)).app r1).app r2
 let p:=Spell.pi v (legalK (X.prod Y)) lv
 have lg:Legal (fun i=>(g i).graph):=lF fun P _ j=>((Hom.legal_graph.map (lC X P)).app (lC Y P)).app (hg.map j)
 let u:=Shade.pi (A:=A) (T:=fun i=>(g i).graph) (fun i=>(a i).map) (legalK (X.prod Y)) lg (lF fun _ _ j=>(ha.map j).2.2)
 ⟨c,d,(u.preimage p (c.prod d).1).move (by
   apply HX.Obj.Sub.ext;intro
   have eq {x y:(Y.pow I).El ⊤}:x=y ↔ ∀ i,x.eval i=y.eval i:=
     ⟨fun a _=>a ▸ rfl,fun a=>HX.Obj.El.pi_ext a⟩
   erw [Hom.mem_preimage,HX.Obj.Sub.mem_pi (legalK (X.prod Y)) lg,Hom.mem_graph,eq]
   simp [Hom.eval_pi (legalK (X.prod Y)) lf,Hom.eval_block (legalK X) (legalK Y) hg,f,h,k,e,t])⟩
def copi {g:I →(HX.Hom (X) (Y))} (d:Canvas r Y) (a:∀ i,Dress r (g i))
   (hg:Legal g:=by solve_by_elim [lC,lB,lM,pA]) (ha:Legal a:=by solve_by_elim [lC,lB,lM,pA]):
   Dress r (Hom.copi (A:=fun _=>X) g):=
 (spell (d.pow I) d (Spell.codiag I Y)).comp (block a hg ha)
set_option maxHeartbeats 3200000 in
theorem legal_block:Legal (@block z m r):=by
 refine lF fun _ x0 hx=>pF fun _ q1 y0 hy=>pF fun _ q2 ii0 hii=>pF fun _ q3 ss0 hss=>pF fun _ q4 g0 hg=>pF fun _ q5 a0 ha=>pF fun _ q6 lg0 hlg=>pF fun P q7 la0 hla=>?_
 have x:=(((((((hx.reindex q1).reindex q2).reindex q3).reindex q4).reindex q5).reindex q6).reindex q7)
 let x_:=(fun i:P=>x0 (q1 (q2 (q3 (q4 (q5 (q6 (q7 i))))))))
 have y:=((((((hy.reindex q2).reindex q3).reindex q4).reindex q5).reindex q6).reindex q7)
 let y_:=(fun i:P=>y0 (q2 (q3 (q4 (q5 (q6 (q7 i)))))))
 have ii:=(((((hii.reindex q3).reindex q4).reindex q5).reindex q6).reindex q7)
 let ii_:=(fun i:P=>ii0 (q3 (q4 (q5 (q6 (q7 i))))))
 have ss:=((((hss.reindex q4).reindex q5).reindex q6).reindex q7)
 let ss_:=(fun i:P=>ss0 (q4 (q5 (q6 (q7 i)))))
 have g:=(((hg.reindex q5).reindex q6).reindex q7)
 let g_:=(fun i:P=>g0 (q5 (q6 (q7 i))))
 have a:=((ha.reindex q6).reindex q7)
 let a_:=(fun i:P=>a0 (q6 (q7 i)))
 letI : ∀ i,z.G.Small (ii_ i):=ss_
 let X i:=(x_ i).pow (ii_ i)
 let Y i:=(y_ i).pow (ii_ i)
 let V i:=(X i).prod (Y i)
 let W i:=(x_ i).prod (y_ i)
 have ax:Plot (fun i (_:ii_ i)=>x_ i):=pF fun _ q _ _=>x.reindex q
 have ay:Plot (fun i (_:ii_ i)=>y_ i):=pF fun _ q _ _=>y.reindex q
 have hx:Plot X:=((Obj.legal_pow.map x).app ii).app ss
 have hy:Plot Y:=((Obj.legal_pow.map y).app ii).app ss
 have hv:Plot V:=(Obj.legal_prod.map hx).app hy
 have hw:Plot W:=(Obj.legal_prod.map x).app y
 have hw':Plot (fun i (_:ii_ i)=>W i):=pF fun _ q _ _=>hw.reindex q
 have u:Plot (fun i j=>(a_ i j).src):=pF fun _ q _ h=>((a.reindex q).app h).1
 have v:Plot (fun i j=>(a_ i j).dst):=pF fun _ q _ h=>((a.reindex q).app h).2.1
 have t:Plot (fun i j=>(a_ i j).map):=pF fun _ q _ h=>((a.reindex q).app h).2.2
 have c:=((Canvas.legal_pi (m:=m) (r:=r)).map ii).app ss
 have cx:=(((c.app ax).app u).app (plot_proof ax.legal)).app (plot_proof u.legal)
 have cy:=(((c.app ay).app v).app (plot_proof ay.legal)).app (plot_proof v.legal)
 have cv:=((((Canvas.legal_prod (m:=m) (r:=r)).map hx).app hy).app cx).app cy
 have gr:Plot (fun i j=>(g_ i j).graph):=pF fun _ q _ h=>((Hom.legal_graph.map (x.reindex q)).app (y.reindex q)).app ((g.reindex q).app h)
 have hu:=((((((((Shade.legal_pi (m:=m) (r:=r)).map ii).app ss).app hw').app gr).app t).app
   (plot_proof hw'.legal)).app (plot_proof gr.legal)).app (plot_proof t.legal)
 let e (i:P) (j:ii_ i):=Hom.eval (fun _=>x_ i) j
 let k (i:P) (j:ii_ i):=Hom.eval (fun _=>y_ i) j
 let F (i:P) (j:ii_ i):=((e i j).comp (Hom.fst (X i) (Y i))).pair ((k i j).comp (Hom.snd (X i) (Y i)))
 let S (i:P) (j:ii_ i):Spell (F i j):=((Spell.eval (fun _=>x_ i) j).comp (Spell.fst (X i) (Y i))).pair
   ((Spell.eval (fun _=>y_ i) j).comp (Spell.snd (X i) (Y i)))
 have ex:Plot e:=((Hom.legal_eval.map ii).app ss).app ax
 have ey:Plot k:=((Hom.legal_eval.map ii).app ss).app ay
 have l:=(Hom.legal_fst.map hx).app hy
 have j:=(Hom.legal_snd.map hx).app hy
 have dx:=(((Hom.legal_comp.map hv).app hx).app x)
 have dy:=(((Hom.legal_comp.map hv).app hy).app y)
 have hr:=((Hom.legal_pair.map hv).app x).app y
 have f:Plot F:=by
   refine pF fun _ q _ a=>?_
   have b:=((dx.reindex q).app ((ex.reindex q).app a)).app (l.reindex q)
   have c:=((dy.reindex q).app ((ey.reindex q).app a)).app (j.reindex q)
   exact ((hr.reindex q).app b).app c
 have sd:Plot S:=by
   have h:=((Spell.legal_eval.map ii).app ss).app ax
   have w:=((Spell.legal_eval.map ii).app ss).app ay
   have sl:=(Spell.legal_fst.map hx).app hy
   have sr:=(Spell.legal_snd.map hx).app hy
   have el:=(((Spell.legal_comp.map hv).app hx).app x).app l
   have er:=(((Spell.legal_comp.map hv).app hy).app y).app j
   have ep:=((Spell.legal_pair.map hv).app x).app y
   refine pF fun _ q _ a=>?_
   have r1:=(ex.reindex q).app a
   have r2:=(ey.reindex q).app a
   have b:=((dx.reindex q).app r1).app (l.reindex q)
   have c:=((dy.reindex q).app r2).app (j.reindex q)
   have i:=(((el.reindex q).app r1).app ((h.reindex q).app a)).app (sl.reindex q)
   have k:=(((er.reindex q).app r2).app ((w.reindex q).app a)).app (sr.reindex q)
   exact ((((ep.reindex q).app b).app c).app i).app k
 have sp:=(((((((Spell.legal_pi.map ii).app hv).app hw').app ss).app f).app sd).app
   (plot_proof hw'.legal)).app (plot_proof sd.legal)
 have w:=(Obj.legal_wire.map (((Obj.legal_pi.map ii).app ss).app hw'))
 exact ⟨cx,cy,(((((Pool.Paint.legal_requireIn (r:=r)).map (Obj.legal_wire.map hv)).app w).app
   (plot_val (plot_fst cv))).app (plot_val sp)).app (plot_val hu)⟩
set_option maxHeartbeats 3200000 in
theorem legal_copi:Legal (@copi z m r):=by
 refine lF fun _ x0 hx=>pF fun _ q1 y0 hy=>pF fun _ q2 ii0 hii=>pF fun _ q3 ss0 hss=>pF fun _ q4 g0 hg=>pF fun _ q5 d0 hd=>pF fun _ q6 a0 ha=>pF fun _ q7 lg0 hlg=>pF fun P q8 la0 hla=>?_
 have x:=((((((((hx.reindex q1).reindex q2).reindex q3).reindex q4).reindex q5).reindex q6).reindex q7).reindex q8)
 let x_:=(fun i:P=>x0 (q1 (q2 (q3 (q4 (q5 (q6 (q7 (q8 i)))))))))
 have y:=(((((((hy.reindex q2).reindex q3).reindex q4).reindex q5).reindex q6).reindex q7).reindex q8)
 let y_:=(fun i:P=>y0 (q2 (q3 (q4 (q5 (q6 (q7 (q8 i))))))))
 have ii:=((((((hii.reindex q3).reindex q4).reindex q5).reindex q6).reindex q7).reindex q8)
 let ii_:=(fun i:P=>ii0 (q3 (q4 (q5 (q6 (q7 (q8 i)))))))
 have ss:=(((((hss.reindex q4).reindex q5).reindex q6).reindex q7).reindex q8)
 have g:=((((hg.reindex q5).reindex q6).reindex q7).reindex q8)
 have d:=(((hd.reindex q6).reindex q7).reindex q8)
 have a:=((ha.reindex q7).reindex q8)
 have lg:=(hlg.reindex q8)
 have la:=hla
 have hx:=((Obj.legal_pow.map x).app ii).app ss
 have hy:=((Obj.legal_pow.map y).app ii).app ss
 have u:=((Hom.legal_codiag.map ii).app ss).app y
 have v:=((Spell.legal_codiag.map ii).app ss).app y
 have c:=(((Canvas.legal_pow (m:=m) (r:=r)).map y).app d).app ii
 have h:=((((((legal_spell (m:=m) (r:=r)).map hy).app y).app u).app (c.app ss)).app d).app v
 have ax:Plot (fun i (_:ii_ i)=>x_ i):=pF fun _ q _ _=>x.reindex q
 have ay:Plot (fun i (_:ii_ i)=>y_ i):=pF fun _ q _ _=>y.reindex q
 have f:=((((Hom.legal_block.map ii).app ss).app ax).app ay).app g
 have b:=((((((((legal_block (m:=m) (r:=r)).map x).app y).app ii).app ss).app g).app a).app lg).app la
 exact (((((((legal_comp (m:=m) (r:=r)).map hx).app hy).app y).app f).app u).app h).app b
end Dress
end EllipticRank.Desk
namespace RankCircuits.Bisque
open Square Igneous NSA Growth ScaleSeq HX HX.Obj Archive Tally
variable {z:Archive}
open Igneous.Radio Ramp
open scoped Rack
open scoped Bench Kilnbits
namespace Needle.Cast
variable [z.Ukulele][z.Paver][z.PaverOK]
variable {n:Needle z} (p:n.Cast)
private lemma twin87:Legal twin:=by unfold twin;exact legal_ieval_const _
private lemma rot87:Legal rot:=by unfold rot;exact legal_ieval_const _
private lemma turn87:Legal (fun j=>rot (twin j)):=lF fun _ _ t=>rot87.map (twin87.map t)
private theorem paired {G:Scale}{a b:Pipe →G.R}
   (h: ∀ j,a j+a (twin j) ≤ b (rot j)+b (rot (twin j)))
   (l:Legal a:=by solve_by_elim [lC,lB,lM,pA]) (m:Legal b:=by solve_by_elim [lC,lB,lM,pA]):
   ravg a≤ ravg b:=by
 suffices ravg a+(ravg fun j=>a (twin j)) ≤
     (ravg fun j=>b (rot j))+(ravg fun j=>b (rot (twin j))) by
   rw [ravg_reindex twin twin87 twin_bij l,
     ravg_reindex rot rot87 rot_bij m,
     ravg_reindex (fun j=>rot (twin j)) turn87 (rot_bij.comp twin_bij) m] at this
   linarith only [this]
 have x:Legal (fun j=>a (twin j)):=lF fun _ _ t=>l.map (twin87.map t)
 have y:Legal (fun j=>b (rot j)):=lF fun _ _ t=>m.map (rot87.map t)
 have z:Legal (fun j=>b (rot (twin j))):=lF fun _ _ t=>m.map (turn87.map t)
 rw [←ravg_add l x,←ravg_add y z]
 exact ravg_mono (lF fun _ _ t=>(Scale.legal_add.map (l.map t)).app (x.map t))
   (lF fun _ _ t=>(Scale.legal_add.map (y.map t)).app (z.map t)) h
variable (c:Coat z.E) (f:z.rawDeck.End)
def flux (r):=ravg fun j=>(p.blob c r j).selfLeak f
private theorem legalLeak87 (r):Legal (fun j=>(p.blob c r j).selfLeak f):=
 lF fun P _ t=>(Flag.legal_selfLeak.map ((((p.legal.app (lC c)).app (lC r)).map t))).app (lC f P)
theorem legal_flux:Legal (p.flux c f):=by
 refine lF fun P r t=>?_
 have d:Plot (fun i j=>(p.blob c (r i) j).selfLeak f):=pF fun I q _ a=>
   (Flag.legal_selfLeak.map ((((p.legal.app (lC c)).map (t.reindex q))).app a)).app (lC f I)
 exact (((((legal_ravg (g:=z.main.G)).map (lC Pipe P)).app (lC (inferInstance:Testable Pipe) P)).app
   (lC (inferInstance:HFinite Pipe) P)).app (lC (inferInstance:Nonempty Pipe) P)).app d
theorem fee (u:Chip z.E) (s:z.pins f) (X:z.rawDeck.Flag):
   (X+(n.dot u).val.val).selfLeak f≤X.selfLeak f:=by
 have e:(n.dot u).val.val.selfLeak f=0:=
   ((n.dot u).val.box.integral.free f).mpr (fun t=>(n.dot u).property t f s)
 exact (Flag.leak_add_add ..).trans (add_le_of_nonpos_right e.le)
theorem feed (i) (s:z.pins f):
   p.flux c f (jobRow i full) ≤ p.flux c f (row (hval i) 0):=by
 unfold flux
 refine ravg_mono (p.legalLeak87 c f _) (p.legalLeak87 c f _) ?_
 intro
 rw [rise];exact fee _ _ s _
theorem fork (i k) (l:k < full):
   p.flux c f (jobRow i k) ≤ p.flux c f (jobRow i (k+1)):=by
 unfold flux
 refine paired ?_ (p.legalLeak87 c f _) (p.legalLeak87 c f _)
 intro j
 obtain ⟨left,right,h⟩:=twins j
 rw [p.step c i k l,p.step c i k l,left,right]
 have e:=(p.band c (jobRow i (k+1)) (below j)).low.integral.halve_loss
   (p.band c (jobRow i (k+1)) (above j)).low.integral f
 rcases h with ⟨a,b,r,t⟩|⟨a,b,r,t⟩ <;> rw [a,b,r,t]
 · exact e
 · linarith only [e]
theorem clean (s:z.pins f) (r):p.flux c f r≤0:=by
 have gg:gS≤z.main.G:=VF.gS_G z
 have h:Legal (fun u=>(height u:fixed ℝ)):=by
   refine lF fun P _ t=>?_
   have a:=val87.map (legal_ifst.map t)
   have b:=val87.map (legal_isnd.map t)
   exact Lift.plot_map (fun x:ℕ=>(x:ℝ)) (Lift.plot_map₂ (·+·)
     (Lift.plot_map₂ (·*·) a (lC (full+1) P)) (Lift.plot_map₂ (·-·) (lC full P) b))
 refine rankDescent (p:=fun _=>True) (r:=fun u=>(height u:(Hf ℝ))) (legalK True)
   h (fun u _=>(height_short u).mono gg) (p.legal_flux c f) ?_ r trivial
 intro u _ bad
 rcases classify u with b | ⟨i,rfl|⟨k,l,rfl⟩⟩
 · refine False.elim (bad.not_ge ?_)
   unfold flux
   rw [←ravg_const (I:=Pipe) (0:z.main.G.R)]
   refine ravg_mono (p.legalLeak87 c f _) (legalK _) ?_
   intro j
   rw [(p.band c u j).blank b]
   apply le_of_eq
   apply Flag.leak_eq_zero
   intro t
   rw [Flag.cut_zero];split
   · exact le_top
   · simp
 · exact ⟨_,trivial,lower_step gg (before i),p.feed c f i s⟩
 · exact ⟨_,trivial,lower_step gg (ascend i k l),p.fork c f i k l⟩
theorem clean_pipe (s:z.pins f) (r j):
   (p.blob c r j).selfLeak f=0:=by
 apply le_antisymm _ (Flag.leak_nonneg ..)
 by_contra! h
 apply (p.clean c f s r).not_gt
 rw [← ravg_const (I:=Pipe) (0:z.main.G.R)]
 have:=Bench.pipe_small z
 exact ravg_lt (legalK _) (p.legalLeak87 c f _) (fun _=>Flag.leak_nonneg ..) ⟨j,h⟩
def bud (r:StageRow) (j:Pipe):Pebble z:=
 ⟨(p.band c r j).dust,fun t f s =>
   ((p.band c r j).low.integral.free f).mp (p.clean_pipe c f s r j) t⟩
theorem legal_bud:Legal p.bud:=by
 refine lF fun _ _ x=>pF fun _ r _ y=>pF fun _ t _ q=>?_
 exact ((p.legal.map ((x.reindex r).reindex t)).app (y.reindex t)).app q
def last:=row breaths 0
def lip:=socket 0
def lump (v:Ink z.E):=
 p.blob (ifst v) last lip+(n.dot (isnd v)).val.val
theorem legal_lump:Legal p.lump:=by
 refine lF fun P _ v=>?_
 have x:=((p.legal.map (legal_ifst.map v)).app (lC last P)).app (lC lip P)
 exact ((Flag.legal_add.map (lC z.rawDeck P)).app x).app (plot_val (plot_val (n.legal_dot.map (legal_isnd.map v))))
theorem lump_band (v):Banded (count last+1) (p.lump v):=
 (p.band _ last lip).add (count_le _) (n.box_dot _)
theorem lump_clean (v) (s:z.pins f):(p.lump v).selfLeak f=0:=
 le_antisymm ((fee f _ s _).trans (p.clean_pipe _ f s ..).le) (Flag.leak_nonneg ..)
def fleck (v:Ink z.E):Pebble z:=
 ⟨(p.lump_band v).dust,fun t f s =>
   ((p.lump_band v).low.integral.free f).mp (p.lump_clean f v s) t⟩
theorem legal_fleck:Legal p.fleck:=lF fun _ _ a=>p.legal_lump.map a
end Needle.Cast
end RankCircuits.Bisque
end OAI.NumberTheory
end
end
