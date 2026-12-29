import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D024
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA
open ShelfModel Transfer Transfer.Prog
universe u v
variable {j b : Stage} {p : Prop} {G : Type u} {A : G → Type v} {I : Obj.{v}} {e : Prog.Env G}
variable {s : Sample → G} {y : ∀ i, A (s i)} {x : I} {f : ∀ t, A t}
private abbrev zm := @models_empty j
private abbrev zp := @models_push j G A I e x s y
private abbrev zt := @rep_readType j G A e s
private abbrev zr {h : Fits G A f e I} := @rep_read j G A f e I h s
private abbrev zf := @Prog.fits j G A f e I s
private abbrev zd (w : I) (a : Sample → Type v) := @discharge j b p I w a
private abbrev zx (w : I) (a : Type v) := @dischargeFixed j b p I w a
private abbrev zb := doneBase j p
private abbrev zc := doneClose b p
private abbrev zs {C : Type u} := @rep_std j C
private abbrev zi {C : Sample → Type v} {w : ∀ i, C i} := @Rep.reidx j I C x w
private abbrev zu (F : G → Type v) {J : Obj.{v}} := Prog.push G F J
end
section
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostEq → peg
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open Tally
set_option synthInstance.maxSize 2048 in
instance {G:Scale} {n:HitSide} {L H:Slot} {S:HFinset hPrimes} [G.Light S]
  {l r:(fixed ℝ)}:G.Light (n.inside L H S l r):=
 Scale.light_of_subset (t:= S) fun _ h => (HitSide.mem_inside.mp h).1
-- The endpoint proof and dimension legality follow B021 StencilMass and StencilProduct
open HMeasure NSA.Transfer
namespace HitSide
open ShelfModel in
set_option maxHeartbeats 850000 in
private theorem edge44 (n:HitSide) (L H:Slot) (k:Bool):IsInternal (fun p:HPrime=>if k then (n.tile L H p).a else (n.tile L H p).b):=by
 let s:=n.wide L H
 let t:=n.nar L H
 obtain ⟨j,U,V,a,b⟩:=pair_rep_hy s t
 let z (p:Nat.Primes) (v:ℝ):=n.pick (p.val*v) (v/p.val)
 let x i p:=z p (V i).a
 let y i p:=z p (V i).b
 let Q i p:=(U i).a≤x i p∧x i p<y i p∧y i p≤(U i).b
 let g i p:=if Q i p then (if k then x i p else y i p) else if k then (U i).a else (U i).b
 have m:=rep_std j Nat.Primes
 obtain ⟨d,D⟩:=(rep_arr m (rep_std j ℝ)).exists_represented g
 refine ⟨d,funext fun p=>?_⟩
 obtain ⟨r,P,e⟩:=m.exists_rep p
 have E:=rep_ieval (m.reidx r) (rep_std _ ℝ) (D.reidx r) e
 have v:=Lift.rep_map Stamp.toBand (a.reidx r)
 have u:=Lift.rep_map Stamp.toBand (b.reidx r)
 have A:=Lift.rep_map Band.a v
 have B:=Lift.rep_map Band.b v
 have num:=phnat (α:=ℝ) (Lift.rep_map (fun p:Nat.Primes=>p.val) e)
 have send {c:Hy ℝ} {C:Sample→ℝ} (h:Rep r.stage c C):
     Rep r.stage (n.send p c) (fun i=>z (P i) (C i)):=by
   cases n
   · exact pm num h
   · exact pd h num
 have X:=send (Lift.rep_map Band.a u)
 have Y:=send (Lift.rep_map Band.b u)
 let l:=n.send p t.a
 let w:=n.send p t.b
 have q:Tr r.stage (s.a≤l∧l<w∧w≤ s.b) (fun i=>Q (r i) (P i)):=
   tr_and _ _ _ _ (ple A X) (tr_and _ _ _ _ (plt X Y) (ple Y B))
 rw [show n.tile L H p=s.trim l w by cases n<;>rfl]
 by_cases h:s.a≤l∧l<w∧w≤ s.b
 · have a:=(Slot.Cell.trim (s:=s) (l:=l) (r:=w) ⟨h.1,h.2.1.le,h.2.2⟩ h.2.1)
   rw [a.1,a.2]
   cases k
   · exact (Y.eq_iff E).mpr ((q.mp h).mono fun i d=>by simp only [g,if_pos d,Bool.false_eq_true,if_false,y])
   · exact (X.eq_iff E).mpr ((q.mp h).mono fun i d=>by simp only [g,if_pos d,if_true,x])
 rw [Slot.trim,dif_neg h]
 have o:=(tr_not _ _ q).mp h
 cases k
 · exact (B.eq_iff E).mpr (o.mono fun i d=>by simp only [g,if_neg d,Bool.false_eq_true,if_false])
 · exact (A.eq_iff E).mpr (o.mono fun i d=>by simp only [g,if_neg d,if_true])
private theorem legalDim44 (n:HitSide) (L H:Slot):Legal (n.dim L H):=by
 have V:Legal (fun p=>(n.high L H p).nu):=by
  cases n
  · have t:=(H.stencil_nu (show (0:Hy ℝ)≤0 from le_rfl)).legalF
    have h:Legal (fun p:HPrime=>H.nuOn H.a (lo.tile L H p).b-H.nuOn H.a (lo.tile L H p).a):=
     legalR₂ (· - ·) (legal_fun fun _ _ x=>t.map ((edge44 lo L H false).legal.map x))
      (legal_fun fun _ _ x=>t.map ((edge44 lo L H true).legal.map x))
    simpa only [lo_tile,Slot.nuOn_sub,fun p=>(lo.high_sub L H p).nuOn] using h
  exact legalK (X:=HPrime) H.nu
 have Y:Legal (n.dim L H):=by
  have u:n.dim L H=fun p:HPrime=>L.t*(n.high L H p).nu*p.log:=by
    funext p
    rw [dim,hitDim,(n.low_sub L H p).t]
  rw [u]
  exact legalR₂ (· * ·) (legalR₂ (· * ·) (legalK L.t) V)
    (legal_fun fun _ _ x=>Lift.plot_map Real.log (Lift.plot_map (fun i:ℕ=>(i:ℝ))
     (Lift.plot_map (fun p:Nat.Primes=>p.val) x)))
 exact Y
end HitSide
open ShelfModel in
set_option maxHeartbeats 920000 in
private theorem countSub44 {I:NSA.Obj} {S T:HFinset I} [SlimSupport (count S)]
   (q:T ⊆ S) {f:I→Hy ℝ} (h:Legal f) (p:∀i,0≤f i):
   0≤hsumOn T f ∧ hsumOn T f≤hsumOn S f:=by
 have : SlimSupport (count T):=thin_subset q
 have zero : 0≤hsumOn T f:=by
  simpa only [heval_zero] using heval_mono (count T) (legalK (0:Hy ℝ)) h p
 refine ⟨zero,?_⟩
 obtain ⟨a,d⟩:=h.on_supp (count S)
 have e:∀i∈S,a i=f i:=by rw [supp_count] at d;exact d
 have c:∀i∈supp (count T),a i=f i:=by rw [supp_count];exact fun i hi=>e i (q hi)
 unfold hsumOn
 rw [heval_eq_eval _ a c,heval_eq_eval _ a d]
 obtain ⟨j,X,b⟩:=exists_rep_hy I
 obtain ⟨r,A,ha⟩:=(rep_hFinset b).exists_rep T
 obtain ⟨w,B,hb⟩:=(rep_hFinset (b.reidx r)).exists_rep S
 obtain ⟨t,F,hf⟩:=(rep_arr ((b.reidx r).reidx w) (rep_std _ ℝ)).exists_rep a
 have g:=((b.reidx r).reidx w).reidx t
 have l:=(ha.reidx w).reidx t
 have m:=hb.reidx t
 have sub:=tr_all _ _ (fun i=>i∈T→i∈S) (fun i x=>x∈A (w (t i))→x∈B (t i)) g
  (fun _ v _ x=>tr_arrow _ _ _ _ (HFinset.rep_mem (g.reidx v) (l.reidx v) x)
    (HFinset.rep_mem (g.reidx v) (m.reidx v) x))
 have pos:=tr_all _ _ (fun i=>i∈S→0≤a i) (fun i x=>x∈B (t i)→0≤F i x) g
  (fun _ v _ x=>tr_arrow _ _ _ _ (HFinset.rep_mem (g.reidx v) (m.reidx v) x)
    (ple (pz _) (rep_ieval (g.reidx v) (rep_std _ ℝ) (hf.reidx v) x)))
 apply (ple (rep_eval g (rep_count g l) hf) (rep_eval g (rep_count g m) hf)).mpr
 refine ((sub.mp (fun _ z=>q z)).and (pos.mp (fun i hi=>by rw [e i hi];exact p i))).mono ?_
 intro i h
 rw [FMeasure.eval_count,FMeasure.eval_count]
 exact Finset.sum_le_sum_of_subset_of_nonneg (fun _=>h.1 _) (fun x hx _=>h.2 x hx)
theorem HitSide.Stencil.dim_bound {n:HitSide} {L H:Slot} {S T:HFinset hPrimes}
  [HMeasure.SlimSupport (HMeasure.count S)] (st:n.Stencil L H S) (sub:T ⊆ S) :
  (Grow 2 (hsumOn T (n.dim L H)) (hitVolume L H)):= by
 have l:=countSub44 sub (n.legalDim44 L H) (fun p=>(n.dim_pos L H p).le)
 have m:=st.dim_inside_bound (Slot.full _)
 rw [HitSide.inside_full] at m
 exact Grow.trans (Grow.of_abs_le ((abs_of_nonneg l.1).le.trans (l.2.trans (le_abs_self _)))) m
namespace Station.LensCross
variable {z:Station} {n:HitSide} {L H:Slot} {S:HFinset hPrimes}
variable (lc:z.LensCross n L H S)
include lc
theorem vol_regular:z.d.Mod (hitVolume L H) ∧ z.d.Mod (hitVolume L H)⁻¹:= by
 obtain ⟨l,h⟩:= lc.goodSlots
 unfold hitVolume
 rw [mul_inv]
 exact ⟨(Slot.nu35 l.1).mul (Slot.mu35 h.1),(Slot.miNu37 l).mul (Slot.miMu37 h)⟩
theorem err_regular:z.d.Mod (n.error L H) ∧ z.d.Mod (n.error L H)⁻¹:= by
 have e:= (n.error37 L H)
 have a:= (n.nar L H).ell_pos
 refine ⟨B35.down z.d.mod_one e.1.le ?_,B35.down lc.reads.2.2.2.2 (inv_pos.mpr e.1).le ?_⟩
 · simpa only [abs_of_pos e.1,abs_one] using lc.small.abs_lt.le
 · apply inv_anti₀ a
   exact (le_div_iff₀ (n.wide L H).ell_pos |>.mpr
    (mul_le_of_le_one_right a.le (n.wide L H).ell_lt.le)).trans e.2.1
omit lc in
private theorem scale44 {x y d:Hy ℝ} (v:peg z.G.v x y) (d0:0<d) (m:z.d.Mod d⁻¹):Grow 2 (x-y) d:=by
 have w:=OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much.abs_lt
  (Scale.Tiny.mul_mod (G:=z.G) (x:=x-y) v (m.mono z.dg35))
 rw [abs_mul,abs_inv,abs_one,← div_eq_mul_inv] at w
 exact Grow.of_abs_le ((div_lt_one (abs_pos.mpr d0.ne')).mp w).le
set_option maxHeartbeats 1400000 in
theorem sum_error [z.G.Light S] {T:HFinset hPrimes} [z.G.Light T] (sub:T ⊆ S)
  (f:HPrime → z.G.R) (t:HPrime → (fixed ℝ))
  (h:∀ p:HPrime,p ∈ T → (Grow 2 ((f p).val - t p) (n.dim L H p * n.error L H)))
  (lf:Legal f:= by solve_by_elim [legal_auto]) (lt:Legal t:= by solve_by_elim [legal_auto]) :
  (Grow 2 ((Scale.sumOn T f).val - hsumOn T t) (hitVolume L H * n.error L H)):= by
 have := z.G.count_slim S
 have := z.G.count_slim T
 obtain ⟨g,hg⟩:= lf.approxRes_on (HMeasure.count T)
 have a:(peg z.G.v (hsumOn T g) ((Scale.sumOn T f).val)):=
  reval_approx_on (f:=f) (g:=g) (HMeasure.count T) (legal_ieval_const g) hg
 have e:= lc.err_regular
 have err:0<n.error L H:=(n.error37 L H).1
 have c:=PlusBound.cone (2:Hy ℝ)
 have b:PlusBound 2 (hsumOn T g - hsumOn T t) (hsumOn T (n.dim L H) * n.error L H):= by
  have u:=legal_ieval_const g
  have v:=n.legalDim44 L H
  unfold hsumOn
  rw [←heval_sub _ u lt,mul_comm _ (n.error L H),←heval_mul _ _ v]
  have b1:Legal (fun p=>g p-t p):=legalR₂ (· - ·) u lt
  have b2:Legal (fun p=>n.error L H*n.dim L H p):=legalR₂ (· * ·) (legalK (n.error L H)) v
  rcases heval_cone_pair (count T) b1 b2 with ⟨r,q⟩|w
  · rw [r,q];exact c.zero
  obtain ⟨i,hi,j,hj,a,b,h1,h2,_,x,y⟩:=w
  rw [supp_count] at hi hj
  have one (p:HPrime) (hp:p∈T):PlusBound 2 (g p-t p) (n.error L H*n.dim L H p):=by
    rw [mul_comm]
    have pos:=mul_pos (n.dim_pos L H p) err
    have m:=scale44 (z:=z) (hg p (by rwa [supp_count])) pos (by rw [mul_inv];exact (lc.dim_mod (sub hp)).2.mul e.2)
    exact ⟨by simpa only [sub_add_sub_cancel] using m.add (h p hp),pos.le⟩
  rw [x,y]; exact c.add (c.scale h1 (one i hi)) (c.scale h2 (one j hj))
 have q:=scale44 (z:=z) (AlmostEq.symm a) (mul_pos (show 0<hitVolume L H from mul_pos L.nu_pos H.mu_pos) err)
  (by rw [mul_inv];exact lc.vol_regular.2.mul e.2)
 simpa only [sub_add_sub_cancel] using q.add (b.1.trans ((lc.toStencil.dim_bound sub).mul (Grow.refl _)))
end Station.LensCross
open NSA.Pin35 in
set_option maxHeartbeats 1800000 in
theorem monotone_lift {G:Scale} {f:(fixed ℝ) → G.R}
  (mono:Monotone f) (h:(Arr (fixed ℝ) (fixed ℝ))) (a:∀ x,(peg G.v (h x) ((f x).val))) :
  ∃ g:(fixed ℝ) → (fixed ℝ),IsInternal g ∧ Monotone g ∧ ∀ x,(peg G.v (g x) ((f x).val)):= by
 have bd:∀ x y,y ≤ x → h y ≤ h x + 1:= by
  intro x y e
  have u:=B35.seq (B35.left (g:=G) (s:=G) le_rfl (a y))
   (B35.seq (Scale.R.le_iff.mp (mono e)) (B35.right (g:=G) (s:=G) le_rfl (a x)))
  have b:|max (h y-h x) 0| < |(1:Hy ℝ)|:=OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much.abs_lt u
  rw [abs_of_nonneg (le_max_right ..),abs_one] at b
  exact sub_le_iff_le_add'.mp ((le_max_left ..).trans b.le)
 obtain ⟨ε,p,t⟩:= G.exists_tiny
 obtain ⟨g,m,e⟩:∃ g:(Arr (fixed ℝ) (fixed ℝ)),
   (∀ x y,x ≤ y → g x ≤ g y) ∧
   ∀ x,h x ≤ g x ∧ ∃ y ≤ x,g x - ε < h y:= by
  revert bd p
  refine (ask (ad (ad NSA.Pin35.start h) ε) _).use ?_
  rintro ⟨⟨_,h⟩,ε⟩ bd p
  have b (x):BddAbove (h '' Set.Iic x):= by
   use h x + 1
   rintro _ ⟨y,hy,rfl⟩
   exact bd x y hy
  refine ⟨fun x => sSup (h '' Set.Iic x),fun x y e =>
   csSup_le_csSup (b y) (Set.nonempty_Iic.image h)
    (Set.image_mono (Set.Iic_subset_Iic.mpr e)),?_⟩
  intro x
  refine ⟨le_csSup (b x) ⟨x,Set.mem_Iic.mpr le_rfl,rfl⟩,?_⟩
  obtain ⟨_,⟨y,hy,rfl⟩,u⟩:= exists_lt_of_lt_csSup (s:=h '' Set.Iic x)
   (Set.nonempty_Iic.image h) (sub_lt_self _ p)
  exact ⟨y,hy,u⟩
 refine ⟨g,isInternal_arr _,fun x y => m x y,?_⟩
 intro x
 obtain ⟨u,y,b,v⟩:= e x
 have l:=B35.seq (B35.left (g:=G) (s:=G) le_rfl (a y)) (Scale.R.le_iff.mp (mono b))
 have e':g x-h y≤ε:=by linarith only [v]
 exact B36.anti (B35.seq (B35.bound t e') l)
  (B35.seq (B35.right (g:=G) (s:=G) le_rfl (a x)) (B35.le u))
set_option synthInstance.maxSize 2048 in
def Slot.AsMass (s:Slot) (G:Scale) (F:(fixed ℝ) → (fixed ℝ)) (V E:(fixed ℝ)):=
 ∃ g,s.StencilMass g V E ∧ ∀ x,(peg G.v (g x) (F x))
theorem Slot.StencilMass.asMass {s:Slot} {F V E} (m:s.StencilMass F V E)
 (G:Scale):s.AsMass G F V E:= ⟨F,m,fun _ => AlmostEq.refl _⟩
open NSA.Pin35 NSA.Transfer NSA.Transfer.Prog
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 2000000 in
theorem Slot.AsMass.of_monotone {s:Slot} {G:Scale} {f:(fixed ℝ) → G.R} {V E:(fixed ℝ)}
  (v:0 < V) (mv:G.Mod V⁻¹) (e:0 < E) (me:G.Mod E⁻¹)
  (good:s.Good G) (vm:G.Mod V) (clip:∀ x,f (s.clip x) = f x)
  (mono:Monotone f)
  (density:∀ x y,s.Cell x y →
    (Grow 2 ((f y).val - (f x).val) (V * (s.muOn x y / s.mu))))
  (lf:Legal f:= by solve_by_elim [legal_auto]) :
  s.AsMass G (fun x => (f x).val) V E:= by
 have choose:∀ x:(fixed ℝ),∃ i:MeshIndex,
    |(s.a + meshWeight i * (s.b - s.a)) - s.clip x| ≤ horizonH⁻¹ * (s.b - s.a):= by
  intro x
  let y:= (s.clip x - s.a)/(s.b-s.a)
  have:y * (s.b-s.a) = s.clip x - s.a:=
    div_mul_cancel₀ _ (sub_ne_zero.mpr s.lt.ne')
  obtain ⟨i,h⟩:= approx_meshWeight (x:=y)
    (div_nonneg (sub_nonneg.mpr (s.clip_bounds x).1) (sub_pos.mpr s.lt).le)
    ((div_le_one (sub_pos.mpr s.lt)).mpr (sub_le_sub (s.clip_bounds x).2 le_rfl))
  refine ⟨i,?_⟩
  rw [show s.a + meshWeight i * (s.b-s.a) - s.clip x = (meshWeight i - y) * (s.b-s.a) from by rw [sub_mul,this]; ring,
    abs_mul,abs_of_pos (sub_pos.mpr s.lt)]
  exact mul_le_mul_of_nonneg_right h (sub_pos.mpr s.lt).le
 obtain ⟨snap,hs⟩:∃ snap:(Arr (fixed ℝ) MeshIndex),∀ x,
    |(s.a + meshWeight (snap x) * (s.b - s.a)) - s.clip x| ≤ horizonH⁻¹ * (s.b - s.a):= by
  revert choose
  unfold meshWeight Slot.clip
  generalize s.a=A
  generalize s.b=B
  refine (ask (ad (ad (ad (ad NSA.Pin35.start horizonN) horizonH) A) B) _).use ?_
  rintro ⟨⟨⟨⟨_,N⟩,H⟩,A⟩,B⟩ q
  exact Classical.axiomOfChoice q
 have lm:Legal meshWeight:=by
  refine legal_fun fun W x h=>?_
  have e:Plot (fun i=>hval (x i)):=plot_read _ _ _ (plot_push _ _
    (plot_push _ _ (legal_auto empty W) (legal_auto horizonN W)) h)
  exact Lift.plot_map₂ (fun a b:ℝ=>a/b) (Lift.plot_map (fun n:ℕ=>(n:ℝ)) e) (legal_auto horizonH W)
 have m1:Legal (fun i=>s.a+meshWeight i*(s.b-s.a)):=
  legalR₂ (· + ·) (legalK s.a) (legalR₂ (· * ·) lm (legalK (s.b-s.a)))
 obtain ⟨u,a⟩:= Legal.approxRes (f:= fun i =>
  f (s.a + meshWeight i * (s.b-s.a))) (legal_fun fun _ _ t=>lf.map (m1.map t))
 obtain ⟨h,hh⟩:∃ h:(Arr (fixed ℝ) (fixed ℝ)),∀ x,h x = u (snap x):= by
  obtain ⟨h,e⟩:IsInternal (fun x=>u (snap x)):=(isInternal_arr u).comp (isInternal_arr snap)
  exact ⟨h,fun x=>(congrFun e x).symm⟩
 have tiny (x y) (c:s.Cell x y) (d:(peg G.v x y)) :
    (peg G.v ((f x).val) ((f y).val)):= by
  have w:G.Tiny (y-x):=AlmostEq.symm d
  have q:=w.mul_mod (good.1.2.2.mul good.1.2.1)
  rw [mul_comm,←div_eq_mul_inv] at q
  have m:G.Tiny (s.muOn x y):=Grow.trans_much
    (Grow.of_abs_le ((abs_of_nonneg (s.muOn_nonneg c.2.1)).le.trans (c.mu_le.trans (le_abs_self _)))) q
  have u:=(m.mul_mod (Slot.miMu37 good)).mul_mod vm
  rw [mul_comm,←div_eq_mul_inv] at u
  exact AlmostEq.symm (Grow.trans_much (Grow.change (density x y c) (B35.twoMod G)) u)
 have close (x):(peg G.v (h x) ((f x).val)):= by
  rw [hh,← clip x]
  let y:= s.a + meshWeight (snap x) * (s.b-s.a)
  have b:s.a ≤ y ∧ y ≤ s.b:= by
    unfold y
    have h:= meshWeight_bounds (snap x)
    have d:= sub_pos.mpr s.lt
    constructor
    · exact le_add_of_nonneg_right (mul_nonneg h.1 d.le)
    · rw [← le_sub_iff_add_le']
      exact mul_le_of_le_one_left d.le h.2
  have d:(peg G.v (s.clip x) y):= by
    have q:G.Tiny horizonH⁻¹:=by
      intro t
      apply G.below
      simpa only [one_mul,inv_mul_cancel₀ horizon_inf.1.ne'] using t.mul (Grow.refl horizonH)
    exact Grow.trans_much (Grow.of_abs_le ((abs_sub_comm _ _).le.trans
      ((hs x).trans (le_abs_self _)))) (q.mul_mod ((Slot.mb36 good.1).sub good.1.1))
  have e:= a (snap x)
  apply AlmostEq.trans e
  rcases le_total (s.clip x) y with l|l
  · exact AlmostEq.symm (tiny (s.clip x) y ⟨(s.clip_bounds x).1,l,b.2⟩ d)
  · exact tiny y (s.clip x) ⟨b.1,l,(s.clip_bounds x).2⟩ (AlmostEq.symm d)
 obtain ⟨g,l,m,a⟩:= monotone_lift mono h close
 refine ⟨g,⟨l,l.legal,fun x y c => m c.2.1,?_⟩,a⟩
 intro x y c
 have p:=mul_nonneg v.le (div_nonneg (s.muOn_nonneg c.2.1) s.mu_pos.le)
 have q:=mul_pos v e
 have t:G.Tiny ((g y-(f y).val)+((f x).val-g x)):=Scale.Tiny.add (a y) (AlmostEq.symm (a x))
 have d:Grow 2 ((g y-(f y).val)+((f x).val-g x)) (V*E):=by
  have w:=OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much.abs_lt (t.mul_mod (mv.mul me))
  rw [←mul_inv,abs_mul,abs_inv,abs_one,←div_eq_mul_inv] at w
  exact Grow.of_abs_le ((div_lt_one (abs_pos.mpr q.ne')).mp w).le
 rw [mul_add]
 have r:=(PlusBound.cone (2:Hy ℝ)).add ⟨density x y c,p⟩ ⟨d,q.le⟩
 convert r.1 using 1
 abel
namespace Station.LensCross
variable {z:Station} {n:HitSide} {L H:Slot} {S:HFinset hPrimes}
variable (lc:z.LensCross n L H S)
include lc
omit lc in
private theorem term_near {s t:Slot} {p:HPrime} (hs:s.Good z.d) (ht:t.Good z.d)
  (hd:z.d.Mod (hitDim s t p))
  {f f' g g':(fixed ℝ) → (fixed ℝ)}
  (m:z.d.Mod (f s.b - f s.a)) (k:z.d.Mod (g t.b - g t.a))
  (a:∀ x,(peg z.G.v (f x) (f' x)))
  (b:∀ x,(peg z.G.v (g x) (g' x))) :
  (peg z.G.v (hitTerm s t p f g) (hitTerm s t p f' g')):= by
 have r:(peg z.G.v ((f s.b - f s.a)*(g t.b - g t.a)) ((f' s.b - f' s.a)*(g' t.b - g' t.a))):=
  AlmostEq.mul (AlmostEq.sub (a _) (a _)) (AlmostEq.sub (b _) (b _)) (m.mono z.dg35) (k.mono z.dg35)
 have id (u v:(fixed ℝ) → (fixed ℝ)) :
    hitTerm s t p u v =
    (hitDim s t p / s.nu / t.mu) * ((u s.b - u s.a)*(v t.b - v t.a)):= by
  rw [hitTerm]
  ring
 rw [id,id]
 apply AlmostEq.mul_left r
 rw [div_eq_mul_inv,div_eq_mul_inv]
 exact ((hd.mul (Slot.miNu37 hs)).mul (Slot.miMu37 ht)).mono z.dg35
set_option maxHeartbeats 520000 in
theorem sum_inside [z.G.Light S] {F G:(fixed ℝ) → (fixed ℝ)}
  (m:L.AsMass z.G F L.nu (n.error L H)) (k:H.AsMass z.G G H.mu (n.error L H))
  (f:HPrime → z.G.R)
  (h:∀ p:HPrime,p ∈ S →
    (Grow 2 ((f p).val - n.term L H F G p) (n.dim L H p * n.error L H)))
  {l r} (c:(n.wide L H).Cell l r)
  (lf:Legal f:= by solve_by_elim [legal_auto]) :
  (Grow 2 ((Scale.sumOn (n.inside L H S l r) f).val -
    (F (n.pick L.b r) - F (n.pick L.a l)) *
    (G (n.pick r H.b) - G (n.pick l H.a))) (hitVolume L H * n.error L H)):= by
 obtain ⟨F',m',a⟩:= m
 obtain ⟨G',k',b⟩:= k
 obtain ⟨Lgood,Hgood⟩:= lc.goodSlots
 have mF {x y} (t:L.Cell x y):z.d.Mod (F' y - F' x):= by
  exact (Grow.change (m'.bound lc.small t) (B35.twoMod z.d)).trans (Slot.nu35 Lgood.1)
 have mG {x y} (t:H.Cell x y):z.d.Mod (G' y - G' x):= by
  exact (Grow.change (k'.bound lc.small t) (B35.twoMod z.d)).trans (Slot.mu35 Hgood.1)
 have lF:Legal F':= m'.legalF
 have lG:Legal G':= k'.legalF
 have sub:n.inside L H S l r ⊆ S:= fun _ hp => (HitSide.mem_inside.mp hp).1
 have sl:=z.G.count_slim S
 have diff {u:Hy ℝ→Hy ℝ} (lu:Legal u) (i:HitSide):
    Legal (fun p:HPrime=>u (i.tile L H p).b-u (i.tile L H p).a):=
  legalR₂ (· - ·) (legal_fun fun _ _ x=>lu.map ((i.edge44 L H false).legal.map x))
    (legal_fun fun _ _ x=>lu.map ((i.edge44 L H true).legal.map x))
 have lo {u:Hy ℝ→Hy ℝ} (lu:Legal u):
    Legal (fun p:HPrime=>u (n.low L H p).b-u (n.low L H p).a):=by
  cases n
  · exact legalK (X:=HPrime) (u L.b-u L.a)
  exact diff lu .hi
 have hi {u:Hy ℝ→Hy ℝ} (lu:Legal u):
    Legal (fun p:HPrime=>u (n.high L H p).b-u (n.high L H p).a):=by
  cases n
  · exact diff lu .lo
  exact legalK (X:=HPrime) (u H.b-u H.a)
 have u:Legal (fun p=>(n.low L H p).nu):=by
  simpa only [Slot.nuOn_sub,fun p=>(n.low_sub L H p).nuOn] using lo (L.stencil_nu (le_refl 0)).legalF
 have v:Legal (fun p=>(n.high L H p).mu):=by
  simpa only [Slot.muOn_sub,fun p=>(n.high_sub L H p).muOn] using hi (H.stencil_mu (le_refl 0)).legalF
 have lt:Legal (n.term L H F' G'):=legalR₂ (· * ·)
  (legalR₂ (· * ·) (n.legalDim44 L H) (legalR₂ (· / ·) (lo lF) u)) (legalR₂ (· / ·) (hi lG) v)
 have err:=(n.error37 L H).1
 have start:= lc.sum_error sub f (n.term L H F' G') (by
  intro p ps
  have hp:= sub ps
  obtain ⟨hs,ht⟩:= (lc.pairing hp).good le_rfl (lc.reads.hit (lc.hit hp))
  have near:(peg z.G.v (n.term L H F' G' p) (n.term L H F G p)):=
    term_near hs ht (lc.dim_mod hp).1
     (mF (n.low_sub ..).cell) (mG (n.high_sub ..).cell) a b
  have d:=scale44 (z:=z) (AlmostEq.symm near) (mul_pos (n.dim_pos L H p) err)
    (by rw [mul_inv];exact (lc.dim_mod hp).2.mul lc.err_regular.2)
  simpa only [sub_add_sub_cancel] using (h p hp).add d) lf lt
 have raw:= lc.toStencil.product m' k' c
 rw [← hitVolume] at raw
 have close :
    (peg z.G.v ((F' (n.pick L.b r) - F' (n.pick L.a l)) *
    (G' (n.pick r H.b) - G' (n.pick l H.a))) ((F (n.pick L.b r) - F (n.pick L.a l)) *
    (G (n.pick r H.b) - G (n.pick l H.a)))):=
  AlmostEq.mul (AlmostEq.sub (a _) (a _)) (AlmostEq.sub (b _) (b _))
    ((mF (n.low_cell _ _ c)).mono z.dg35) ((mG (n.high_cell _ _ c)).mono z.dg35)
 have q:=scale44 (z:=z) close (mul_pos (show 0<hitVolume L H from mul_pos L.nu_pos H.mu_pos) err)
  (by rw [mul_inv];exact lc.vol_regular.2.mul lc.err_regular.2)
 simpa only [sub_add_sub_cancel] using (start.add raw).add q
omit lc in
private theorem sum_rewrite {G:Scale} {I:NSA.Obj} (A B:HFinset I)
 [G.Light A] [G.Light B] (e:A = B) (f:I → G.R) :
 Scale.sumOn A f = Scale.sumOn B f:= by cases e; rfl
theorem sum_total [z.G.Light S] {F G:(fixed ℝ) → (fixed ℝ)}
  (m:L.AsMass z.G F L.nu (n.error L H)) (k:H.AsMass z.G G H.mu (n.error L H))
  (f:HPrime → z.G.R)
  (h:∀ p:HPrime,p ∈ S →
   (Grow 2 ((f p).val - n.term L H F G p) (n.dim L H p * n.error L H)))
  (lf:Legal f:= by solve_by_elim [legal_auto]) :
  (Grow 2 ((Scale.sumOn S f).val - (F L.b - F L.a) * (G H.b - G H.a)) (hitVolume L H * n.error L H)):= by
 have e:= lc.sum_inside m k f h (Slot.full _) lf
 rw [sum_rewrite _ _ (n.inside_full L H S)] at e
 cases n <;> exact e
end Station.LensCross
end OAI.NumberTheory.RankCircuits.Square
end
end
section
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostEq → peg
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
set_option synthInstance.maxSize 2048 in
instance {G : Scale} {n : HitSide} {L H : Slot} {S : HFinset hPrimes} [G.Light S]
  {q : (fixed ℝ)} : G.Light (n.across L H S q) :=
 Scale.light_of_subset (t := S) fun _ h => (HitSide.mem_across.mp h).1
section
open Station Params Chassis Sheets Plates Trial Factory
variable {z : Station} {s t : Slot} {p : HPrime} {k : (fixed ℕ)}
theorem Params.Pairing.dim_exact (h : z.Pairing s t p k) :
  (peg z.G.v ((z.Lens s t p).dim.val) (hitDim s t p)) := by
 have e : (z.Lens s t p).dim = z.G.res (hitDim s t p) := z.dim_Lens h
 rw [e]
 exact AlmostEq.symm (Scale.res_approx (h.dim_mod.mono z.dg35))
end
namespace Station
open Params Chassis Sheets Plates Trial Factory
namespace LensCross
variable {z : Station} {n : HitSide} {L H : Slot} {S : HFinset hPrimes}
variable (lc : z.LensCross n L H S)
include lc
theorem volume_subset {T : HFinset hPrimes} [z.G.Light T] (sub : T ⊆ S) :
  (peg z.G.v ((Scale.sumOn T fun p => (z.Lens (n.low L H p) (n.high L H p) p).dim).val) (hsumOn T (n.dim L H))) := by
 letI:=z.G.count_slim T
 apply AlmostEq.symm
 refine reval_approx_on (g:=n.dim L H)
  (f:=fun p => (z.Lens (n.low L H p) (n.high L H p) p).dim) (HMeasure.count T) (n.legalDim44 L H) ?_
 rw [HMeasure.supp_count]
 intro p hp
 exact AlmostEq.symm (lc.pairing (sub hp)).dim_exact
private theorem close51 {T:HFinset hPrimes} [z.G.Light T] (sub:T⊆S):
  Grow 2 ((Scale.sumOn T fun p => (z.Lens (n.low L H p) (n.high L H p) p).dim).val -
   hsumOn T (n.dim L H)) (hitVolume L H * n.error L H):=
 scale44 (z:=z) (lc.volume_subset sub)
  (mul_pos (show 0<hitVolume L H from mul_pos L.nu_pos H.mu_pos) (n.error37 L H).1)
  (by rw [mul_inv];exact lc.vol_regular.2.mul lc.err_regular.2)
variable [z.G.Light S]
theorem volume_inside {l r} (c : (n.wide L H).Cell l r) :
  (Grow 2 ((Scale.sumOn (n.inside L H S l r)
   fun p => (z.Lens (n.low L H p) (n.high L H p) p).dim).val -
   L.nuOn (n.pick L.a l) (n.pick L.b r) * H.muOn (n.pick l H.a) (n.pick r H.b)) (hitVolume L H * n.error L H)) := by
 have sub : n.inside L H S l r ⊆ S := fun _ hp => (HitSide.mem_inside.mp hp).1
 letI:=z.G.count_slim S
 simpa only [sub_add_sub_cancel] using (lc.close51 sub).add (lc.toStencil.dim_inside c)
theorem volume_total :
  (Grow 2 ((Scale.sumOn S fun p => (z.Lens (n.low L H p) (n.high L H p) p).dim).val -
   hitVolume L H) (hitVolume L H * n.error L H)) := by
 letI:=z.G.count_slim S
 simpa only [sub_add_sub_cancel] using (lc.close51 (T:=S) (fun _ hp=>hp)).add lc.toStencil.dim_total
theorem volume_across (q : (fixed ℝ)) :
  (Grow 2 ((Scale.sumOn (n.across L H S q)
   fun p => (z.Lens (n.low L H p) (n.high L H p) p).dim).val) (hitVolume L H * n.error L H)) := by
 have sub : n.across L H S q ⊆ S := fun _ hp => (HitSide.mem_across.mp hp).1
 letI:=z.G.count_slim S
 simpa only [sub_add_cancel] using (lc.close51 sub).add (lc.toStencil.dim_across q)
end LensCross
end Station
end OAI.NumberTheory.RankCircuits.Square
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
namespace Station
open Params Chassis Sheets Plates Trial Factory
open HX.Obj
variable (z : Station)
variable {g : Scale} {s : Slot}
set_option synthInstance.maxSize 2048 in
abbrev weaveArc (s v : Slot) (X) := z.weave v (z.arcFlags s v X)
set_option synthInstance.maxSize 2048 in
theorem legal_weaveArc : Legal z.weaveArc := by
 refine legal_fun fun _ _ s=>plot_fun fun _ u _ v=>plot_fun fun I r _ x=>?_
 exact (z.legal_weave.map (v.reindex r)).app
  (((z.legal_arcFlags.map ((s.reindex u).reindex r)).app (v.reindex r)).app x)
variable (hs : z.Live s) (w : s.Warm g z.G)
variable {X Y : (z.X s).Flag}
include hs
set_option synthInstance.maxSize 2048 in
theorem fits_weaveArc (hx : X.Fits g) {v : Slot} (m : v.RadSub s) :
  (z.weaveArc s v X).Fits g :=
 (z.fits_arcFlags hs m.le hx).map _
include w
set_option synthInstance.maxSize 2048 in
theorem radMass_weave_tr (x : (z.rad s).Pieced g X) (hx : X.Fits g) :
  s.RadMass g (fun v => z.weftRate v * (z.weaveArc s v X).tr) where
 legal := (legal_fun fun I _ v=>by
  have h:=(z.legal_weaveArc.map (legal_auto s I)).app v
  have u:=(Scale.legal_mul.map (z.legal_weftRate.map v))
  have d:=(Flag.legal_tr.map (z.legal_weft.map v)).app (h.app (legal_auto X I))
  exact u.app d)
 sisters sub p := by
  have e := z.weave_tr_sisters (hs.mono sub.le) ⟨sub.mod w.1,w.2⟩ p
   (z.pieced_arcFlags hs sub.le x) (z.fits_arcFlags hs sub.le hx)
  rwa [z.arcFlags_arcFlags hs sub.le p.left.le, z.arcFlags_arcFlags hs sub.le p.right.le] at e
variable (x : (z.rad s).Pieced g X) (y : (z.rad s).Pieced g Y) (hx : X.Fits g) (hy : Y.Fits g)
include x y hx hy
set_option synthInstance.maxSize 2048 in
theorem radMass_weave_over :
  s.RadMass g (fun v => z.weftRate v * (z.weaveArc s v X).over (z.weaveArc s v Y)) := by
 refine ((z.radMass_weave_tr hs w (x.sup y) (hx.sup hy)).sub
  (z.radMass_weave_tr hs w y hy)).congr ?_ (legal_fun fun I _ v=>by
  have h:=(z.legal_weaveArc.map (legal_auto s I)).app v
  have u:=(Scale.legal_mul.map (z.legal_weftRate.map v))
  have d:=(Flag.legal_over.map (z.legal_weft.map v)).app (h.app (legal_auto X I))
  exact u.app (d.app (h.app (legal_auto Y I))))
 intro v sub
 unfold weaveArc
 rw [Flag.over_eq,mul_sub,z.arcFlags_sup hs sub.le,z.weave_sup]
 exact B36.anti (B35.le le_rfl) (B35.le le_rfl)
set_option synthInstance.maxSize 2048 in
theorem radMass_weave_d₁ :
  s.RadMass g (fun v => z.weftRate v * (z.weaveArc s v X).d₁ (z.weaveArc s v Y)) := by
 simp only [Flag.d₁,mul_add]
 exact (z.radMass_weave_over hs w x y hx hy).add (z.radMass_weave_over hs w y x hy hx)
set_option synthInstance.maxSize 2048 in
theorem radMass_weave_owe {t : z.G.R} (m : g.Mod t) :
  s.RadMass g (fun v => z.weftRate v * (z.weaveArc s v X).owe (z.weaveArc s v Y) t) := by
 refine (z.radMass_weave_over hs w (x.shift t t.mod) y (hx.shift m) hy).congr ?_ (legal_fun fun I _ v=>by
  have h:=(z.legal_weaveArc.map (legal_auto s I)).app v
  have u:=(Scale.legal_mul.map (z.legal_weftRate.map v))
  have d:=(Flag.legal_owe.map (z.legal_weft.map v)).app (h.app (legal_auto X I))
  exact u.app ((d.app (h.app (legal_auto Y I))).app (legal_auto t I)))
 intro v sub
 unfold weaveArc
 rw [Flag.owe_eq_val,z.arcFlags_shift hs sub.le]
 unfold weave
 rw [CutMap.map_shift]
 exact B36.anti (B35.le le_rfl) (B35.le le_rfl)
set_option synthInstance.maxSize 2048 in
theorem radMass_weave_tail_sq {b : z.G.R} (mb : g.Mod b) :
  s.RadMass g (fun v => z.weftRate v * ((z.weaveArc s v X).tail (z.weaveArc s v Y) b)^2) :=
 Slot.RadMass.of_trail
  (fun _ sub => (Trailing.trail_tail (z.fits_weaveArc hs hx sub)
   (z.fits_weaveArc hs hy sub)).mul (z.weftRate _))
  (fun _ m => z.radMass_weave_owe hs w x y hx hy m) mb (legal_fun fun I _ v=>by
  have h:=(z.legal_weaveArc.map (legal_auto s I)).app v
  have u:=(Scale.legal_mul.map (z.legal_weftRate.map v))
  have d:=(Flag.legal_tail.map (z.legal_weft.map v)).app (h.app (legal_auto X I))
  exact u.app ((Scale.legal_pow 2).map ((d.app (h.app (legal_auto Y I))).app (legal_auto b I))))
set_option synthInstance.maxSize 2048 in
theorem radMass_weave_d_sq :
  s.RadMass g (fun v => z.weftRate v * ((z.weaveArc s v X).d (z.weaveArc s v Y))^2) :=
 Slot.RadMass.of_trails
  (fun _ sub => (Trailing.trails_d (z.fits_weaveArc hs hx sub)
   (z.fits_weaveArc hs hy sub)).mul (z.weftRate _))
  (fun _ m => by
   simp only [mul_add]
   exact (z.radMass_weave_owe hs w x y hx hy m).add (z.radMass_weave_owe hs w y x hy hx m)) (legal_fun fun I _ v=>by
  have h:=(z.legal_weaveArc.map (legal_auto s I)).app v
  have u:=(Scale.legal_mul.map (z.legal_weftRate.map v))
  have d:=(Flag.legal_d.map (z.legal_weft.map v)).app (h.app (legal_auto X I))
  exact u.app ((Scale.legal_pow 2).map (d.app (h.app (legal_auto Y I)))))
end Station
end OAI.NumberTheory.RankCircuits.Square
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Virtual
open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)
variable {S : Scene} {L : Type} [NormedField L]
variable {F : Frame S} {U V : Set F.M}
def Glues (F : Frame S) (P : Set F.M → Prop) : Prop :=
 ∀ ⦃U x b⦄, IsCut U x b → P (U ∩ half x b) → P (U ∩ half (-x) (-b)) → P U
structure Mesh (F : Frame S) (i : Band) (T : Finset Band) (ε : ℝ) : Prop where
 tiny (j : Band) (h : j ∈ T) : i.a ≤ j.a ∧ j.b ≤ i.b ∧ j.b - j.a < ε
 use {P} (h : Glues F P) {U : Set F.M} (hU : IsCell U) (hs : U ⊆ F.slab i)
  (ok : ∀ j ∈ T, ∀ V, IsCell V → V ⊆ U → V ⊆ F.slab j → P V) : P U
lemma mesh (F : Frame S) (i : Band) {ε : ℝ} (he : 0 < ε) :
  ∃ T, Mesh F i T ε := by
 obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ((i.b - i.a) / ε) (by norm_num : (1:ℝ) < 2)
 have h := (div_lt_iff₀ he).mp hn
 clear hn
 induction n generalizing i with
 | zero =>
  refine ⟨{i},?_,?_⟩
  · simpa using h
  intro P _ U hu hs a
  exact a i (by simp) U hu subset_rfl hs
 | succ n ih =>
  let m := (i.a + i.b)/2
  have mp : 0 < m := by unfold m; linarith only [i.pos,i.lt]
  obtain ⟨t,ht⟩ := ih ⟨i.a,m,i.pos,by unfold m; linarith only [i.lt]⟩ (by change m - i.a < _; unfold m; rw [pow_succ] at h; linarith only [h])
  obtain ⟨s,hs⟩ := ih ⟨m,i.b,mp,by unfold m; linarith only [i.lt]⟩ (by change i.b - m < _; unfold m; rw [pow_succ] at h; linarith only [h])
  refine ⟨t ∪ s, ?_, ?_⟩
  · intro j hj
    rcases Finset.mem_union.mp hj with h|h
    · obtain ⟨a,b,c⟩ := ht.tiny j h
      exact ⟨a,b.trans (show m ≤ _ by unfold m; linarith only [i.lt]),c⟩
    · obtain ⟨a,b,c⟩ := hs.tiny j h
      exact ⟨(show i.a ≤ m by unfold m; linarith only [i.lt]).trans a,b,c⟩
  intro P g U hu hb a
  have cut : IsCut U F.H m := ⟨hu,F.H_ne_zero,fun _ => mp.ne'⟩
  refine g cut (ht.use g cut.left ?_ ?_) (hs.use g cut.flip.left ?_ ?_)
  · exact fun k hk => ⟨(hb hk.1).1,by simpa only [mem_half,F.inner_H] using hk.2⟩
  · exact fun _ h V g hv => a _ (Finset.mem_union_left _ h) V g (hv.trans inter_subset_left)
  · exact fun k hk =>
      ⟨by simpa only [mem_half,inner_neg_left, F.inner_H, neg_lt_neg_iff] using hk.2, (hb hk.1).2⟩
  · exact fun _ h V g hv => a _ (Finset.mem_union_right _ h) V g (hv.trans inter_subset_left)
lemma glue {A : Type*} [NormedCommRing A] [IsUltrametricDist A] [Algebra L A]
  (act : Action S L A) (F : Frame S) (z : A) (m : ℝ) :
  Glues F (fun V => ‖act.e F V z‖ ≤ m) := by
 intro U x b c l r
 rw [← act.cut F c z]
 exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le l r)
lemma via_mesh {α : Type} {N : Word S L α → ℝ} (R : Realizable.{1} N)
   {w : Word S L α} (h : IsCell U) {i} (hi : U ⊆ F.slab i) {g : ℝ → ℝ}
   {T δ} (m : Mesh F i T δ)
   (ok : ∀ j ∈ T, ∃ t, (∀ k ∈ U ∩ F.slab j, g k.fst ≤ t) ∧
     N (w.cut F (U ∩ F.slab j) (h.inter (F.slab_cell j))) ≤ exp (-t)) :
   Meets N w F U g := by
 obtain ⟨M,x,val⟩ := R
 intro V sub v b hb
 rw [← val, Model.Symbol.eval]
 refine m.use (glue M.act F (x.eval w) (exp (-b))) v (sub.trans hi) ?_
 intro j hj Z hZ zv zj
 obtain ⟨t,tg,g⟩ := ok j hj
 rcases Z.eq_empty_or_nonempty with e|⟨k,hk⟩
 · rw [e, M.act.empty, norm_zero]; exact Real.exp_nonneg _
 have zh : Z ⊆ U ∩ F.slab j := subset_inter (zv.trans sub) zj
 have bt := (hb k (zv hk)).trans (tg k (zh hk))
 rw [← val, Model.Symbol.eval] at g
 have a := M.contraction F hZ (M.act.e F (U ∩ F.slab j) (x.eval w))
 rw [M.act.inter F hZ (h.inter (F.slab_cell j)), inter_eq_left.mpr zh] at a
 exact a.trans (g.trans (Real.exp_le_exp.mpr (neg_le_neg bt)))
lemma stable (S : Scene) (L : Type) [NormedField L] : EnvelopeStable S L := by
 intro α N F U h g hg w hw ε he
 obtain ⟨i,hi⟩ := h.bounded
 obtain ⟨δ,hδ,mod⟩ := Metric.uniformContinuousOn_iff.mp
  ((isCompact_Icc (a:=i.a) (b:=i.b)).uniformContinuousOn_of_continuous hg.continuousOn) (ε/4) (by positivity)
 obtain ⟨T,m⟩ := mesh F i hδ
 let c (j : Band) := w.cut F (U ∩ F.slab j) (h.cell.inter (F.slab_cell j))
 let t (j : Band) := g j.a - ε/2
 have osc (j) (hj : j ∈ T) (k : F.M) (hk : k ∈ U ∩ F.slab j) :
    |g k.fst - g j.a| < ε/4 := by
  obtain ⟨a,b,d⟩ := m.tiny j hj
  apply mod _ (Ioo_subset_Icc_self (hi hk.1)) _ ⟨a,j.lt.le.trans b⟩
  rw [Real.dist_eq]; rw [abs_of_pos (sub_pos.mpr hk.2.1)]; linarith only [d, hk.2.2]
 have : ∀ᶠ N' in 𝓝 N, ∀ j ∈ T, N' (c j) < exp (-(t j)) := by
  apply (eventually_all_finset T).mpr
  intro j hj
  apply (isOpen_lt (continuous_apply (c j)) continuous_const).eventually_mem
  exact (hw _ inter_subset_left _ (g j.a - ε/4) (fun k hk => by linarith only [(abs_lt.mp (osc j hj k hk)).1, (abs_lt.mp (osc j hj k hk)).2, he])).trans_lt
    (Real.exp_lt_exp.mpr (by unfold t; linarith only [he]))
 filter_upwards [this] with M hm hM
 exact via_mesh hM h.cell hi m fun j hj =>
  ⟨t j,fun k hk => by unfold t; linarith only [(abs_lt.mp (osc j hj k hk)).1, (abs_lt.mp (osc j hj k hk)).2, he], (hm j hj).le⟩
lemma le_exp_slack {a b : ℝ} (h : ∀ ε : ℝ, 0 < ε → a ≤ exp (-(b-ε))) :
  a ≤ exp (-b) := by
 have t : Tendsto (fun ε => exp (-(b-ε))) (𝓝[>] 0) (𝓝 (exp (-b))) :=
  by simpa [ContinuousWithinAt] using ((show Continuous (fun ε => exp (-(b-ε))) by fun_prop).continuousWithinAt
   (s:=Ioi 0) (x:=0))
 exact ge_of_tendsto t (eventually_nhdsWithin_of_forall h)
lemma via_mesh_slab {α : Type} {N : Word S L α → ℝ} (R : Realizable.{1} N)
  {w : Word S L α} {g : ℝ → ℝ} {i T δ} (m : Mesh F i T δ)
  (ok : ∀ j ∈ T, ∃ t, (∀ r ∈ Ioo j.a j.b, g r ≤ t) ∧
    N (w.cut F (F.slab j) (F.slab_cell j)) ≤ exp (-t)) :
  Meets N w F (F.slab i) g := by
 apply via_mesh R (F.slab_cell i) subset_rfl m
 intro j hj
 obtain ⟨t,a,b⟩ := ok j hj
 refine ⟨t,fun k hk => a _ hk.2, ?_⟩
 have sub : F.slab j ⊆ F.slab i :=
  fun _ hk => Ioo_subset_Ioo (m.tiny j hj).1 (m.tiny j hj).2.1 hk
 simpa only [inter_eq_self_of_subset_right sub] using b
lemma via_slabs {α : Type} {N : Word S L α → ℝ} (R : Realizable.{1} N)
  {w : Word S L α} {g : ℝ → ℝ} (hg : Continuous g)
  (i : Band) (h : Slabs N w F i.a i.b g) :
  Meets N w F (F.slab i) g := by
 intro V sub v b hb
 apply le_exp_slack
 intro ε he
 suffices h : Meets N w F (F.slab i) (fun r => g r - ε) from
  h V sub v _ fun k hk => sub_le_sub_right (hb k hk) _
 obtain ⟨δ,hδ,mod⟩ := Metric.uniformContinuousOn_iff.mp
  ((isCompact_Icc (a:=i.a) (b:=i.b)).uniformContinuousOn_of_continuous hg.continuousOn)
  (ε/2) (by positivity)
 obtain ⟨T,m⟩ := mesh F i hδ
 apply via_mesh_slab R m
 intro j hj
 obtain ⟨a,b,d⟩ := m.tiny j hj
 have osc (r) (hr : r ∈ Ioo j.a j.b) : |g r - g j.a| < ε/2 := by
  apply mod _ (Ioo_subset_Icc_self (Ioo_subset_Ioo a b hr)) _ ⟨a,j.lt.le.trans b⟩
  rw [Real.dist_eq]; rw [abs_of_pos (sub_pos.mpr hr.1)]; linarith only [d,hr.2]
 exact ⟨g j.a - ε/2,fun r hr => by linarith only [(abs_lt.mp (osc r hr)).1, (abs_lt.mp (osc r hr)).2, he], h j a b _ fun r hr => by linarith only [(abs_lt.mp (osc r hr)).1, (abs_lt.mp (osc r hr)).2, he]⟩
omit [NormedField L] in
lemma to_slabs {α : Type} {N : Word S L α → ℝ}
  {w : Word S L α} {g : ℝ → ℝ} {i : Band} (h : Meets N w F (F.slab i) g) :
  Slabs N w F i.a i.b g :=
 fun _ a b t ht => h _ (fun _ hk => Ioo_subset_Ioo a b hk) _ t fun _ hk => ht _ hk
end OAI.NumberTheory.RankCircuits.Virtual
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Virtual
open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)
variable {S : Scene} {L : Type} [NormedField L]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
lemma sides_disjoint (U : Set E) (x b) :
  Disjoint (U ∩ half x b) (U ∩ half (-x) (-b)) :=
 disjoint_left.mpr fun _ h g => (mem_half.mp h.2).not_ge (by
  have := mem_half.mp g.2
  rw [inner_neg_left,neg_lt_neg_iff] at this; exact this.le)
variable {A : Type*} [AddCommGroup A] [Module L A]
structure Grains (R : Set E → Submodule L A) : Prop where
 all (a) : a ∈ R univ
 hit_empty {a} (h : a ∈ R ∅) : a = 0
 mono : Monotone R
 split {U : Set E} {x b} (h : IsCut U x b) {a} (ha : a ∈ R U) :
  ∃ l ∈ R (U ∩ half x b), ∃ r ∈ R (U ∩ half (-x) (-b)), l+r = a
 disj {U : Set E} {x b} (h : IsCut U x b) {a}
   (hl : a ∈ R (U ∩ half x b)) (hr : a ∈ R (U ∩ half (-x) (-b))) : a = 0
namespace Grains
variable {R : Set E → Submodule L A} (G : Grains R)
 {U V : Set E} {x : E} {b : ℝ}
include G
lemma ext (p q : A →ₗ[L] A) (h : IsCell U)
  (inU : ∀ a ∈ R U, p a = q a)
  (outU : ∀ V, IsCell V → Disjoint V U → ∀ a ∈ R V, p a = q a) :
  ∀ a, p a = q a := by
 induction h with
 | univ => exact fun a => inU a (G.all a)
 | empty => exact fun a => outU _ .univ (by simp) a (G.all a)
 | @cut U h x b hx hb ih =>
  have hc : IsCut U x b := ⟨h,hx,hb⟩
  apply ih
  · intro a ha
    obtain ⟨l,hl,r,hr,rfl⟩ := G.split hc ha
    rw [map_add,map_add,inU l hl,
     outU _ hc.flip.left (sides_disjoint ..).symm r hr]
  · exact fun V hv hd => outU V hv (hd.mono_right inter_subset_left)
structure Projects (R : Set E → Submodule L A) (U : Set E) (p : A →ₗ[L] A) : Prop where
 fixes {a} (ha : a ∈ R U) : p a = a
 preserves {V : Set E} (h : IsCell V) {a} (ha : a ∈ R V) : p a ∈ R (V ∩ U)
lemma exists_projects (h : IsCell U) : ∃ p, Projects R U p := by
 induction h with
 | univ => exact ⟨LinearMap.id,fun _ => rfl,fun _ _ ha => by simpa using ha⟩
 | empty => exact ⟨0,fun ha => (G.hit_empty ha).symm, fun _ _ _ => Submodule.zero_mem _⟩
 | @cut U h x b hx hb ih =>
  obtain ⟨p,hp⟩ := ih
  have hp' (a) : p a ∈ R U := by simpa using hp.preserves .univ (G.all a)
  have hc : IsCut U x b := ⟨h,hx,hb⟩
  choose l hl hr₀ using fun a => G.split hc (hp' a)
  choose r hr he using hr₀
  have unique a y (hy : y ∈ R (U ∩ half x b))
     z (hz : z ∈ R (U ∩ half (-x) (-b))) (e : y + z = p a) : l a = y := by
    refine sub_eq_zero.mp (G.disj hc (Submodule.sub_mem _ (hl a) hy) ?_)
    rw [sub_eq_sub_iff_add_eq_add.mpr ((he a).trans (by rw [← e,add_comm y z]))]
    exact Submodule.sub_mem _ hz (hr a)
  let q : A →ₗ[L] A := {
    toFun := l
    map_add' a c :=
     unique _ _ (Submodule.add_mem _ (hl a) (hl c))
      _ (Submodule.add_mem _ (hr a) (hr c))
      (by rw [add_add_add_comm,he,he,map_add])
    map_smul' k a :=
     unique _ _ (Submodule.smul_mem _ k (hl a))
      _ (Submodule.smul_mem _ k (hr a))
      (by rw [RingHom.id_apply,← smul_add,he,map_smul])
  }
  refine ⟨q, ?_, ?_⟩
  · exact fun ha => unique _ _ ha 0 (Submodule.zero_mem _)
     (by rw [hp.fixes (G.mono inter_subset_left ha), add_zero])
  · intro V hV a ha
    have hc' : IsCut (V ∩ U) x b := ⟨hV.inter h,hx,fun hz => hb hz.2⟩
    obtain ⟨y,hy,z,hz,eq⟩ := G.split hc' (hp.preserves hV ha)
    rw [inter_assoc] at hy hz
    change l a ∈ _
    rw [unique a y (G.mono inter_subset_right hy) z (G.mono inter_subset_right hz) eq]
    exact hy
def e (U : Set E) : A →ₗ[L] A :=
 if h : IsCell U then (G.exists_projects h).choose else 0
lemma projects (h : IsCell U) : Projects R U (G.e U) := by
 rw [e,dite_eq_left h]
 exact (G.exists_projects h).choose_spec
lemma fixes (h : IsCell U) {a} (ha : a ∈ R U) : G.e U a = a :=
 (G.projects h).fixes ha
lemma supported (h : IsCell U) (a) : G.e U a ∈ R U := by
 simpa using (G.projects h).preserves .univ (G.all a)
lemma kills (h : IsCell U) (j : IsCell V) (d : Disjoint V U)
  {a} (ha : a ∈ R V) : G.e U a = 0 :=
 G.hit_empty (by simpa [d.inter_eq] using (G.projects h).preserves j ha)
lemma e_all (a) : G.e univ a = a := G.fixes .univ (G.all a)
lemma e_empty (a) : G.e ∅ a = 0 := G.hit_empty (G.supported .empty a)
lemma e_inter (h : IsCell U) (j : IsCell V) (a) :
   G.e U (G.e V a) = G.e (U ∩ V) a := by
 refine G.ext ((G.e U).comp (G.e V)) (G.e _) (h.inter j) ?_ ?_ a
 · intro c hc; rw [LinearMap.comp_apply,G.fixes j (G.mono inter_subset_right hc),
    G.fixes h (G.mono inter_subset_left hc),G.fixes (h.inter j) hc]
 · intro W w d c hc
   have d' : Disjoint (W ∩ V) U := disjoint_left.mpr fun _ g k => disjoint_left.mp d g.1 ⟨k,g.2⟩
   rw [LinearMap.comp_apply,G.kills h (w.inter j) d' ((G.projects j).preserves w hc),
    G.kills (h.inter j) w d hc]
lemma left (h : IsCut U x b) {l r a} (hl : l ∈ R (U ∩ half x b))
  (hr : r ∈ R (U ∩ half (-x) (-b))) (hadd : l+r = G.e U a) :
  G.e (U ∩ half x b) a = l := by
 have := congrArg (G.e (U ∩ half x b)) hadd.symm
 rwa [G.e_inter h.left h.cell, inter_eq_left.mpr inter_subset_left, map_add,
   G.fixes h.left hl,G.kills h.left h.flip.left (sides_disjoint ..).symm hr, add_zero] at this
lemma e_cut (h : IsCut U x b) (a) :
  G.e (U ∩ half x b) a + G.e (U ∩ half (-x) (-b)) a = G.e U a := by
 obtain ⟨l,hl,r,hr,eq⟩ := G.split h (G.supported h.cell a)
 rw [G.left h hl hr eq,G.left h.flip hr (by simpa using hl) ((add_comm r l).trans eq),eq]
lemma kills_away {a} (ha : ∀ V : Set E, 0 ∈ V → a ∈ R V)
  (h : IsCell U) (hne : 0 ∉ U) : G.e U a = 0 := by
 induction h with
 | univ => exact False.elim (hne trivial)
 | empty => exact G.e_empty a
 | @cut U h x b hx hb ih =>
  have hc : IsCut U x b := ⟨h,hx,hb⟩
  by_cases hz : 0 ∈ U
  · apply G.kills hc.left hc.flip.left (sides_disjoint ..).symm (ha _ ⟨hz,?_⟩)
    have hn : 0 ∉ half x b := fun g => hne ⟨hz,g⟩
    simp at hn ⊢
    exact hn.lt_of_ne (hb hz)
  · have := G.e_inter hc.left h a
    rwa [ih hz,map_zero, inter_eq_left.mpr inter_subset_left,eq_comm] at this
end Grains
end OAI.NumberTheory.RankCircuits.Virtual
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth Square HX HX.Obj
open Pas Igneous Igneous.Freeze
namespace Pas
variable {z : Archive} {s : Slot}
set_option synthInstance.maxSize 2048 in
def Neat (f : (z.main.X s).Aut) : Prop :=
 ∀ ⦃j : (z.main.X s).End⦄, CabinLink z j → Across j f f
set_option synthInstance.maxSize 2048 in
lemma link_scalar {c : z.main.k.K} (hs : z.main.Live s) (hc : z.main.Cheap (z.main.scalar c)) :
   CabinLink z (z.main.ver s (z.main.scalar c)) :=
 ⟨hs,hs,fun h => (z.main.br_scalar_comm hs hc h).symm⟩
namespace Neat
variable {f f' : (z.main.X s).Aut}
set_option synthInstance.maxSize 2048 in
lemma one : Neat (1 : (z.main.X s).Aut) := fun _ _ => Across.one _
set_option synthInstance.maxSize 2048 in
lemma inv (h : Neat f) : Neat f⁻¹ := fun _ hj => (h hj).inv
set_option synthInstance.maxSize 2048 in
lemma mul (h : Neat f) (k : Neat f') : Neat (f*f') := fun _ hj => (h hj).mul (k hj)
set_option synthInstance.maxSize 2048 in
lemma stable (hf : Neat f) {g : Scale} (hs : z.main.Live s) (hg : g ≤ z.main.d)
  {U} (h : z.main.Stable s g U) :
  z.main.Stable s g (f.hom.image U) :=
 h.image (fun x => hf (link_rad _ hs x)) (fun _ hc => hf (link_scalar hs (hc.mono hg)))
variable (T : Torch z) (s : Slot) {m : (fixed ℕ)} (x : HP z.Spect (HFin m))
set_option synthInstance.maxSize 2048 in
lemma cold (u) : Neat (T.cold s u) := fun _ h => h.cold T u
set_option synthInstance.maxSize 2048 in
lemma gun (k) : Neat (T.gun s k) := cold ..
set_option synthInstance.maxSize 2048 in
lemma mast (k) : Neat (T.mast s k) := cold ..
set_option synthInstance.maxSize 2048 in
lemma yaw (k) : Neat (T.yaw s k) := cold ..
set_option synthInstance.maxSize 2048 in
lemma shift (k) : Neat ((z.helm s).shift x k) := fun _ h => h.shift ..
set_option synthInstance.maxSize 2048 in
lemma roll (k) : Neat (T.roll s x k) := fun _ h => h.roll ..
set_option synthInstance.maxSize 2048 in
lemma swing (w) : Neat (T.swing s x w) := roll ..
end Neat
end Pas
variable {z : Archive} {s : Slot} {p : HPrime} {m : Mode}
namespace Igneous.Freeze.Landing
variable (d : Landing z s p m) (T : Torch z)
set_option synthInstance.maxSize 2048 in
def Taxi (_d : Landing z s p m) (f : ((z.main.X s)).Aut) (g : ((z.main.Y s p m)).Aut) : Prop :=
 ((z.main.home s m)).Spec ((z.main.home s m)) p f.hom g.hom
variable {d}
variable {f f' : (z.main.X s).Aut} {g g' : (z.main.Y s p m).Aut}
set_option synthInstance.maxSize 2048 in
lemma Taxi.spec (h : d.Taxi f g) : ((z.main.home s m)).Spec ((z.main.home s m)) p f.hom g.hom := h
set_option synthInstance.maxSize 2048 in
lemma Taxi.mul (h : d.Taxi f g) (k : d.Taxi f' g') :
  d.Taxi (f*f') (g*g') :=
 h.spec.comp k.spec
set_option synthInstance.maxSize 2048 in
lemma Taxi.inv (h : d.Taxi f g) : d.Taxi f⁻¹ g⁻¹ :=
 h.spec.inv f.bijective g.bijective
set_option synthInstance.maxSize 2048 in
lemma Taxi.dy (h : d.Taxi f g) (F : ((z.main.X s)).Flag) :
  z.main.dyHome s p m (f • F) = g • z.main.dyHome s p m F :=
 h.spec.dy_move _
variable (d)
set_option synthInstance.maxSize 2048 in
lemma taxi_cold {u} (hu : Safe u) :
  d.Taxi (T.cold s u) (d.deck.wind T u) := by
 unfold Taxi
 rw [T.cold_hom d.slot hu,d.deck.wind_hom T (hu.cooled d.test)]
 exact z.main.home_spec_br d.slot d.prime d.mode.valid d.mode.valid (hu.cheap T)
  (d.flies ((hu.cooled d.test).unitLocal T d.test).1)
set_option synthInstance.maxSize 2048 in
lemma taxi_gun {k} (hk : LoadsRaw k) :
  d.Taxi (T.gun s k) (d.deck.gun T k) :=
 d.taxi_cold T (hk.safe_rock T)
set_option synthInstance.maxSize 2048 in
lemma taxi_mast {k} (hk : LoadsRaw k) :
  d.Taxi (T.mast s k) (d.deck.mast T k) :=
 d.taxi_cold T (hk.safe_flag T)
set_option synthInstance.maxSize 2048 in
lemma taxi_yaw (k) :
  d.Taxi (T.yaw s k) (d.deck.yaw T k) :=
 d.taxi_cold T (T.pivot_safe k)
set_option synthInstance.maxSize 2048 in
lemma spec_seat {P} (h : LoadsMat P) :
  ((z.main.home s m)).Spec ((z.main.home s m)) p ((z.helm s).seat P) (d.deck.helm.seat P) :=
 z.main.home_spec_ver d.slot d.prime d.mode.valid d.mode.valid
  (z.hawser.cheap (Hawser.fits_of_loads (VF.N36.mq (by decide:25000000≤200000000)) (Grow.refl _) h))
  (d.flies (z.hitch_ok p P))
variable {n : (fixed ℕ)} {x : HP z.Spect (HFin n)}
set_option synthInstance.maxSize 2048 in
lemma taxi_shift (hn : Vol n) {k} (hk : LoadsRaw k) (hx : hpFree x k) :
  d.Taxi ((z.helm s).shift x k) (d.deck.helm.shift x k) := by
 unfold Taxi
 rw [(z.cold_fueled d.slot).shift_seat_of_free hn hk hx,
  d.deck.fueled.shift_seat_of_free hn hk hx]
 exact d.spec_seat (hn.shift x hk)
set_option synthInstance.maxSize 2048 in
lemma taxi_roll {k} (hk : Ready x k) :
  d.Taxi (T.roll s x k) (d.deck.roll T x k) :=
 let a := d.taxi_gun T hk.node_raw
 (d.taxi_gun T hk.loads.driven).mul
  ((a.inv.mul (d.taxi_shift hk.vol hk.loads.raw.neg hk.free.neg)).mul a)
set_option synthInstance.maxSize 2048 in
lemma taxi_swing {w} (hw : Ready x (tickMany w)) :
  d.Taxi (T.swing s x w) (d.deck.swing T x w) :=
 d.taxi_roll T hw
set_option synthInstance.maxSize 2048 in
lemma taxi_swing_const (hn : Vol n) {t : (fixed ℝ)} (ht : OAI.NumberTheory.RankCircuits.Growth.Grow (pasFuel) (t) (1)) :
  d.Taxi (T.swing s x (iconst _ t)) (d.deck.swing T x (iconst _ t)) :=
 d.taxi_swing T (.tick hn (.const ..) (fun _ => by simpa using ht))
end Igneous.Freeze.Landing
end OAI.NumberTheory.RankCircuits
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
-- Selected terms adapted from Yao Xu, cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX
open ScaleSeq
open OAI.NumberTheory.RankCircuits.HX.Obj
section
variable {G: Scale} {kx: Sig G} {C: HX G kx} {X Y: C.Obj}
variable {U:X.Sub} {V:Y.Sub} {n:fixed ℕ} {p:fixed ℕ → HX.Hom Y Y} {f:fixed ℕ → HX.Hom X Y}
set_option synthInstance.maxSize 2048 in
private theorem legDown (lp:Legal p) : Legal (fun j => ((p j).image V).leak V):=by
 refine legal_fun fun J _ h=>?_
 have y:=(legal_auto Y).plot (I:=J)
 exact ((Sub.legal_leak.map y).app ((((Hom.legal_image.map y).app y).app (lp.map h)).app (legal_auto V).plot)).app (legal_auto V).plot
set_option synthInstance.maxSize 2048 in
private theorem legUp (lp:Legal p) (lf:Legal f): Legal (fun i => (((p i).comp (f i)).image U).leak V):=by
 refine legal_fun fun J _ h=>?_
 have x:=(legal_auto X).plot (I:=J)
 have y:=(legal_auto Y).plot (I:=J)
 have c:=((((Hom.legal_comp.map x).app y).app y).app (lp.map h)).app (lf.map h)
 exact ((Sub.legal_leak.map y).app ((((Hom.legal_image.map x).app y).app c).app (legal_auto U).plot)).app (legal_auto V).plot
end
open NSA.Transfer NSA.Transfer.Prog NSA.ShelfModel Filter
private theorem predCases (i:fixed ℕ): i=0 ∨ ∃ l,i=l+1:=by
 obtain ⟨j,X,h⟩:=exists_rep_hy i
 refine (tr_or _ _ _ _ (h.eq_iff (rep_std _ (0:ℕ))) (tr_ex _ _ _ (fun k x=> X k=x+1) (rep_std j ℕ) ?_)).mpr ?_
 · intro x r X b
   exact (h.reidx r).eq_iff (pa b (rep_std _ (1:ℕ)))
 · exact Eventually.of_forall fun k=>by cases X k <;> simp
private theorem legalMulN (n:fixed ℕ):Legal (fun i:fixed ℕ=>i*n):=by
 exact legal_fun fun _ _ h=> Lift.plot_map₂ (fun i j:ℕ=>i*j) h (legal_auto n).plot
namespace Params
variable (z:Params)
set_option maxHeartbeats 1500000 in
private theorem addRepB {j:Stage} {K:Sample→StationField} {L:Sample→Type}
 (a:Rep j z.k K) (c:Rep j z.L L)
 {A B:z.branch} {X Y:∀ i,((K i).K≃ₐ[ℚ] (K i).K)→Matrix (L i) (L i) (K i).K}
 (x:Rep j A X) (y:Rep j B Y):Rep j (A+B) (fun i=>X i+Y i):=by
 have b:=NF.rep_Gal a
 exact rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) a) b) c) x) y)
set_option maxHeartbeats 1500000 in
private theorem negRepB {j:Stage} {K:Sample→StationField} {L:Sample→Type}
 (a:Rep j z.k K) (c:Rep j z.L L)
 {A:z.branch} {X:∀ i,((K i).K≃ₐ[ℚ] (K i).K)→Matrix (L i) (L i) (K i).K}
 (x:Rep j A X):Rep j (-A) (fun i=> -X i):=by
 have b:=NF.rep_Gal a
 exact rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) a) b) c) x)
set_option maxHeartbeats 1500000 in
private theorem cancelB (C A:z.branch): C+A+ -A=C:=by
 obtain ⟨j,K,a⟩:=exists_rep_hy z.k
 obtain ⟨r,L,c⟩:=(rep_std j Type).exists_rep z.L
 have b:=rep_arr (NF.rep_Gal (a.reidx r)) (NF.rep_mat (a.reidx r) c c)
 obtain ⟨w,X,h⟩:=b.exists_rep C
 obtain ⟨e,Y,u⟩:=(b.reidx w).exists_rep A
 have l:=((a.reidx r).reidx w).reidx e
 have t:=(c.reidx w).reidx e
 have m:=addRepB z l t (h.reidx e) u
 exact ((addRepB z l t m (negRepB z l t u)).eq_iff (h.reidx e)).mpr (Eventually.of_forall fun _=>by simp)
end Params
section
variable {G: Scale} {kx: Sig G} {C: HX G kx} {X Y: C.Obj}
set_option synthInstance.maxSize 2048 in
theorem leak_pad {V W U: Y.Sub} (h: V ≤ W ⊔ U) :
  V.leak U ≤ W.leak U:= by
 have:= Sub.leak_mono_left h U
 rwa [Sub.sup_leak,sup_idem,Sub.leak_self,add_zero] at this
set_option synthInstance.maxSize 2048 in
theorem winddown {U: X.Sub} {V: Y.Sub} {n: (NSA.fixed ℕ)} (hn: G.Mod n)
  {g: (HX.Hom (Y) (Y))} (gv: g.image V ≤ V)
  (p: (NSA.fixed ℕ) → ((HX.Hom (Y) (Y)))) (start: p 0 = Hom.id _)
  (step: ∀ i,p (i+1) = (p i).comp g) (stop: p n = 0)
  (f: (NSA.fixed ℕ) → ((HX.Hom (X) (Y))))
  (digit: ∀ i,∃ t: (HX.Hom (X) (Y)),t.image U ≤ V ∧ f i = t + g.comp (f (i+1)))
  (lp: Legal p:= by assumption) (lf: Legal f:= by assumption) :
  (f 0).image U ≤ V:= by
 have preserve (i: (NSA.fixed ℕ)) (mi: G.Mod i): (p i).image V ≤ V:= by
  have down:= Legal.descend (f:= fun j => ((p j).image V).leak V) (legDown (V:=V) lp) mi
    (fun j _ => by
     rw [step,Hom.image_comp]
     exact Sub.leak_mono_left (Hom.image_mono _ gv) _)
  rw [start,image_identity,Sub.leak_self] at down
  exact Sub.leak_eq_zero.mp (le_antisymm down (Sub.leak_nonneg _ _))
 have climb: (((p 0).comp (f 0)).image U).leak V ≤ (((p n).comp (f n)).image U).leak V:= by
  apply Legal.ascend (f:= fun i => (((p i).comp (f i)).image U).leak V) (legUp (U:=U) (V:=V) lp lf) hn
  intro i hi
  apply leak_pad
  rw [Hom.image_le]
  intro _ x hx
  obtain ⟨t,h,e⟩:= digit i
  have pv:=preserve i (hn.of_between (trop_hnatCast _) (hnatCast_le.mpr hi.le))
  have v:= pv ((p i).mem_image_of_mem (h (t.mem_image_of_mem hx)))
  rw [Hom.mem_preimage,e]
  exact Sub.mem_sup.mpr ⟨_,Hom.mem_image_of_mem _ hx,_,v,by rw [step]; simp [add_comm]⟩
 have nil: ((p n).comp (f n)).image U ≤ V:= by
  rw [stop,Hom.image_le]; intro _ _ _; simp
 rw [Sub.leak_eq_zero.mpr nil,start,Hom.id_comp] at climb
 exact Sub.leak_eq_zero.mp (le_antisymm climb (Sub.leak_nonneg _ _))
end
namespace Plates
variable (z: Plates true) [Rooted z]
set_option synthInstance.maxSize 2048 in
def branch₂ (s p A):= z.air.fly₂ s p (z.atPrime p A)
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 900000 in
theorem legal_branch₂: Legal z.branch₂:= by
 refine legal_fun fun _ _ s=>plot_fun fun _ r ps p=>plot_fun fun J q _ a=>?_
 have v:=p.reindex q
 have g:Plot (fun i=>z.k.fin (ps (q i))):=plot_readType _ _ (plot_push _ _ (legal_auto _ J) v)
 refine ((z.air.legal_fly₂.map ((s.reindex r).reindex q)).app v).app ?_
 exact plot_read _ _ _ (plot_push _ _ (plot_push _ _
  (plot_push _ _ (legal_auto _ J) g) (legal_auto _ J)) a)
end Plates
namespace Sync
variable {z: Plates true} [Rooted z] {U} (u: Sync z U)
variable {s p} (hs: z.Live s) (hp: z.Has p)
include u hs hp
set_option synthInstance.maxSize 2048 in
theorem branch₂ {A} (a: z.OkB A) (ha: z.FliesB s p .canon .canon A) :
   (z.branch₂ s p A).image (z.knot₂ U s p) ≤ z.knot₂ U s p:= by
 obtain ⟨k,hk,stop⟩:= z.exists_stop hs hp
 obtain ⟨f,e,j⟩:= z.peel_chain p (z.sepBill s p) a
 have flies_next (i): z.FliesB s p .canon .canon (f (i+1)):= by
   obtain ⟨F,hF,m⟩:= (j i).1
   rw [m,Params.liftPow,Plates.FliesB,z.atPrime_mul]
   exact z.flies_cleared (hF.okLocal p) s
 rw [← e]
 have keep: (z.wind₂ s p z.n).image (z.knot₂ U s p) ≤ z.knot₂ U s p:=
   u.ver₂_short hs hp (z.ok_powMat p z.n) (by
     have fe:z.fare p z.n=p.log:=by
      rw [Params.fare,hintCast_hnatCast,mul_comm,mul_div_cancel_right₀ _ z.on_n.1.ne']
     have h:=z.ht_powMat p z.n
     rw [fe] at h
     exact ((z.on_p p hp).mono z.gaps_d.1.le).of_between (z.ht_nonneg _) h)
 refine winddown (lp:=legal_fun fun _ _ h=>
   (((z.legal_wind₂.map (legal_auto s).plot).app (legal_auto p).plot).app ((legalMulN z.n).map h)))
   (lf:=legal_fun fun _ _ h=>
   (((z.legal_branch₂.map (legal_auto s).plot).app (legal_auto p).plot).app ((legal_ieval_const f).map h)))
   hk keep (fun i => z.wind₂ s p (i*z.n)) ?_ ?_ stop
   (fun i => z.branch₂ s p (f i)) ?_
 · rw [zero_mul,z.wind₂_zero hs hp]
 · intro i
   rw [add_one_mul,z.wind₂_add hs hp]
 intro i
 obtain ⟨C,o,r,q⟩:= (j i).2
 have fly: z.FliesB s p .canon .canon (f i):= by
   have cases':=predCases i
   rcases cases' with eq|⟨l,eq⟩
   · rwa [eq,e]
   · rw [eq]; exact flies_next l
 have t:= z.fliesB_mul
   (show z.FliesB s p .canon .canon (z.vert (z.powMat p z.n)) from z.flies_pow ..)
   (flies_next i)
 have c:= z.fliesB_add fly (z.fliesB_neg t)
 rw [q,Params.liftPow,Params.cancelB z.toParams] at c
 have hd:z.d.Mod (z.load (z.sepBill s p)):=by
   have b:=(z.gapBill_fare s p .canon .canon).2.1
   rw [add_sub_cancel_right,Params.toll] at b
   have y:=(le_add_of_nonneg_left (z.fare_nonneg p (z.ratioBill s))).trans b
   have x:=z.fare_nonneg p (z.sepBill s p)
   rw [Params.fare_eq,Params.fare_eq] at y
   rw [Params.fare_eq] at x
   exact (z.mod_gapBill hs hp z.valid_canon z.valid_canon).of_between
     ((mul_nonneg_iff_of_pos_right p.log_pos).mp x) ((mul_le_mul_iff_left₀ p.log_pos).mp y)
 refine ⟨z.branch₂ s p C,u.fly₂_branch hs hp (z.cheap_peel hp hd o r) c,?_⟩
 unfold Plates.branch₂
 rw [q,Params.liftPow,z.atPrime_add,z.breeze.fly₂_add hs hp c t,z.atPrime_mul,
   z.breeze.fly₂_mul hs hp (z.flies_pow ..) (flies_next i),← z.air_power hs hp]
set_option synthInstance.maxSize 2048 in
theorem ver₂ {A} (a: z.OK A) :
  (z.ver₂ s p A).image (z.knot₂ U s p) ≤ z.knot₂ U s p:= by
 rw [← z.air_vertical hs hp a]
 exact u.branch₂ hs hp ((z.okB_vert _).mpr a) (z.fliesV (a.integralAt p) s .canon)
end Sync
end OAI.NumberTheory.RankCircuits.Square
end
end
-- Selected glaze and hi from OAI.NumberTheory.EllipticRank.Rebase.Glaze
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX
open ScaleSeq
namespace Plates
variable (z: Plates true)
set_option synthInstance.maxSize 2048 in
def glaze (U s t p):= (z.lo s t p).image (z.knot U s p .canon)
set_option synthInstance.maxSize 2048 in
theorem legal_glaze: Legal z.glaze:= by unfold glaze; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => Plot.app (Plot.app (Plot.app (Plot.app
  (Hom.legal_image J_3) (Plot.app (Plot.app (Plot.app (legal_Y z J_3) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3)
  (plot_id J_3))))) ‹Plot x_3›) (legal_auto Mode.canon J_3))) (Plot.app (Plot.app (Plot.app (legal_Lens z J_3) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app
  (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))) ‹Plot x_3›)) (Plot.app (Plot.app (Plot.app
  (legal_lo z J_3) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3)
  (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))) ‹Plot x_3›)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_knot z J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app
 (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3)
 (plot_id J_3))))) ‹Plot x_3›) (legal_auto Mode.canon J_3))
set_option synthInstance.maxSize 2048 in
theorem glaze_mono {U V} (i: U ≤ V) (s t p) :
  z.glaze U s t p ≤ z.glaze V s t p:=
 Hom.image_mono _ (z.knot_mono i ..)
end Plates
private lemma height70 {z:Plates true} {s:Slot} {p:HPrime}
  (hs:z.Live s) (hp:z.Has p):s.t*p.log≤z.floorWide:=by
 let g:=z.u.mid (z.u.mid z.basic)
 have l:z.u < g:=z.gaps_slotCap.2.1
 have h:g < z.u.mid z.basic:=z.gaps_slotCap.2.2
 have a:g.Mod z.slotCap:=Scale.le_def.mp (le_refl g)
 have b:=(a.of_between s.t_pos.le hs.2.2).mul ((z.log_mod p hp).mono l.le)
 have u:=OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much.abs_lt
  (Grow.trans_much b (Scale.lt_def.mp h))
 exact (le_abs_self _).trans (u.le.trans (abs_of_pos (zero_lt_one.trans z.gaps_floorWide.1)).le)
namespace Sync
variable {z: Plates true} [Rooted z] {U} (u: Sync z U)
variable {s t p k} (h: z.Pairing s t p k)
include u h
set_option synthInstance.maxSize 2048 in
theorem hi: (z.hi s t p).image (z.knot U t p .canon) = z.glaze U s t p:= by
 have l:= h.low
 have r:= h.high
 have hp:= h.has
 have w:= z.wide_floor.width
 rw [Plates.glaze,← u.ey_eq l hp w (AlmostLE.of_le (height70 l hp)),← u.ey_eq r hp w (AlmostLE.of_le (height70 r hp)),
  ← Hom.image_comp,← Hom.image_comp,z.lo_ey h w]
end Sync
end OAI.NumberTheory.RankCircuits.Square
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
-- Selected terms adapted from Yao Xu, cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX
open ScaleSeq NSA.Transfer NSA.Transfer.Prog NSA.ShelfModel NSA.Lift
open NSA.Pin21 hiding ask ad im
open NSA.Pin25
open FlightRep Filter
open Classical in
private theorem maskEq70 {A B:Obj.{0}} (f:IPred A) (x y:B) (v:A):
  opack (fun w=>if w ∈ f then x else y) v = if v ∈ f then x else y:=by
 apply ipack_apply_of_internal
 obtain ⟨j,U,V,h,k⟩:=pair_rep_hy A B
 obtain ⟨a,F,u⟩:=(rep_arr h (rep_std j Prop)).exists_rep f
 obtain ⟨b,X,q⟩:=(k.reidx a).exists_rep x
 obtain ⟨c,Y,w⟩:=((k.reidx a).reidx b).exists_rep y
 have g:=((h.reidx a).reidx b).reidx c
 have l:=((k.reidx a).reidx b).reidx c
 obtain ⟨z,o⟩:=(rep_arr g l).exists_represented
  (fun i r=>if F (b (c i)) r then X (c i) else Y i)
 refine ⟨z,?_⟩
 funext r
 obtain ⟨d,R,p⟩:=g.exists_rep r
 have t:=rep_truth (rep_ieval (g.reidx d) (rep_std d.stage Prop)
   (((u.reidx b).reidx c).reidx d) p)
 have e:=rep_ieval (g.reidx d) (l.reidx d) (o.reidx d) p
 split
 next s=>
  apply (((q.reidx c).reidx d).eq_iff e).mpr
  filter_upwards [t.mp s] with i a
  exact (if_pos a).symm
 next s=>
  apply ((w.reidx d).eq_iff e).mpr
  filter_upwards [(tr_not _ _ t).mp s] with i a
  exact (if_neg a).symm
namespace Plates
variable (z: Plates true) [Rooted z]
set_option maxHeartbeats 1700000 in
set_option synthInstance.maxSize 2048 in
theorem flies_mask (s p m) (f: IPred (z.k.fin p)): z.Flies s p m m (z.mask f):= by
 classical
 have W:∀ v,z.mask f v = 1 ∨ z.mask f v = 0:=by
   intro v
   unfold Params.mask
   rw [maskEq70]
   split <;> simp
 obtain ⟨j,k,L,q,X,_,_,g,l,b,u,_,_,d⟩:=getL z.toParams p (z.mask f) (z.mask f) (z.mask f)
 have e:=NF.rep_fin g b
 have y:=NF.rep_Gal g
 have h:=NF.rep_mat g l l
 have G:=rep_arr y h
 have o:=rep_iconst y h (NF.rep_matrixOne g l)
 have n:=rep_iconst y h (NF.rep_matrixZero g l l)
 have msk := (tr_all _ _ (fun v=>z.mask f v=1 ∨ z.mask f v=0)
   (fun i v=>X i v=(fun _=>1) ∨ X i v=fun _=>0) e (fun _ r _ a=>by
     have w:=rep_ieval (e.reidx r) (G.reidx r) (u.reidx r) a
     exact tr_or _ _ _ _ (w.eq_iff (o.reidx r)) (w.eq_iff (n.reidx r)))).mp W
 apply z.flies_coherent _ _ le_rfl le_rfl s
 · apply (ol g l b u).mpr
   filter_upwards [msk] with i w v σ x y
   rcases w v with h|h
   · simp only [h,Matrix.one_apply];split <;> simp
   · simp [h]
 · apply (coh g l b u).mpr
   filter_upwards [msk] with i w v σ τ _
   rcases w v with h|h <;> rw [h]
set_option synthInstance.maxSize 2048 in
def count₂ (s p) (i: (NSA.fixed ℕ)):= z.air.fly₂ s p (z.vertical p (z.natMat i))
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1100000 in
theorem legal_count₂: Legal z.count₂:=by
 refine legal_fun fun _ _ s=>plot_fun fun _ r ps p=>plot_fun fun J q x a=>?_
 have v:=p.reindex q
 have g:Plot (fun i=>z.k.nn (x i)):=plot_read _ _ _ (plot_push _ _ (legal_auto _ J) a)
 have u:Plot (fun i=>z.natMat (x i)):=plot_read _ _ _ (plot_push _ _
  (plot_push _ _ (legal_auto _ J) g) (legal_auto (1:z.mat) J))
 have w:Plot (fun i=>z.vert (z.natMat (x i))):=plot_read _ _ _ (plot_push _ _ (legal_auto _ J) u)
 have j:Plot (fun i=>z.k.fin (ps (q i))):=plot_readType _ _ (plot_push _ _ (legal_auto _ J) v)
 refine ((z.air.legal_fly₂.map ((s.reindex r).reindex q)).app v).app ?_
 exact plot_read _ _ _ (plot_push _ _ (plot_push _ _
  (plot_push _ _ (legal_auto _ J) j) (legal_auto _ J)) w)
set_option synthInstance.maxSize 2048 in
theorem flies_nat (s p) (i: (NSA.fixed ℕ)) :
  z.Flies s p .canon .canon (z.vertical p (z.natMat i)):=
 z.fliesV ((z.ok_natMat i).integralAt p) ..
variable {s p} (hs: z.Live s) (hp: z.Has p)
include hs hp
set_option synthInstance.maxSize 2048 in
theorem count₂_one: z.count₂ s p 1 = Hom.id _:= by
 rw [count₂,show z.natMat 1 = 1 by
   rw [Params.natMat,← z.scalar_one]
   congr 1
   obtain ⟨j,K,h⟩:=exists_rep_hy z.k
   exact ((NF.rep_nn h (po _)).eq_iff (NF.rep_fieldOne h)).mpr
    (Eventually.of_forall fun _=>Nat.cast_one),
  z.vertical_one,z.breeze.fly₂_one hs hp]
set_option synthInstance.maxSize 2048 in
theorem count₂_add (i j) :
  z.count₂ s p (i+j) = z.count₂ s p i + z.count₂ s p j:= by
 unfold count₂
 rw [show z.natMat (i+j) = z.natMat i + z.natMat j by
   rw [Params.natMat,Params.natMat,Params.natMat,← z.scalar_add]
   congr 1
   obtain ⟨a,K,A,h,k⟩:=pair_rep_hy z.k i
   obtain ⟨r,B,l⟩:=(rep_std a ℕ).exists_rep j
   have t:=h.reidx r
   exact ((NF.rep_nn t (pa (k.reidx r) l)).eq_iff
    (NF.rep_fieldAdd t (NF.rep_nn t (k.reidx r)) (NF.rep_nn t l))).mpr
    (Eventually.of_forall fun _=>Nat.cast_add ..),
  z.vertical_add,z.breeze.fly₂_add hs hp (z.flies_nat ..) (z.flies_nat ..)]
open OAI.NumberTheory.RankCircuits.HX.Obj
set_option synthInstance.maxSize 2048 in
theorem count₂_stable {i: (NSA.fixed ℕ)} (mi: z.G.Mod i) (U) :
  (z.count₂ s p i).image U ≤ U:= by
 have zero : z.count₂ s p 0 = 0 :=
  by
   simpa only [add_right_inj] using (show z.count₂ s p 1 + z.count₂ s p 0 = z.count₂ s p 1 + 0 by
    rw [← z.count₂_add hs hp,show (1:(NSA.fixed ℕ))+0=1 by exact add_zero _,add_zero])
 have j := Legal.descend (f := fun k => ((z.count₂ s p k).image U).leak U)
  (by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Sub.legal_leak J) (legal_auto (Y₂ z s p) J)) (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_image J) (legal_auto (Y₂ z s p) J)) (legal_auto (Y₂ z s p) J))
     (Plot.app (Plot.app (Plot.app (legal_count₂ z J) (legal_auto s J)) (legal_auto p J)) ‹Plot x›)) (legal_auto U J))) (legal_auto U J)) mi (fun k _ => by
   rw [z.count₂_add hs hp,z.count₂_one hs hp]
   apply leak_pad
   rw [Hom.image_le]
   intro _ x hx
   rw [Hom.mem_preimage, Hom.add_apply, Hom.id_apply]
   exact Sub.mem_sup.mpr ⟨_, Hom.mem_image_of_mem _ hx, _, hx, rfl⟩)
 rw [Sub.leak_eq_zero.mpr (show (z.count₂ s p 0).image U ≤ U by
  rw [zero,Hom.image_le]; intro _ x hx; simp)] at j
 exact Sub.leak_eq_zero.mp (le_antisymm j (Sub.leak_nonneg _ _))
set_option synthInstance.maxSize 2048 in
theorem count₂_inj {i: (NSA.fixed ℕ)} (pos: 0 < i) (mi: z.G.Mod i) :
  (z.count₂ s p i).Injective:= by
 have nn:0≤z.logSize i:=(z.ht_nonneg _).trans (z.ht_natMat i)
 have nn':0≤hlog i:=by
  have y:=mul_nonneg nn z.on_n.1.le
  simpa only [Params.logSize,div_mul_cancel₀ _ z.on_n.1.ne'] using y
 have le: hlog i ≤ i:= by
  obtain ⟨j,I,h⟩:=exists_rep_hy i
  apply (ple (rep_map Real.log (phnat (α:=ℝ) h)) (phnat (α:=ℝ) h)).mpr
  filter_upwards [(plt (pz _) h).mp pos] with t w
  exact Real.log_le_self (by positivity)
 have tiny:z.sharp.Tiny (z.logSize i):=by
  have k:Grow z.sharp.v 1 ((z.T:Hy ℝ)^4):=by simpa using z.bounds.1.grow.pow 4
  have b:Much z.sharp.v (hlog i) (z.n:Hy ℝ):=
    Grow.trans_much ((B35.down mi nn' le).mono z.sharp_ge) (k.trans_much z.on_n.2)
  intro w
  apply b
  simpa only [Params.logSize,one_mul,div_mul_cancel₀ _ z.on_n.1.ne'] using
    Grow.mul w (Grow.refl (z.n:Hy ℝ))
 have small:=B35.bound (a:=z.floorWide+z.logSize i) (b:=z.floorWide) tiny (by rw [add_sub_cancel_left])
 have a: z.Pass z.floorWide z.floorWide (z.natMat i):=
  ⟨z.wide_floor.width,z.wide_floor.width,z.ok_natMat i,
    B35.bound tiny (by rw [add_sub_cancel_left]; exact z.ht_natMat i)⟩
 have onto:= (z.ey₂_wide hs hp z.wide_floor).1.comp
  ((z.vy₂_inj hp a (z.vx_nat_inj a.left a.right pos small)).bijective le_rfl).2
 rw [z.ey₂_vy₂ hs hp a,← z.air_vertical hs hp (z.ok_natMat i)] at onto
 have h: (z.count₂ s p i).Surjective:= by
  intro _ y; obtain ⟨x,rfl⟩:= onto y; exact ⟨_,Hom.comp_apply .. |>.symm⟩
 exact (h.bijective le_rfl).1
set_option synthInstance.maxSize 2048 in
theorem count₂_sub_inj {i j: (NSA.fixed ℕ)} (mi: z.G.Mod i) (mj: z.G.Mod j) (ne: i ≠ j) :
   (z.count₂ s p i - z.count₂ s p j).Injective:= by
 obtain ⟨k,pos,e,h⟩: ∃ k: (NSA.fixed ℕ),0 < k ∧ 0 ≤ (k: (NSA.fixed ℝ)) ∧
     (k: (NSA.fixed ℝ)) ≤ i+j ∧ (i = k+j ∨ j = k+i):= by
   obtain ⟨a,I,J,x,y⟩:=pair_rep_hy i j
   apply (tr_ex (fixed ℕ) (fun _=>ℕ) _ (fun t k=>0 < k ∧ 0 ≤ (k:ℝ) ∧
     (k:ℝ) ≤ I t+J t ∧ (I t = k+J t ∨ J t = k+I t)) (rep_std a ℕ) (by
     intro k r K w
     have u:=x.reidx r
     have v:=y.reidx r
     have g:=phnat (α:=ℝ) w
     refine tr_and _ _ _ _ (plt (pz _) w) ?_
     refine tr_and _ _ _ _ (ple (pz _) g) ?_
     refine tr_and _ _ _ _ (ple g (pa (phnat (α:=ℝ) u) (phnat (α:=ℝ) v))) ?_
     exact tr_or _ _ _ _ (u.eq_iff (pa w v)) (v.eq_iff (pa w u)))).mpr
   filter_upwards [(tr_not _ _ (x.eq_iff y)).mp ne] with t n
   rcases lt_or_gt_of_ne n with w|w
   · exact ⟨J t-I t,by norm_cast; omega⟩
   · exact ⟨I t-J t,by norm_cast; omega⟩
 have r:= z.count₂_inj hs hp pos (B35.down (mi.add mj) e h.1)
 rcases h.2 with h|h <;> rw [h,z.count₂_add hs hp]
 · rwa [add_sub_cancel_right]
 rw [← neg_sub,add_sub_cancel_right]
 intro _ x y eq
 apply r
 simpa using eq
end Plates
end OAI.NumberTheory.RankCircuits.Square
end
end
-- Selected local matrix laws from OAI.NumberTheory.EllipticRank.Rebase.Worlds
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX
open ScaleSeq
namespace Params
variable (z: Params) {p}
open Classical FlightRep NSA.ShelfModel NSA.Transfer NF
set_option synthInstance.maxSize 2048 in
theorem mul_assocL (a b c: z.localMat p): a*b*c = a*(b*c):= by
 obtain ⟨_,_,L,_,X,Y,Z,g,l,m,u,v,w,d⟩:=getL z p a b c
 apply ((loc g l m (loc g l m u v z.finite.out d) w z.finite.out d).eq_iff (loc g l m u (loc g l m v w z.finite.out d) z.finite.out d)).mpr
 apply Filter.Eventually.of_forall
 intro i
 letI:=d i
 letI:=Fintype.ofFinite (L i)
 letI:DecidableEq (L i):=Classical.typeDecidableEq _
 funext x σ
 exact Matrix.mul_assoc (X i x σ) (Y i x σ) (Z i x σ)
set_option synthInstance.maxSize 2048 in
theorem mul_addL (a b c: z.localMat p): a*(b+c) = a*b+a*c:= by
 obtain ⟨_,_,L,_,X,Y,Z,g,l,m,u,v,w,d⟩:=getL z p a b c
 apply ((loc g l m u (addL g l m v w) z.finite.out d).eq_iff (addL g l m (loc g l m u v z.finite.out d) (loc g l m u w z.finite.out d))).mpr
 apply Filter.Eventually.of_forall
 intro i
 letI:=d i
 letI:=Fintype.ofFinite (L i)
 letI:DecidableEq (L i):=Classical.typeDecidableEq _
 funext x σ
 exact Matrix.mul_add (X i x σ) (Y i x σ) (Z i x σ)
end Params
end OAI.NumberTheory.RankCircuits.Square
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX
open NSA Growth Obj
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {X Y Z:C.Obj}
namespace Hom
variable (f:(OAI.NumberTheory.RankCircuits.HX.Hom X Y))
def shadow (A:X.Flag):f.ker.quo.Flag:=f.ker.proj_surjective.push A
def energy (A B:X.Flag):G.R:=(f.shadow A).chordSq (f.shadow B)
theorem legal_shadow:Legal (@shadow G _ C):=by
 refine legal_fun fun _ _ a=>plot_fun fun _ r _ b=>plot_fun fun I u _ d=>?_
 have x:=(a.reindex r).reindex u
 have z:=((Hom.legal_ker.map x).app (b.reindex u)).app d
 have w:=(Sub.legal_quo.map x).app z
 exact (((Hom.Surjective.legal_push.map x).app w).app ((Sub.legal_proj.map x).app z)).app (plot_proof _)
theorem legal_energy:Legal (@energy G _ C):=by
 refine legal_fun fun _ _ a=>plot_fun fun _ r _ b=>plot_fun fun _ u _ d=>
  plot_fun fun _ v _ l=>plot_fun fun I w _ k=>?_
 have x:=(((a.reindex r).reindex u).reindex v).reindex w
 have y:=((b.reindex u).reindex v).reindex w
 have i:=(d.reindex v).reindex w
 have t:=((Hom.legal_shadow.map x).app y).app i
 have z:=(Sub.legal_quo.map x).app (((Hom.legal_ker.map x).app y).app i)
 exact ((Obj.Flag.legal_chordSq.map z).app (t.app (l.reindex w))).app (t.app k)
theorem leak_shadow (A B:X.Flag) (t u) :
  ((f.shadow A).cut t).leak ((f.shadow B).cut u) =
   (f.image (A.cut t)).leak (f.image (B.cut u)):=by
 rw [shadow,shadow,Surjective.cut_push,Surjective.cut_push,leak_image,leak_image,
  preimage_image,preimage_image,Sub.proj_ker]
private theorem pond53 {X Y:C.Obj} {A B:X.Flag} {R S:Y.Flag}
   (h:∀ t u,(A.cut t).leak (B.cut u)≤(R.cut t).leak (S.cut u)):
   A.pondSq B≤R.pondSq S:=by
 unfold Obj.Flag.pondSq Obj.Flag.bleed
 apply Piece.integral_le
 intro t
 rw [Obj.Flag.pond_val,Obj.Flag.pond_val]
 apply Piece.integral_le
 intro u
 rw [Obj.Flag.stainRow_val,Obj.Flag.stainRow_val,Obj.Flag.stain_id,Obj.Flag.stain_id]
 split
 · exact mul_le_mul_of_nonneg_left (h _ _) zero_le_two
 · exact le_rfl
private theorem pondEq53 {X Y:C.Obj} {A B:X.Flag} {R S:Y.Flag}
  (h:∀ t u,(A.cut t).leak (B.cut u)=(R.cut t).leak (S.cut u)):
  A.pondSq B=R.pondSq S:=
 le_antisymm (pond53 (fun t u=>(h t u).le)) (pond53 (fun t u=>(h t u).ge))
private theorem pondZ53 {X:C.Obj} {A B:X.Flag}
  (h:∀ t u,(A.cut t).leak (B.cut u)=0):A.pondSq B=0:=by
 unfold Obj.Flag.pondSq Obj.Flag.bleed
 apply Piece.Layer.left
 intro t
 rw [Piece.zero_val,Obj.Flag.pond_val]
 apply Piece.Layer.left
 intro u
 rw [Piece.zero_val,Obj.Flag.stainRow_val,Obj.Flag.stain_id,h,mul_zero,ite_self]
 rfl
set_option maxHeartbeats 700000 in
theorem energy_comp {g:(OAI.NumberTheory.RankCircuits.HX.Hom Y Z)} (s:f.Surjective) (A B:X.Flag) :
  g.energy (s.push A) (s.push B)=(g.comp f).energy A B:=by
 unfold energy Obj.Flag.chordSq
 apply congrArg₂ (·+·) <;> apply pondEq53 <;> intro t u <;> simp only [leak_shadow,Surjective.cut_push,image_comp]
theorem energy_eq (s:f.Surjective) (A B:X.Flag) :
  f.energy A B=(s.push A).chordSq (s.push B):=by
 unfold energy Obj.Flag.chordSq
 apply congrArg₂ (·+·) <;> apply pondEq53 <;> intro t u <;> simp only [leak_shadow,Surjective.cut_push]
theorem energy_id (A B:X.Flag):(id X).energy A B=A.chordSq B:=by
 have h (u:X.Sub):(id X).image u=u:=by apply Sub.ext; intro; simp [mem_image]
 unfold energy Obj.Flag.chordSq
 apply congrArg₂ (·+·) <;> apply pondEq53 <;> intro t u <;> simp only [leak_shadow,h]
theorem energy_zero (A B:X.Flag):(0:(OAI.NumberTheory.RankCircuits.HX.Hom X Y)).energy A B=0:=by
 have h (u:X.Sub):(0:HX.Hom X Y).image u = ⊥:= by
  apply Sub.ext
  intro
  simp [mem_image,eq_comm]
 unfold energy Obj.Flag.chordSq
 rw [← add_zero (0:G.R)]
 congr 1 <;> apply pondZ53 <;> intro t u <;> simp [leak_shadow,h]
theorem energy_le {f:(OAI.NumberTheory.RankCircuits.HX.Hom X Y)} {g:(OAI.NumberTheory.RankCircuits.HX.Hom X Z)} (h:g.ker≤f.ker) (A B:X.Flag) :
  f.energy A B≤g.energy A B:=by
 unfold energy Obj.Flag.chordSq
 apply add_le_add <;> apply pond53 <;> intro t u <;>
  simp only [leak_shadow,leak_image,preimage_image] <;>
  exact Sub.leak_anti_right _ (sup_le_sup_right h _)
theorem fits_shadow {g:Scale} {A:X.Flag} (h:A.Fits g) :
 (f.shadow A).Fits g:=h.map f.ker.proj_surjective.cutMap
end Hom
end OAI.NumberTheory.RankCircuits.HX
namespace OAI.NumberTheory.RankCircuits.Square.RadialView
open NSA Growth HX HX.Obj
variable {G g:Scale} {κC:HX.Sig G} {C:HX G κC} {X:C.Obj} {P:RadialView X} {a b:(fixed ℝ)}
structure Fired (P:RadialView X) (g:Scale) (A:X.Flag):Prop where
 fits:A.Fits g
 split (t:(fixed ℝ)):P.Split g (A.cut t)
theorem Fired.image {Y:C.Obj} {Q:RadialView Y} {A:X.Flag}
  (h:P.Fired g A) {f:(OAI.NumberTheory.RankCircuits.HX.Hom X Y)} (comm: ∀ t,(Q t).comp f=f.comp (P t))
  (s:f.Surjective):Q.Fired g (s.push A) where
 fits:=h.fits.map s.cutMap
 split t:=by rw [s.cut_push]; exact (h.split _).image comm
theorem Fired.smul {A:X.Flag} (h:P.Fired g A) (f:X.Aut)
 (comm: ∀ t,(P t).comp f.hom=f.hom.comp (P t)) :
 P.Fired g (f • A):=h.image comm f.surjective
private theorem delta53 {U:X.Sub} (h:P.Split g U) (on:P.On a b) (gG:g≤G)
  {l r:Hy ℝ} (al:a≤l) (lr:l≤r):
  AlmostEq (G.res g.v) (((P r).image U).dim-((P l).image U).dim) (((P.slice l r).image U).dim):=by
 have u:=h.dim_slice_add on al lr
 rw [on.slice_left,on.slice_left] at u
 apply (C38.same gG).mpr
 rw [Scale.R.val_sub]
 have v:=AlmostEq.sub (AlmostEq.symm u) (AlmostEq.refl ((P l).image U).dim.val)
 rwa [add_sub_cancel_left] at v
private theorem leak53 {U V:X.Sub} (h:P.Split g U) (k:P.Split g V) (on:P.On a b) (gG:g≤G)
  {l r:Hy ℝ} (al:a≤l) (lr:l≤r):
  AlmostEq (G.res g.v) ((((P r).image U).leak ((P r).image V))-
    (((P l).image U).leak ((P l).image V)))
     (((P.slice l r).image U).leak ((P.slice l r).image V)):=by
 simp only [Sub.leak_eq,← Hom.image_sup]
 rw [sub_sub_sub_comm]
 exact AlmostEq.sub (delta53 (h.sup k) on gG al lr) (delta53 k on gG al lr)
set_option maxHeartbeats 900000 in
private theorem pond53 {A B:X.Flag} (on:P.On a b) (gG:g≤G)
   (x:P.Fired g A) (y:P.Fired g B) {l r:Hy ℝ} (al:a≤l) (lr:l≤r):
   OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (G.res g.v) (((P r).shadow A).pondSq ((P r).shadow B) -
     ((P l).shadow A).pondSq ((P l).shadow B))
     (((P.slice l r).shadow A).pondSq ((P.slice l r).shadow B)):=by
 unfold Obj.Flag.pondSq Obj.Flag.bleed
 rw [← Piece.integral_sub]
 apply Piece.Layer.both
 intro t
 rw [Piece.sub_val,Obj.Flag.pond_val,Obj.Flag.pond_val,Obj.Flag.pond_val,← Piece.integral_sub]
 apply Piece.Layer.both
 intro u
 rw [Piece.sub_val,Obj.Flag.stainRow_val,Obj.Flag.stainRow_val,Obj.Flag.stainRow_val]
 dsimp only [Piece.Layer.Rule.Goal]
 by_cases e:Piece.Layer.bothSmall (G.res g.v) t u
 · right
   refine ⟨?_,e⟩
   simp only [Obj.Flag.stain_id,Hom.leak_shadow]
   split
   · rw [two_mul,two_mul,two_mul,add_sub_add_comm]
     have w:=leak53 (x.split (u+t)) (y.split u) on gG al lr
     exact AlmostEq.add w w
   · rw [sub_self]; exact AlmostEq.refl _
 · left
   have m:=C38.rise gG (B35.selfMod g)
   simp only [(Hom.fits_shadow _ x.fits).stain_eq_zero (Hom.fits_shadow _ y.fits) e m,sub_self]
theorem energy_increment {A B:X.Flag} (on:P.On a b) (gG:g≤G)
  (x:P.Fired g A) (y:P.Fired g B) {l r:(fixed ℝ)} (al:a≤l) (lr:l≤r) :
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (G.res g.v) ((P r).energy A B-(P l).energy A B) ((P.slice l r).energy A B):=by
 unfold Hom.energy Obj.Flag.chordSq
 rw [add_sub_add_comm]
 exact AlmostEq.add (pond53 on gG x y al lr) (pond53 on gG y x al lr)
end OAI.NumberTheory.RankCircuits.Square.RadialView
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth HX HX.Obj Square
open scoped Square.CastFees
namespace Square
open scoped Classical
set_option synthInstance.maxSize 2048 in
def Swatch.frost (M : Swatch) : Swatch where
 atP p := if (M p).IsSep then M p else Mode.sep.twist (M p).shift
 legal := by
  refine legal_fun fun _ _ h => ?_
  have m := M.legal.map h
  refine plot_ite ?_ m ?_
  · exact legal_truth.map (Lift.plot_map₂ (fun x y : Fin 3 => x ≤ y)
     (legal_all Mode.sep.shape).plot (Lift.plot_map Gauge.shape m))
  · exact Lift.plot_map₂ Mode.shiftGauge (legal_all Mode.sep).plot (Lift.plot_map Gauge.shift m)
set_option synthInstance.maxSize 2048 in
theorem Swatch.frost_apply (M : Swatch) (p) :
 M.frost p = if (M p).IsSep then M p else Mode.sep.twist (M p).shift := rfl
set_option synthInstance.maxSize 2048 in
theorem Swatch.frost_sep (M : Swatch) (p) : (M.frost p).IsSep := by
 rw [M.frost_apply]; split
 · assumption
 · simp [Mode.IsSep]
namespace Station
open Params Chassis Sheets Plates Trial Factory
variable {z : Station} {M : Swatch}
set_option synthInstance.maxSize 2048 in
theorem Worn.frost (h : z.Worn M) : z.Worn M.frost := by
 intro p hp
 rw [Swatch.frost_apply]
 split
 · exact h p hp
 · exact z.valid_sep.twist (h p hp)
variable (z : Station) {s : Slot}
set_option synthInstance.maxSize 2048 in
theorem under_frost (s : Slot) (M : Swatch) : z.Under s M M.frost := by
 intro p hp
 rw [Swatch.frost_apply]
 split
 · exact z.sub_refl ..
 next e =>
   exact z.sub_shape (by simpa using (not_le.mp e).le) (by simp) _ _
private theorem frostCost39 (s : Slot) (N : Swatch) :
  Legal (fun p => z.cost s p (N p)) :=
 legal_fun fun _ _ h => ((z.legal_cost.map (legal_all s).plot).app h).app (N.legal.map h)
set_option synthInstance.maxSize 2048 in
theorem index_frost (hs : z.Live s) (hm : z.Worn M) :
   z.index s M.frost - z.index s M ≤ z.G.res (s.t * s.nu * z.ash / 2) := by
 refine le_trans ?_ (z.index_sep hs)
 unfold index
 rw [← Scale.sumOn_sub (G := z.G) z.primes]
 · have sub39 : Legal (fun p => z.cost s p (M.frost p) - z.cost s p (M p)) :=
     legal_fun fun _ _ h => (Scale.legal_sub.map ((frostCost39 z s M.frost).map h)).app ((frostCost39 z s M).map h)
   refine Scale.sumOn_mono (G := z.G) z.primes sub39 (frostCost39 z s Swatch.sep) fun p hp => ?_
   rw [Swatch.sep_at,Swatch.frost_apply]
   split
   · rw [sub_self,← z.cost_canon hs hp]
     exact z.cost_mono hs hp z.valid_canon z.valid_sep (z.under_sep s p hp)
   · rw [z.cost_twist hs hp z.valid_sep (hm p hp)]
     linarith only [(z.cost_bounds hs hp (hm p hp)).1]
 all_goals first | exact frostCost39 z s M.frost | exact frostCost39 z s M
variable {x y : (fixed ℝ)}
set_option synthInstance.maxSize 2048 in
def frostFee (s : Slot) :=
 6 * z.tax s + s.t * s.nu * z.ash / 2
set_option synthInstance.maxSize 2048 in
theorem legal_frostFee : Legal z.frostFee := by
 refine legal_fun fun _ _ hs => ?_
 have h := Lift.plot_map Stamp.toBand hs
 have a := Lift.plot_map Band.a h
 have b := Lift.plot_map Band.b h
 have w := Lift.plot_map Stamp.t hs
 have nu := PV.mul w (PV.sub (PV.inv a) (PV.inv b))
 exact PV.add (PV.mul (legal_all (6:Hy ℝ)).plot (z.legal_tax.map hs))
  (PV.div (PV.mul (PV.mul w nu) (legal_all z.ash).plot) (legal_all (2:Hy ℝ)).plot)
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 750000 in
theorem slot_frost (hs : s.Mod z.u) (hx : z.u.Mod x) (hy : z.u.Mod y)
  (hm : z.Worn M) {A} (ha : z.OkB A)
  (w : OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (z.u.v) (x + z.htB A) (y)) :
  (z.slot s x M).Budget z.u (z.slot s y M) (z.br s A) (z.frostFee s) := by
 have ls : z.Live s := z.live hs
 have i := z.under_frost s M
 have k : z.Route s M M.frost A := fun p hp =>
  z.flies_from_sub (z.flies_sep (ha.okLocal p) le_rfl (M.frost_sep p) le_rfl s) (i p hp)
 have a := z.slot_br hs hx hy hm hm.frost ha w k
 have b := (z.slot_shrink ls y hm hm.frost i).budget (σ := z.u) z.ur35
 have c := b.reverse.comp a
 rw [Hom.id_comp,zero_add] at c
 apply c.relax
 unfold frostFee
 have m : z.G.Mod (s.t * s.nu * z.ash / 2) := by
  have a := (hs.2.2.mul (Slot.nu35 hs)).mul z.ash_bounds.2
  rw [div_eq_mul_inv]
  exact a.mono z.ug35 |>.mul (z.G.mod_one.of_between (by norm_num) (by norm_num))
 refine B35.plus (B35.le le_rfl) ?_
 apply B35.cancel (z.slot_vol ls hy hm.frost) (z.slot_vol ls hy hm)
 rw [add_sub_add_left_eq_sub,← Scale.R.val_sub]
 exact B35.resLe z.ug35 m (z.index_frost ls hm)
end Station
end Square
namespace SQ.Setup
variable [PlaceAPI]
variable {z : Station} (k : Setup z) {s : Slot} {x y : (fixed ℝ)} {M : Swatch}
set_option synthInstance.maxSize 2048 in
theorem slot_frost (hs : s.Mod z.u) (hx : z.u.Mod x) (hy : z.u.Mod y)
  (hm : k.Ready M) {A} (ha : z.OkB A)
  (w : OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (z.u.v) (x + z.htB A) (y)) :
  (k.slot s x M).Budget z.u (k.slot s y M) (z.br s A) (z.frostFee s) := by
 have low := z.priceB_nonneg A
 have cheap : z.CheapB A := by
  have e : z.u.Mod (z.priceB A) := by
   apply B35.bounded z.u.mod_zero (hy.sub hx) (B35.le low)
   exact B35.move w (by linarith only [z.priceB_le ha])
  exact e.mono z.gaps_d.1.le
 have b : z.r.Mod (z.frostFee s) := by
  have cost : z.u.Mod (z.tax s) := (B35.unif (B35.plusTwo z.bound_K0.2) z.u).mul (Slot.self35 hs)
  have six : z.u.Mod 6 := by
   have t := B35.twoMod z.u
   convert (t.add t).add t using 1
   norm_num
  have ash := (hs.2.2.mul (Slot.nu35 hs)).mul z.ash_bounds.2
  unfold Square.Station.frostFee
  rw [div_eq_mul_inv]
  exact ((six.mul cost).add (ash.mul (z.u.mod_one.of_between (by norm_num) (by norm_num)))).mono z.ur35
 refine k.copy_bill (k.compatible_br (z.live hs) x y hm hm cheap ?_)
  (z.slot_frost hs hx hy hm.worn ha w) b
 exact fun p hp => z.flies_coherent (ha.okLocal p)
  (z.coherent_unram hp.unram _) le_rfl le_rfl s
end SQ.Setup
end OAI.NumberTheory.RankCircuits
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Pas
open NSA Growth Square
open Igneous Igneous.Freeze
open Classical
open NSA.Pin21
def fleck {S : Obj.{0}} (p : HPrime) (k : (Arr S (fixed ℤ))) : (Arr S (fixed ℤ)) :=
 by
  refine (Pin21.im (Pin21.ad (Pin21.ad (Pin21.ad Pin21.start S) k) p) _).pick ?_
  rintro ⟨⟨⟨_,S⟩,k⟩,p⟩
  exact fun i=>k i % (p.val:ℤ)
def fleckStep {S : Obj.{0}} (p : HPrime) (k : (Arr S (fixed ℤ))) :=
 fleck p (drive • k)
namespace Compression
variable {S : Obj.{0}} {m : (fixed ℕ)}
open NSA.Pin21
def smallAxis (x:HP S (HFin (2*m))):HP S (HFin m):=
 hpSub x (by refine (im (ad start m) _).pick ?_;rintro ⟨_,m⟩;exact Port.half m)
def bit (x:HP S (HFin (2*m))):HP S (fixed Bool):=
 hpSub x (by refine (im (ad start m) _).pick ?_;rintro ⟨_,m⟩;exact Port.coin m)
def bitShift (x : HP S (HFin (2*m))) : (Arr S (fixed ℤ)) := by
 refine (im (ad (ad (ad start S) m) x) _).pick ?_
 rintro ⟨⟨⟨_,S⟩,m⟩,x⟩
 exact Port.coinCut x
def denMatrix (S : Obj.{0}) (m : (fixed ℕ)) : zMat S := by
 refine (im (ad (ad start S) m) _).pick ?_
 rintro ⟨⟨_,S⟩,m⟩
 exact Port.denMatrix S m
variable {z : Archive} (T : Torch z) (p : HPrime)
lemma sound (ht : TestPrime z.E p) :
  ∀ k σ q, UnitOver p (tilt T.c T.y σ k q) := by
 intro k σ q
 obtain ⟨i⟩ := (inferInstance : Nonempty z.Spect)
 simpa only [T.rock_apply,iconst_apply] using T.rock_cooled ht (iconst _ k) σ i q
def cast (u : Swarm z) : z.main.localMat p :=
 z.main.atPrime p (T.branch u)
lemma cast_ok (ht : TestPrime z.E p) {u} (hu : Cooled p u) :
  z.main.OkLocal (cast T p u) :=
 (hu.unitLocal T ht).1
def flaw (x : HP z.Spect (HFin m)) (t : Steps z) : z.main.localMat p :=
 let E := z.hitch p (hpShift x t)
 cast T p ((T.rock (fleckStep p (hpNode x + t)))⁻¹) *
  E * cast T p (T.rock (fleckStep p (hpNode x))) - E
lemma flaw_ok (ht : TestPrime z.E p) (x : HP z.Spect (HFin m)) (t : Steps z) :
  z.main.OkLocal (flaw T p x t) :=
 .sub (.mul (.mul (cast_ok T p ht (T.rock_cooled ht _).inv)
  (z.hitch_ok _ _)) (cast_ok T p ht (T.rock_cooled ht _))) (z.hitch_ok _ _)
section
open EC
variable {E : Env} {J : Job E}
variable {S I : Type} {m : ℕ}
private def batch (p : Nat.Primes) (c : ℕ) (y : Dot E → Z)
  (σ : J.Gal) (a k : ℤ) : Keys.Board J → J.K :=
 Keys.tilt J c y σ ((a • k) % (p.val : ℤ))
private def mix [Fintype (S × I)] (A : Keys.Action J I)
  (p : Nat.Primes) (c : ℕ) (y : Dot E → Z) (σ : J.Gal) (a : ℤ)
  (x : Port S (Fin m)) (t : S → ℤ) :=
 let R := batch p c y σ a
 let D := strandZ I J.K (x.vary fun s => shiftM m (t s))
 bundle (fun s => Keys.mat A ((R ((x.get s : ℤ)+t s))⁻¹)) *
  D * bundle (fun s => Keys.mat A (R (x.get s))) - D
private lemma finite_compress (p : Nat.Primes) (ht : J.Test p)
   (f : Finite S) (r : Finite I) [ft : Fintype (S × I)]
   (x : Port S (Fin (2*m))) (t : ℤ) (e : ℕ) (h : p.val * e ≤ m+1)
   (a : ℤ) (c : ℕ) (y : Dot E → Z) (A : Keys.Action J I)
   (hs : ∀ k σ q, Keys.tilt J c y σ k q ≠ 0 ∧
    ∀ w : FinEmb J.K p, ‖w (Keys.tilt J c y σ k q)‖ = 1) :
   ∃ B C : Matrix S S ℤ, ∀ v : FinEmb J.K p, ∀ σ : J.Gal,
    clipMat (verticalAt v σ) e
     (strandZ I J.K (Port.denMatrix S (2*m)) * mix A p c y σ a x (fun _ => t)) =
    clipMat (verticalAt v σ) e
     (strandZ I J.K B * mix A p c y σ a (x.sub (Port.half m)) x.coinCut * strandZ I J.K C) := by
 let := Fintype.ofFinite S
 let := Fintype.ofFinite I
 obtain rfl : ft = instFintypeProd S I := Subsingleton.elim ..
 obtain ⟨B,C,g⟩ := Port.clip_sieve_eq (I := I) (K := J.K) p x t e h
 refine ⟨B,C,fun v σ => ?_⟩
 let R := batch p c y σ a
 have pr : Function.Periodic R p.val := fun k => by
   unfold R batch
   simp only [smul_eq_mul, mul_add, Int.add_mul_emod_self_right]
 refine g (verticalAt v σ) (fun k => Keys.mat A (R k)) (fun k => Keys.mat A (R k)⁻¹)
   ?_ ?_ (pr.comp (Keys.mat A)) (pr.comp (fun u => Keys.mat A u⁻¹)) ?_
 · intro k i j
   rw [tin_iff]
   exact Keys.floor_mat _ ht _ (fun q => ((hs _ _ _).2 _).le) ..
 · intro k i j
   rw [tin_iff]
   refine Keys.floor_mat _ ht _ (fun q => ?_) ..
   rw [Pi.inv_apply,map_inv₀,norm_inv]
   exact le_of_eq (by unfold R batch; rw [(hs _ _ _).2,inv_one])
 · intro k
   rw [Keys.mat_comm]
   exact Keys.mat_inv_right _ _ (fun q => (hs _ _ _).1)
end
section
open EC NSA.Transfer NSA.Transfer.Prog NSA.ShelfModel NSA.Pin27 NF FlightRep Filter
variable {j:Stage} {s i:Sample→Type} {S I:NSA.Obj.{0}}
 {K:Sample→StationField} {k:NF} {q:Sample→Nat.Primes} {p:HPrime}
 {b:Sample→ℕ} {m:Hy ℕ}
set_option maxHeartbeats 700000 in
private lemma rz35 (hs:Rep j S s):Rep j (zMat S) (fun r=>Matrix (s r) (s r) ℤ):=by
 unfold zMat HMatrix Pin21.obj
 exact rep_readType _ _ _ _ (model₂ hs hs)
set_option maxHeartbeats 700000 in
private lemma rstrand35 {D:k.mat S S} {d:∀r,Matrix (s r) (s r) (K r).K}
  (hk:Rep j k K) (hs:Rep j S s) (hi:Rep j I i) (hd:Rep j D d):
  Rep j (k.strand I D) (fun r=>strand (i r) (d r)):=by
 unfold NF.strand Pin21.Image.pick
 exact rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (model₂ hk hs) hi) hd)
set_option maxHeartbeats 700000 in
private lemma rh35 {D:zMat S} {d:∀r,Matrix (s r) (s r) ℤ}
  (hk:Rep j k K) (hs:Rep j S s) (hi:Rep j I i) (hd:Rep j D d):
  Rep j (k.hawser I D) (fun r=>strandZ (i r) (K r).K (d r)):=by
 unfold NF.hawser
 refine rstrand35 (d:=fun r=>icast (K r).K (d r)) hk hs hi ?_
 unfold Pin21.Image.pick
 exact rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (model₂ hk hs) hd)
private lemma rd35 (hs:Rep j S s) (hm:Rep j m b):
  Rep j (denMatrix S m) (fun r=>Port.denMatrix (s r) (b r)):=by
 unfold denMatrix Pin21.Image.pick
 exact rep_read _ _ _ _ _ _ _ (model₂ hs hm)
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
private lemma rf35 {t:Arr S (fixed ℤ)} {u:∀r,s r→ℤ} {a:Sample→ℤ}
  (hs:Rep j S s) (hp:Rep j p q) (ha:Rep j drive a) (hu:Rep j t u):
  Rep j (fleckStep p t) (fun r l=>(a r • u r l) % ((q r).val:ℤ)):=by
 have g:=rep_arrLift hs (fun x y:ℤ=>x • y) (rep_iconst hs (rep_std _ ℤ) ha) hu
 unfold fleckStep fleck Pin21.Image.pick
 exact rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (model hs) g) hp)
private lemma rt35 {Z:Station} {A B:Z.localMat p} {a d:∀r,Box (K r) (s r) (q r)}
  (hk:Rep j Z.k K) (hs:Rep j Z.L s) (hp:Rep j p q) (he:Rep j m b)
  (ha:Rep j A a) (hd:Rep j B d):Tr j (Z.MatchTint m A B) (fun r=>∀ v σ,
   clipMat (verticalAt v σ) (b r) (a r v σ)=clipMat (verticalAt v σ) (b r) (d r v σ)):=by
 unfold Station.MatchTint
 exact tr_readProp _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
  (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (model₂ hk hp) hs) ha) hd) he)
private lemma sub35 {L:NSA.Obj.{0}} {U V:Arr (k.fin p) (Arr k.Gal (k.mat L L))}
  {u v:∀r,Box (K r) (s r) (q r)}
  (hk:Rep j k K) (hl:Rep j L s) (hp:Rep j p q) (hu:Rep j U u) (hv:Rep j V v):
  Rep j (U-V) (fun r=>u r-v r):=by
 change Rep j (locSub k (k.fin p) k.Gal L U V) _
 exact rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
  (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (model₂ hk (rep_fin hk hp)) (rep_Gal hk)) hl) hu) hv)
private lemma mul35 {Z:Station} {U V:Z.localMat p}
  {u v:∀r,Box (K r) (s r) (q r)}
  (hk:Rep j Z.k K) (hl:Rep j Z.L s) (hp:Rep j p q)
  (f:∀r,Finite (s r)) (hu:Rep j U u) (hv:Rep j V v):
  Rep j (U*V) (fun r=>prod (K r) (s r) (q r) (f r) (u r) (v r)):=
 loc hk hl hp hu hv Z.finite.out f
variable {J:Sample→EC.Job z.E} {a:Sample→ℤ} {c:Sample→ℕ}
 {y:Sample→Dot z.E→Z} {D:∀r,Keys.Action (J r) (i r)}
private lemma rk35 (hj:Rep j (job z.E) J):
  Rep j z.k (fun r=>Igneous.Job.nf (J r)):=by
 exact rep_read _ (fun _=>StationField) (fun t:Root (EC.Job z.E)=>Igneous.Job.nf t.2)
  _ (fixed StationField) (fits _ _ _ _ _ _ (model hj) (rep_std _ StationField)) _ (model hj)
private lemma rhit35 {A:zMat z.Spect} {d:∀r,Matrix (s r) (s r) ℤ}
  (hj:Rep j (job z.E) J) (hs:Rep j z.Spect s) (hi:Rep j (Rest z) i)
  (hp:Rep j p q) (h:Rep j A d):
  Rep j (z.hitch p A) (fun r (_:FinEmb (J r).K (q r)) (_:(J r).Gal)=>strandZ (i r) (J r).K (d r)):=by
 have hk:=rk35 hj
 have g:=rep_Gal hk
 have l:=rep_prod hs hi
 have w:=rep_mat hk l l
 exact rep_iconst (rep_fin hk hp) (rep_arr g w) (rep_iconst g w (rh35 hk hs hi h))
private lemma rbranch35 {w:Swarm z} {W:∀r,(J r).Gal→s r→Keys.Board (J r)→(J r).K}
  (hj:Rep j (job z.E) J) (hs:Rep j z.Spect s) (hi:Rep j (Rest z) i)
  (hD:Rep j T.keys D) (hw:Rep j w W):
  Rep j (T.branch w) (fun r σ=>bundle (fun l=>Keys.mat (D r) (W r σ l))):=by
 unfold Torch.branch Pin21.Image.pick
 exact rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
  (models_push _ _ _ _ _ _ _ (model₂ hj hs) hi) hD) hw)
section
open NSA.Pin21
private def tone35 {E:EC.Env} (c:Hy ℕ) (y:Strings E) (σ:(field E).Gal) (k:Hy ℤ):Wave E:=by
 refine (im (ad (ad (ad (ad (ad start (job E)) c) y) σ) k) _).pick ?_
 rintro ⟨⟨⟨⟨⟨_,J⟩,c⟩,y⟩,σ⟩,k⟩
 exact Keys.tilt J c y σ k
set_option maxHeartbeats 1100000 in
private lemma tone_eq35 {E:EC.Env} (c:Hy ℕ) (y:Strings E) (σ:(field E).Gal) (k:Hy ℤ):
  tilt c y σ k=tone35 c y σ k:=by
 let q:Strings E:=by
  refine (im (ad (ad start y) k) _).pick ?_
  rintro ⟨⟨_,y⟩,k⟩
  exact k • y
 have a:k • y=q:=by
  apply arr_ext;intro i;rw [grid_smul]
  refine (ask (ad (ad (ad start y) k) i) _).use ?_
  rintro ⟨⟨⟨_,y⟩,k⟩,i⟩;rfl
 unfold tilt
 rw [a]
 apply arr_ext;intro u
 rw [NF.row_mul]
 exact (askM (ad (ad (ad (ad (ad (ad start (job E)) c) y) σ) k) u) _).use fun _=>rfl
end
set_option maxHeartbeats 2400000 in
private lemma rton35 {E:EC.Env} {j:Stage} {J:Sample→EC.Job E}
  {c:Hy ℕ} {y:Strings E} {σ:(field E).Gal} {n:Hy ℤ}
  {d:Sample→ℕ} {w:Sample→Dot E→Z} {g:∀i,(J i).Gal} {a:Sample→ℤ}
  (hj:Rep j (job E) J) (hc:Rep j c d) (hy:Rep j y w) (hg:Rep j σ g) (ha:Rep j n a):
  Rep j (tone35 c y σ n) (fun i=>Keys.tilt (J i) (d i) (w i) (g i) (a i)):=by
 let C:=ad (ad (ad (ad (ad start (job E)) c) y) σ) n
 have ht:C.valid j (fun i=>⟨⟨⟨⟨⟨(),J i⟩,d i⟩,w i⟩,g i⟩,a i⟩):=⟨⟨⟨⟨⟨rfl,hj⟩,hc⟩,hy⟩,hg⟩,ha⟩
 unfold tone35 Pin21.Image.pick
 exact rep_read _ _ _ _ _ _ _ (C.sound ht)
private lemma rarr35 {f:Arr S I} {F:∀r,s r→i r}
  (hs:Rep j S s) (hi:Rep j I i)
  (h:∀ (x:S) (r:Reidx j) (y:∀l,s (r l)), Rep r.stage x y →
   Rep r.stage (f x) (fun l=>F (r l) (y l))):Rep j f F:=by
 obtain ⟨g,hg⟩:=(rep_arr hs hi).exists_represented F
 have e:f=g:=by
  apply arr_ext;intro x
  obtain ⟨r,y,hy⟩:=hs.exists_rep x
  exact (h x r y hy).unique (rep_ieval (hs.reidx r) (hi.reidx r) (hg.reidx r) hy)
 rw [e];exact hg
open NSA.Pin21 in
private lemma rboard35 (hj:Rep j (job z.E) J):
  Rep j (Freeze.Sensor z.E) (fun r=>Keys.Board (J r)):=
 (im (ad start (job z.E)) (Freeze.Sensor z.E)).val.get (s:=fun r=>⟨(),J r⟩) ⟨rfl,hj⟩
set_option maxHeartbeats 850000 in
private lemma rr35 {t:Steps z} {u:∀r,s r→ℤ}
  (hj:Rep j (job z.E) J) (hs:Rep j z.Spect s) (hc:Rep j T.c c) (hy:Rep j T.y y)
  (hu:Rep j t u):Rep j (T.rock t) (fun r (σ:(J r).Gal) l=>Keys.tilt (J r) (c r) (y r) σ (u r l)):=by
 have k:=rk35 hj
 have w:=rep_arr (rboard35 hj) (rep_K k)
 refine rarr35 (rep_Gal k) (rep_arr hs w) ?_
 intro σ v g hg
 refine rarr35 (hs.reidx v) (w.reidx v) ?_
 intro l d x hx
 rw [T.rock_apply,tone_eq35]
 have a:=((hj.reidx v).reidx d)
 have b:=((hc.reidx v).reidx d)
 have y1:=((hy.reidx v).reidx d)
 have n:=rep_ieval ((hs.reidx v).reidx d) (rep_std _ ℤ) ((hu.reidx v).reidx d) hx
 exact rton35 a b y1 (hg.reidx d) n
set_option maxHeartbeats 850000 in
private lemma ri35 {t:Swarm z} {u:∀r,(J r).Gal→s r→Keys.Board (J r)→(J r).K}
  (hj:Rep j (job z.E) J) (hs:Rep j z.Spect s) (hu:Rep j t u):
  Rep j t⁻¹ (fun r σ l=>(u r σ l)⁻¹):=by
 have k:=rk35 hj
 have g:=rep_Gal k
 have a:=rboard35 hj
 have b:=rep_K k
 have w:=rep_arr a b
 have m:=rep_arr hs w
 refine rarr35 g m ?_
 intro σ v x hx
 have y:=rep_ieval (g.reidx v) (m.reidx v) (hu.reidx v) hx
 refine rarr35 (hs.reidx v) (w.reidx v) ?_
 intro l d e he
 have t1:=rep_ieval ((hs.reidx v).reidx d) ((w.reidx v).reidx d) (y.reidx d) he
 have a1:=(a.reidx v).reidx d
 have b1:=(b.reidx v).reidx d
 refine rarr35 a1 b1 ?_
 intro q f h hh
 rw [NF.stack_inv,NF.rows_inv,NF.row_inv]
 exact rep_fieldInv (((k.reidx v).reidx d).reidx f)
  (rep_ieval (a1.reidx f) (b1.reidx f) (t1.reidx f) hh)
set_option maxHeartbeats 1300000 in
private lemma rmix35 {x:HP z.Spect (HFin m)} {X:∀r,Port (s r) (Fin (b r))}
  {t:Steps z} {u:∀r,s r→ℤ}
  (hj:Rep j (job z.E) J) (hs:Rep j z.Spect s) (hi:Rep j (Rest z) i)
  (hp:Rep j p q) (hc:Rep j T.c c) (hy:Rep j T.y y)
  (hD:Rep j T.keys D) (ha:Rep j drive a) (hm:Rep j m b) (hx:Rep j x X) (hu:Rep j t u)
  (f:∀r,Finite (s r × i r)):
  Rep j (flaw T p x t) (fun r (_:FinEmb (J r).K (q r)) (σ:(J r).Gal)=>
    letI:=f r
    letI:=Fintype.ofFinite (s r × i r)
    mix (D r) (q r) (c r) (y r) σ (a r) (X r) (u r)):=by
 have hk:=rk35 hj
 have l:Rep j z.main.L (fun r=>s r × i r):=rep_prod hs hi
 have g:=rep_Gal hk
 have w:=rep_arr g (rep_mat hk l l)
 have v:=rep_fin hk hp
 have n:=rn35 hs hm hx
 have b1:=rf35 hs hp ha (rep_arrLift hs (fun x y:ℤ=>x+y) n hu)
 have b2:=rf35 hs hp ha n
 have y1:=rep_iconst v w (rbranch35 T hj hs hi hD (ri35 hj hs (rr35 T hj hs hc hy b1)))
 have y2:=rep_iconst v w (rbranch35 T hj hs hi hD (rr35 T hj hs hc hy b2))
 have h:=rhit35 hj hs hi hp (rs35 hs hm hx hu)
 unfold flaw
 have m1:=mul35 (Z:=z.main) hk l hp f y1 h
 exact sub35 hk l hp (mul35 (Z:=z.main) hk l hp f m1 y2) h
private lemma uv35 {x:k.K} {d:∀r,(K r).K} (h:Rep j k K) (l:Rep j x d) (w:Rep j p q):
   Tr j (UnitOver p x) (fun r=>d r≠0 ∧ ∀v:FinEmb (K r).K (q r),‖v (d r)‖=1):=by
 let e:=models_push _ (fun _=>Nat.Primes) _ _ p _ q (extModel (F:=StationField.K) h l) w
 apply tr_and _ _ _ _
 · exact tr_not _ _ (l.eq_iff (NF.rep_fieldZero h))
 exact tr_readProp _ (fun t:Σ _:Pin27.Ext StationField.K,Nat.Primes=>
   ∀v:FinEmb t.1.1.2.K t.2,‖v t.1.2‖=1) _ _ e
set_option maxHeartbeats 720000 in
private lemma unit35 (hj:Rep j (job z.E) J) (hc:Rep j T.c c) (hy:Rep j T.y y) (hp:Rep j p q)
  (ht:TestPrime z.E p):∀ᶠ i in base j, ∀k σ w,
  Keys.tilt (J i) (c i) (y i) σ k w ≠ 0 ∧
  ∀ v:FinEmb (J i).K (q i), ‖v (Keys.tilt (J i) (c i) (y i) σ k w)‖=1:=by
 have h:∀ k σ w,UnitOver p (tone35 T.c T.y σ k w):=by
  intro k σ w;rw [← tone_eq35];exact sound T p ht k σ w
 let P (i:Sample) k σ w:=Keys.tilt (J i) (c i) (y i) σ k w ≠ 0 ∧
  ∀v:FinEmb (J i).K (q i),‖v (Keys.tilt (J i) (c i) (y i) σ k w)‖=1
 refine (tr_all _ _ (fun k=>∀σ w,UnitOver p (tone35 T.c T.y σ k w))
  (fun i k=>∀σ w,P i k σ w) (rep_std j ℤ) ?_).mp h
 intro n r a ha
 refine tr_all _ _ _ (fun i σ=>∀w,P (r i) (a i) σ w) ((rep_Gal (rk35 hj)).reidx r) ?_
 intro σ u b hb
 have k:=(hj.reidx r).reidx u
 have o:=rboard35 k
 have e:=rton35 k ((hc.reidx r).reidx u) ((hy.reidx r).reidx u) hb (ha.reidx u)
 refine tr_all _ _ _ (fun i=>P (r (u i)) (a (u i)) (b i)) o ?_
 intro w t d hd
 have v:=(rk35 k).reidx t
 exact uv35 v (rep_ieval (o.reidx t) (rep_K v) (e.reidx t) hd) (((hp.reidx r).reidx u).reidx t)
private def half35 (m:Hy ℕ):HP (HFin (2*m)) (HFin m):=by
 refine (im (ad start m) _).pick ?_
 rintro ⟨_,m⟩
 exact Port.half m
private lemma halfR35 (hm:Rep j m b):
  Rep j (half35 m) (fun r=>Port.half (b r)):=by
 unfold half35 Pin21.Image.pick
 exact rep_read _ _ _ _ _ _ _ (model hm)
set_option maxHeartbeats 480000 in
private lemma rhalf35 {x:HP S (HFin (2*m))} {X:∀r,Port (s r) (Fin (2*b r))}
  (hs:Rep j S s) (hm:Rep j m b) (hx:Rep j x X):
  Rep j (smallAxis x) (fun r=>(X r).sub (Port.half (b r))):=by
 have w:Rep j (2*m:Hy ℕ) (fun r=>2*b r):=Lift.rep_map₂ (· * ·) (rep_std _ (2:ℕ)) hm
 change Rep j (hpSub x (half35 m)) _
 unfold hpSub Pin21.Image.pick
 exact rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
  (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (model₂ hs (rep_hfin w)) (rep_hfin hm)) hx)
  (halfR35 hm))
private lemma rbit35 {x:HP S (HFin (2*m))} {X:∀r,Port (s r) (Fin (2*b r))}
  (hs:Rep j S s) (hm:Rep j m b) (hx:Rep j x X):
  Rep j (bitShift x) (fun r=>(X r).coinCut):=by
 unfold bitShift Pin21.Image.pick
 exact rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (model₂ hs hm) hx)
private lemma rle35 {e:Hy ℕ} {d:Sample→ℕ} (hp:Rep j p q) (he:Rep j e d) (hm:Rep j m b):
  Tr j (p.nat * e ≤ m+1) (fun r=>(q r).val * d r ≤ b r+1):=
 predRep₂ (· ≤ ·) (Lift.rep_map₂ (· * ·) (Lift.rep_map (fun p:Nat.Primes=>p.val) hp) he)
  (Lift.rep_map₂ (· + ·) hm (rep_std _ (1:ℕ)))
private def eql35 (r:Sample) (J:Sample→EC.Job z.E) (s i:Sample→Type) (q:Sample→Nat.Primes)
  (b:Sample→ℕ) (f:∀r,Finite (s r × i r))
  (L M:∀r,Box (Igneous.Job.nf (J r)) (s r × i r) (q r))
  (A B:Matrix (s r) (s r) ℤ):Prop:=
 letI:=f r
 letI:=Fintype.ofFinite (s r × i r)
 ∀ v σ, clipMat (verticalAt v σ) (b r) (L r v σ)=clipMat (verticalAt v σ) (b r)
  (strandZ (i r) (J r).K A * M r v σ * strandZ (i r) (J r).K B)
set_option maxHeartbeats 1200000 in
private lemma rex35 {U V:z.main.localMat p} {L M:∀r,Box (Igneous.Job.nf (J r)) (s r × i r) (q r)}
  (hj:Rep j (job z.E) J) (hs:Rep j z.Spect s) (hi:Rep j (Rest z) i)
  (hp:Rep j p q) (he:Rep j m b) (hU:Rep j U L) (hV:Rep j V M)
  (f:∀r,Finite (s r × i r)):
  Tr j (∃ A B,z.main.MatchTint m U (z.hitch p A * V * z.hitch p B))
   (fun r=>∃ A B,eql35 (z:=z) r J s i q b f L M A B):=by
 refine tr_ex _ _ _ (fun r A=>∃ B,eql35 (z:=z) r J s i q b f L M A B) (rz35 hs) ?_
 intro A u a ha
 refine tr_ex _ _ _ (fun r B=>eql35 (z:=z) (u r) J s i q b f L M (a r) B) ((rz35 hs).reidx u) ?_
 intro B v d hd
 have j1:=(hj.reidx u).reidx v
 have s1:=(hs.reidx u).reidx v
 have i1:=(hi.reidx u).reidx v
 have p1:=(hp.reidx u).reidx v
 have k1:=rk35 j1
 have l:=rep_prod s1 i1
 have r:=rhit35 j1 s1 i1 p1 (ha.reidx v)
 have t:=rhit35 j1 s1 i1 p1 hd
 have w:=mul35 (Z:=z.main) k1 l p1 (fun r=>f (u (v r))) r ((hV.reidx u).reidx v)
 exact rt35 (Z:=z.main) k1 l p1 ((he.reidx u).reidx v) ((hU.reidx u).reidx v)
  (mul35 (Z:=z.main) k1 l p1 (fun r=>f (u (v r))) w t)
set_option maxHeartbeats 1300000 in
private lemma go35 {x:HP z.Spect (HFin (2*m))} {X:∀r,Port (s r) (Fin (2*b r))}
  {t:Hy ℤ} {u:Sample→ℤ} {e:Hy ℕ} {d:Sample→ℕ}
  (hj:Rep j (job z.E) J) (hs:Rep j z.Spect s) (hi:Rep j (Rest z) i)
  (hp:Rep j p q) (hc:Rep j T.c c) (hy:Rep j T.y y)
  (hD:Rep j T.keys D) (ha:Rep j drive a) (hm:Rep j m b) (hx:Rep j x X)
  (hu:Rep j t u) (he:Rep j e d) (fs:∀r,Finite (s r)) (fi:∀r,Finite (i r))
  (ht:TestPrime z.E p) (h:p.nat * e ≤ m+1):
  ∃ A B,z.main.MatchTint e
    (z.hitch p (denMatrix z.Spect (2*m)) * flaw T p x (iconst _ t))
    (z.hitch p A * flaw T p (smallAxis x) (bitShift x) * z.hitch p B):=by
 have f:∀r,Finite (s r × i r):=fun r=>Pin21.finPair23 (fs r) (fi r)
 have w:Rep j (2*m:Hy ℕ) (fun r=>2*b r):=Lift.rep_map₂ (· * ·) (rep_std _ (2:ℕ)) hm
 have v:=rhit35 hj hs hi hp (rd35 hs w)
 have l:=rmix35 T hj hs hi hp hc hy hD ha w hx (rep_iconst hs (rep_std _ ℤ) hu) f
 have r:=rmix35 T hj hs hi hp hc hy hD ha hm (rhalf35 hs hm hx) (rbit35 hs hm hx) f
 have k:=mul35 (Z:=z.main) (rk35 hj) (rep_prod hs hi) hp f v l
 refine (rex35 hj hs hi hp he k r f).mpr ?_
 filter_upwards [(rle35 hp he hm).mp h,
  (predRep₂ (fun (j:EC.Job z.E) p=>j.Test p) hj hp).mp ht,
  unit35 T hj hc hy hp ht] with n gn hn sn
 letI:=f n
 exact @finite_compress _ (J n) _ _ _ (q n) hn (fs n) (fi n) (Fintype.ofFinite _)
  (X n) (u n) (d n) gn (a n) (c n) (y n) (D n) sn
end
section
open NSA.Pin21 NSA.Transfer NSA.ShelfModel Filter
set_option maxHeartbeats 1550000 in
set_option synthInstance.maxSize 2048 in
lemma flaw_compress (ht : TestPrime z.E p)
  (x : HP z.Spect (HFin (2*m))) (t : (fixed ℤ)) (e : (fixed ℕ)) (h : p.nat * e ≤ m+1) :
  ∃ A B, z.main.MatchTint e
   (z.hitch p (denMatrix z.Spect (2*m)) * flaw T p x (iconst _ t))
   (z.hitch p A * flaw T p (smallAxis x) (bitShift x) * z.hitch p B) := by
 let A:=ad (ad (ad (ad start (job z.E)) (Rest z)) T.keys) T.y
 let B:=ad (ad (ad A z.Spect) m) x
 let C:=ad (ad (ad (ad (ad B T.c) drive) p) t) e
 obtain ⟨j,o,v⟩:=C.ok
 have a:=v.1.1.1.1.1
 have b:=a.1.1.1
 have hs:=a.1.1.2
 have hi:=b.1.1.2
 obtain ⟨l,_,g⟩:=reindex_of_eventually (((rep_finite hs).mp (inferInstance:HFinite z.Spect).out).and
  ((rep_finite hi).mp (inferInstance:HFinite (Rest z)).out))
 exact go35 T (b.1.1.1.2.reidx l) (hs.reidx l) (hi.reidx l)
  (v.1.1.2.reidx l) (v.1.1.1.1.2.reidx l) (b.2.reidx l) (b.1.2.reidx l)
  (v.1.1.1.2.reidx l) (a.1.2.reidx l) (a.2.reidx l) (v.1.2.reidx l) (v.2.reidx l)
  (fun r=>(g r).1) (fun r=>(g r).2) ht h
end
end Compression
end OAI.NumberTheory.RankCircuits.Pas
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Pas
open NSA Growth Square Compression HX
open Igneous Igneous.Freeze
variable {z : Archive} (T : Torch z)
namespace Compression
open NSA.Pin21
variable {S : Obj.{0}} {m : (fixed ℕ)}
set_option synthInstance.maxSize 2048 in
lemma bit_orth_small (x : HP S (HFin (2*m))) :
  hpOrth (bit x) (smallAxis x) := by
 exact hpCoin_orth_half x
set_option synthInstance.maxSize 2048 in
lemma free_bitShift (x : HP S (HFin (2*m))) :
  hpFree (smallAxis x) (bitShift x) := by
 refine (Pin21.ask (Pin21.ad (Pin21.ad (Pin21.ad Pin21.start S) m) x) _).use ?_
 rintro ⟨⟨⟨_,S⟩,m⟩,x⟩
 exact ((Port.coin_orth_half m).inside x).symm.free.map (Port.coinShift m)
end Compression
namespace Deck
variable {p : HPrime} {X : z.main.H.Obj} (K : Deck z p X)
variable {m : (fixed ℕ)}
set_option synthInstance.maxSize 2048 in
lemma wind_inv {u} (hu : Cooled p u) :
  K.wind T u⁻¹ = (K.wind T u)⁻¹ := by
 rw [eq_inv_iff_mul_eq_one, (K.wind_comm T hu.inv hu).eq,← K.wind_mul T hu hu.inv,
  hu.mul_inv,K.wind_one]
set_option synthInstance.maxSize 2048 in
def fite (x : HP z.Spect (HFin m)) (t : Steps z) : X.Aut :=
 (K.gun T (fleckStep p (hpNode x + t)))⁻¹ *
  K.helm.shift x t * K.gun T (fleckStep p (hpNode x))
section
open NSA.Pin21 NSA.Transfer.Prog
variable {S : NSA.Obj.{0}}
private def plus35 (x y:Arr S (fixed ℤ)):Arr S (fixed ℤ):=by
 refine (im (ad (ad (ad start S) x) y) _).pick ?_
 rintro ⟨⟨⟨_,S⟩,x⟩,y⟩
 exact x+y
private def scale35 (c:Hy ℤ) (x:Arr S (fixed ℤ)):Arr S (fixed ℤ):=by
 refine (im (ad (ad (ad start S) c) x) _).pick ?_
 rintro ⟨⟨⟨_,S⟩,c⟩,x⟩
 exact c • x
private lemma add35 (x y:Arr S (fixed ℤ)):x+y=plus35 x y:=by
 apply arr_ext;intro i
 rw [Arr.add_apply]
 refine (ask (ad (ad (ad (ad start S) x) y) i) _).use ?_
 rintro ⟨⟨⟨⟨_,S⟩,x⟩,y⟩,i⟩
 rfl
private lemma smul35 (c:Hy ℤ) (x:Arr S (fixed ℤ)):c • x=scale35 c x:=by
 apply arr_ext;intro i
 rw [grid_smul]
 refine (ask (ad (ad (ad (ad start S) c) x) i) _).use ?_
 rintro ⟨⟨⟨⟨_,S⟩,c⟩,x⟩,i⟩
 rfl
variable {J:Probe} {q:J→HPrime} {n:J→Hy ℕ} {u:∀i,HP S (HFin (n i))} {y w:J→Arr S (fixed ℤ)}
set_option maxHeartbeats 650000 in
private lemma node35 (d:Plot n) (x:Plot u):Plot (fun i=>hpNode (u i)):=by
 dsimp only [hpNode,Image.pick,ad,extend,start]
 exact plot_read _ _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (legal_auto _ J) (legal_auto S J)) d) x)
set_option maxHeartbeats 650000 in
private lemma sum35 (d:Plot y) (x:Plot w):Plot (fun i=>y i+w i):=by
 simp only [add35,plus35,Image.pick,ad,extend,start]
 exact plot_read _ _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (legal_auto _ J) (legal_auto S J)) d) x)
set_option maxHeartbeats 650000 in
private lemma fleck35 (d:Plot q) (x:Plot w):Plot (fun i=>fleckStep (q i) (w i)):=by
 simp only [fleckStep,smul35,fleck,scale35,Image.pick,ad,extend,start]
 apply plot_read;apply plot_push
 · apply plot_push
   · exact (legal_all _).plot
   exact plot_read _ _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (legal_auto _ J)
     (legal_auto S J)) (legal_auto drive J)) x)
 exact d
end
set_option maxHeartbeats 950000 in
set_option synthInstance.maxSize 2048 in
theorem legal_fite : Legal (@fite z T) := by
 refine legal_fun fun _ _ p=>plot_fun fun _ r _ v=>plot_fun fun _ s _ k=>
  plot_fun fun _ t _ m=>plot_fun fun _ u _ x=>plot_fun fun I w _ y=>?_
 have a:=((((p.reindex r).reindex s).reindex t).reindex u).reindex w
 have b:=(((v.reindex s).reindex t).reindex u).reindex w
 have c:=((k.reindex t).reindex u).reindex w
 have d:=(m.reindex u).reindex w
 have e:=((legal_helm.map a).app b).app c
 have f:=(((legal_gun T).map a).app b).app c
 have i:=legal_auto z.Spect I
 have j:=x.reindex w
 have n:=node35 d j
 have g:=((Dial.legal_fire.map i).app b).app f
 have h:=(((((Board.legal_shift.map i).app b).app e).app d).app j).app y
 have l:=HX.Obj.Iso.legal_mul.map b
 have q:=g.app (fleck35 a (sum35 n y))
 exact (l.app ((l.app ((HX.Obj.Iso.legal_inv.map b).app q)).app h)).app (g.app (fleck35 a n))
open Obj.Iso in
set_option synthInstance.maxSize 2048 in
lemma spin_flaw (x : HP z.Spect (HFin m)) {t} (ht : hpFree x t) :
  K.spin (flaw T p x t) = (K.fite T x t).hom - (K.helm.shift x t).hom := by
 have hr := T.rock_cooled K.test (fleckStep p (hpNode x + t))
 have a := cast_ok T p K.test hr.inv
 have b := z.hitch_ok p (hpShift x t)
 have c := cast_ok T p K.test (T.rock_cooled K.test (fleckStep p (hpNode x)))
 rw [flaw,K.spin_sub ((a.mul b).mul c) b,K.spin_mul (a.mul b) c,K.spin_mul a b,
  fite,hom_mul,hom_mul,K.covers.shift trivial trivial ht,K.seat_eq,
  gun_eq,K.gun_hom,← K.wind_inv T hr,K.wind_hom T hr.inv]
 rfl
set_option synthInstance.maxSize 2048 in
theorem fite_compress (x : HP z.Spect (HFin (2*m))) (t : (fixed ℤ))
  (e : (fixed ℕ)) (he : K.depth e = 0) (h : p.nat * e ≤ m+1) :
  ∃ A B, K.helm.seat (denMatrix z.Spect (2*m)) *
    ((K.fite T x (iconst _ t)).hom - (K.helm.shift x (iconst _ t)).hom)
   = K.helm.seat A *
    ((K.fite T (smallAxis x) (bitShift x)).hom -
     (K.helm.shift (smallAxis x) (bitShift x)).hom) * K.helm.seat B := by
 obtain ⟨A,B,g⟩ := flaw_compress T p K.test x t e h
 refine ⟨A,B,?_⟩
 have a := z.hitch_ok p A
 have b := z.hitch_ok p B
 have d := z.hitch_ok p (denMatrix z.Spect (2*m))
 have f := flaw_ok T p K.test x (iconst _ t)
 have k := flaw_ok T p K.test (smallAxis x) (bitShift x)
 rw [seat_eq,seat_eq,seat_eq, ← K.spin_flaw T x (.const x t),
  ← K.spin_flaw T _ (free_bitShift x),← K.spin_mul d f,← K.spin_mul a k,← K.spin_mul (a.mul k) b]
 exact spin_clip he (d.mul f) ((a.mul k).mul b) g
end Deck
set_option synthInstance.maxSize 2048 in
private lemma strand_den {S K : Type} [DecidableEq S] [Field K]
  (I : Type) (d : DecidableEq (S × I)) (m : ℕ) :
  letI := d
  strand I (icast K (Port.denMatrix S m)) =
   ((denom m).natAbs : K) • 1 := by
 let := d
 classical
 rw [Port.denMatrix_cast]
 ext ⟨i,a⟩ ⟨j,b⟩
 rw [strand_apply,Matrix.smul_apply,Matrix.smul_apply,Matrix.one_apply,Matrix.one_apply]
 simp [denom]; split_ifs <;> simp_all
section
open NSA.Pin21 hiding im ad ask
open NSA.Pin25
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxSize 2048 in
private lemma den35 (k:NF) (S I:NSA.Obj.{0}) (m:Hy ℕ) :
  k.hawser I (denMatrix S m) = k.nn (mahDenom m) • (1:k.mat (ProdObj S I) (ProdObj S I)) := by
 refine (ask (ad (ad (ad (ad sx k) S) I) m) _).use ?_
 rintro ⟨⟨⟨⟨_,k⟩,S⟩,I⟩,m⟩
 classical
 exact @strand_den _ _ inferInstance _ _ _ _
end
set_option synthInstance.maxSize 2048 in
lemma hitch_denMatrix (z : Archive) (p : HPrime) (m : (fixed ℕ)) :
  z.hitch p (denMatrix z.Spect m) = z.main.vertical p (z.main.natMat (mahDenom m)) := by
 unfold Archive.hitch
 rw [den35]
 rfl
section
open ScaleSeq NSA.Pin35
set_option maxHeartbeats 650000 in
private lemma log35 (m:Hy ℕ) (p:Hy ℝ) (hm : 0 < m) (h : (m:Hy ℝ) ≤ p^2):
  0≤hlog m ∧ hlog m ≤ 2*hlog p := by
 revert hm h
 refine (ask (ad (ad start m) p) _).use ?_
 rintro ⟨⟨_,m⟩,p⟩ hm h
 have l : (1:ℝ) ≤ m :=by exact_mod_cast hm
 refine ⟨Real.log_nonneg l,?_⟩
 simpa [Real.log_pow] using Real.log_le_log (zero_lt_one.trans_le l) h
set_option maxHeartbeats 1100000 in
set_option synthInstance.maxSize 2048 in
lemma logSize_vol (z : Archive) {m : (fixed ℕ)} (hm : 0 < m) (hv : Vol m) :
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (z.main.G.v) (z.main.logSize m) (1) := by
 have h2 : (m : (fixed ℝ)) ≤ pencilWidth^2 := by
  rw [sq]
  have t:=Grow.mul hv (Grow.refl K.P⁻¹)
  change Grow K.F ((m:Hy ℝ)*K.P⁻¹) (K.P*K.P⁻¹) at t
  rw [mul_inv_cancel₀ K.p.ne'] at t
  exact (mul_inv_le_iff₀ K.p).mp (K36.cap t (Q_gap (by decide:25000000<1000000000)) K.p).le
 have h:=log35 m pencilWidth hm h2
 have b:z.main.G.Mod (hlog pencilWidth):=(VF.N36.logM _).mono
  ((QS_strictMono.monotone (Nat.zero_le _)).trans VF.N36.camp)
 have l:=B35.down ((B35.twoMod z.main.G).mul b) h.1 h.2
 have n:=B35.nLarge z.main.bounds.1 z.main.bounds.2 (trop_hnatCast _)
 unfold Params.logSize
 rw [div_eq_mul_inv,mul_comm]
 exact (n.mono z.main.sharp_ge).mul_mod l
end
set_option synthInstance.maxSize 2048 in
lemma push_bij {G : Scale} {κC : HX.Sig G} {C : HX G κC} {X Y : C.Obj}
  {f : (OAI.NumberTheory.RankCircuits.HX.Hom X Y)} {a : X.End} {b : Y.End} (h : a.Bijective)
  (hs : f.Surjective) (e : f.comp a = b.comp f) : b.Bijective := by
 refine Hom.Surjective.bijective ?_ le_rfl
 intro s y
 obtain ⟨v,rfl⟩ := hs y
 obtain ⟨u,rfl⟩ := h.2 v
 exact ⟨f u, by rw [← Hom.comp_apply,← e,Hom.comp_apply]⟩
variable {s : Slot} {p : HPrime} {r : Mode}
set_option synthInstance.maxSize 2048 in
lemma vl_seat_den (d : Landing z s p r) (e : (fixed ℕ)) {m : (fixed ℕ)}
  (hm : 0 < m) (hv : Vol m) :
  ((d.vlDeck e).helm.seat (denMatrix z.Spect m)).Bijective := by
 apply push_bij _ (Obj.Sub.proj_surjective _) ((d.link_vl e).seat _)
 rw [Deck.seat_eq,hitch_denMatrix]
 exact z.main.mahY_bij d.slot d.prime d.mode.valid hm (logSize_vol z hm hv)
end OAI.NumberTheory.RankCircuits.Pas
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
noncomputable section
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostEq → pec
section
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.RankCircuits.Assembly
open NSA Growth Square NSA.Pin35
variable {G g : Scale}
private lemma change52 {a b:G.R} (e:g≤G) :
  Grow (G.res g.v) a b ↔ Grow g.v a.val b.val:=by
 have q: AlmostEq g.v g.v (G.res g.v).val:=Scale.Tiny.mono (Scale.res_approx (show G.Mod g.v from e)) e
 have v:g.Mod g.v:=show g≤g from le_rfl
 have m:=B35.subeq q v
 have r:Grow (G.res g.v).val g.v 1:=by
  have h:Grow (G.res g.v).val (g.v-(G.res g.v).val) 1:=
   OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.of_abs_le
    (OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much.abs_lt q).le
  have t:=OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.add h
   (Grow.base_of_le (le_refl |(G.res g.v).val|))
  rwa [sub_add_cancel] at t
 change Grow (G.res g.v).val a.val b.val ↔ _
 exact ⟨fun h => Grow.change h m,fun h => Grow.change h r⟩
private lemma cn52 {I:Obj} (x:G.R):Legal (fun _:I=>x):=
 legal_fun fun J _ _=>legal_auto x J
section
variable {I : Obj} [Testable I] [HFinite I] [Nonempty I] {v : G.R} {p q : I → G.R}
set_option synthInstance.maxSize 2048 in
theorem exists_high (hp : Legal p) : ∃ i, ravg p ≤ p i := by
 obtain ⟨i,h⟩ := hp.exists_max
 exact ⟨i,(ravg_mono hp (cn52 _) h).trans_eq (ravg_const _)⟩
set_option synthInstance.maxSize 2048 in
theorem exists_low (hp : Legal p) : ∃ i, p i ≤ ravg p := by
 obtain ⟨i,h⟩ := hp.exists_min
 exact ⟨i,(ravg_const _).symm.trans_le (ravg_mono (cn52 _) hp h)⟩
set_option synthInstance.maxSize 2048 in
theorem mean_close {y : G.R} (hp : Legal p) (h : ∀ i, (pec v (p i) y)) : (pec v (ravg p) y) := by
 obtain ⟨i,a⟩ := exists_high hp
 obtain ⟨j,b⟩ := exists_low hp
 exact AlmostLE.antisymm (AlmostLE.trans (AlmostLE.of_le a) (AlmostEq.le (h i)))
  (AlmostLE.trans (AlmostEq.le (AlmostEq.symm (h j))) (AlmostLE.of_le b))
set_option synthInstance.maxSize 2048 in
theorem means_close (hp : Legal p) (hq : Legal q) (h : ∀ i, (pec v (p i) (q i))) :
  (pec v (ravg p) (ravg q)) := by
 have r := mean_close (p:=fun i => p i - q i) (y:=0) (v:=v) (legal_fun fun _ _ a=>
  (Scale.legal_sub.map (hp.map a)).app (hq.map a)) (fun i=>by
   unfold OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq
   rw [sub_zero]
   exact h i)
 rw [ravg_sub hp hq] at r
 unfold OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq at r
 rw [sub_zero] at r
 exact r
end
variable {n : (fixed ℕ)}
set_option synthInstance.maxSize 2048 in
private def turn (i : HFin n) : HFin n := (Prog.read _ (fun ρ => Fin ρ.1.2) (fun ρ => (finRotate ρ.1.2) ρ.2) (Prog.push _ (fun ρ => Fin ρ.2) _ (Prog.push Unit (fun ρ => ℕ) _ Prog.empty n) i) (HFin n) (doneClose _ _ (fun j2 => dischargeFixed _ _ _ n _ (rep_std _ ℕ) (fun y3 h4 => discharge _ _ _ i _ (rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h4)) (fun r5 y6 h7 => doneBase _ _ (Prog.fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (Rep.reidx h4 r5)) h7) (rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (Rep.reidx h4 r5)))))))))
set_option synthInstance.maxSize 2048 in
private theorem turn_val (i : HFin n) :
  ((hval (turn i):(fixed ℝ)) = 0 ∧ (hval i:(fixed ℝ))+1 = n) ∨
   (hval (turn i):(fixed ℝ)) = (hval i:(fixed ℝ))+1 := by
 refine (ask (ad (ad start n) i) _).use ?_
 rintro ⟨⟨_,n⟩,i⟩
 have q (n:ℕ) (i:Fin n):
   (((finRotate n i).val:ℝ)=0 ∧ (i.val:ℝ)+1=n) ∨ ((finRotate n i).val:ℝ)=(i.val:ℝ)+1:=by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
   by_cases h : i = Fin.last n
   · left; simp [h]
   · right; exact_mod_cast coe_finRotate_of_ne_last h
 exact q n i
variable [Nonempty (HFin n)]
set_option synthInstance.maxSize 2048 in
private theorem merry [Testable (HFin n)] {A B : HFin n → G.R} (a : Legal A) (b : Legal B) {x v : G.R}
  (h : ∀ i, (pec v (A (turn i) - A i) (B i - x))) :
  (pec v x (ravg B)) := by
 have bij : Function.Bijective (turn (n:=n)) := by
  unfold Function.Bijective Function.Injective Function.Surjective
  refine (ask (ad start n) _).use ?_
  rintro ⟨_,n⟩
  exact (finRotate (n:ℕ)).bijective
 have lt:Legal (turn (n:=n)):=legal_fun fun J _ v=>
  plot_read _ _ _ (plot_push _ _ (plot_push _ _ (legal_auto Prog.empty J) (legal_auto n J)) v)
 have u:Legal (fun i=>A (turn i)):=legal_fun fun _ _ j=>a.map (lt.map j)
 have e := means_close (p:=fun i => A (turn i) - A i) (q:=fun i => B i - x)
  (legal_fun fun _ _ j=>(Scale.legal_sub.map (u.map j)).app (a.map j))
  (legal_fun fun J _ j=>(Scale.legal_sub.map (b.map j)).app (legal_auto x J)) h
 rw [ravg_sub u a,ravg_sub b (cn52 x),ravg_reindex turn lt bij a,
  ravg_const (I:=HFin n) x] at e
 unfold OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq at e ⊢
 convert e using 1
 ring
variable {s : Slot}
set_option synthInstance.maxSize 2048 in
def Pools (g : Scale) (s : Slot) (f : Slot → G.R) :=
 ∀ {a l r : Slot} {c}, a.Halves c l r → a ≤ s → a.t = s.t →
 a.Good g → l.Good g → r.Good g →
  (pec (G.res g.v) (G.res a.mu * f a) (G.res l.mu * f l + G.res r.mu * f r))
set_option synthInstance.maxSize 2048 in
omit [Nonempty (HFin n)] in
private theorem wind {f : Slot → G.R}
   (hn : g.Mod n) (hg : g ≤ G) (hs : s.Good g) (p : Pools g s f)
   (i : HFin n) :
   let k := (hval i:(fixed ℝ))
   (pec (G.res g.v) (G.res (k+1) * f (s.spool n (k+1))) (G.res k * f (s.spool n k) + f (s.sector i))) := by
 intro k
 have v : 0 ≤ k ∧ k+1 ≤ n := Slot.val_bounds i
 obtain h | h : k = 0 ∨ 1 ≤ k := by
   have q (a:Hy ℕ):(a:Hy ℝ)=0 ∨ 1 ≤ (a:Hy ℝ):=by
    refine (ask (ad start a) _).use ?_
    rintro ⟨_,a⟩
    have p (a:ℕ):(a:ℝ)=0 ∨ 1 ≤ (a:ℝ):=by exact_mod_cast (Nat.eq_zero_or_pos a)
    exact p a
   exact q (hval i)
 · rw [h,zero_add,s.spool_start i h,Scale.res_zero,Scale.res_one,zero_mul,one_mul,zero_add]; exact AlmostEq.refl _
 have b : k ≤ n := by linarith [v.2]
 have a : 1 ≤ k+1 := by linarith [v.1]
 have m := p (s.spool_halves i h) (s.spool_le a v.2) (s.spool_t _)
   (s.spool_good hs hn a v.2) (s.spool_good hs hn h b) (s.sector_good hs hn i)
 have hsx:=(s.sector_good hs hn i)
 have M : G.Mod (s.mu/n) := by
   rw [←s.sector_mu i]
   exact (Slot.mu35 hsx.1).mono hg
 have mk:G.Mod k:=B35.down (hn.mono hg) v.1 b
 rw [s.spool_mu a v.2,s.spool_mu h b,s.sector_mu,
   Scale.res_mul M (mk.add G.mod_one),Scale.res_mul M mk,
   mul_assoc,mul_assoc,← mul_add] at m
 have inv:g.Mod (s.mu/n)⁻¹:=by
   rw [←s.sector_mu i,Slot.mu,mul_inv]
   exact hsx.2.1.mul hsx.2.2
 have c:Grow (G.res g.v) (G.res (s.mu/n)⁻¹) 1:=(change52 hg).mpr (B35.resMod hg inv)
 have pos:s.mu/n ≠ 0:=by rw [←s.sector_mu i];exact (s.sector i).mu_pos.ne'
 have u:=AlmostEq.mul_left m c
 have unit52 (x:G.R):G.res (s.mu/n)⁻¹ * (G.res (s.mu/n) * x)=x:=by
   rw [←mul_assoc,←Scale.res_mul (inv.mono hg) M,inv_mul_cancel₀ pos,Scale.res_one,one_mul]
 simp only [unit52] at u
 exact u
private lemma scope52 (s:Slot):Legal s.scopeBand:=by
 refine legal_fun fun J w h=>?_
 unfold Slot.scopeBand
 apply plot_dite
 · exact legal_truth.map (Lift.plot_map₂ (fun x y:ℝ=>x ≤ y) (Lift.plot_map Band.b h)
    (Lift.plot_map₂ (fun x y:ℝ=>x*y) (legal_auto (2:Hy ℝ) J) (Lift.plot_map Band.a h)))
 · apply plot_fun
   intro V t p _
   unfold Slot.mk Slot.mkCore
   refine plot_read _ _ _ ?_
   apply plot_assumeProof
   exact plot_push _ _ (plot_push _ _ (legal_auto Prog.empty V) (h.reindex t)) (legal_auto s.t V)
 · exact plot_fun fun K _ _ _=>legal_auto s K
private lemma hv52 (n:Hy ℕ):Legal (fun i:HFin n=>(hval i:Hy ℝ)):=
 legal_fun fun _ _ h=>Lift.plot_map (fun a:ℕ=>(a:ℝ)) (NSA.P743Read.indexLeg.map h)
lemma sector52 (s:Slot) (n:Hy ℕ):Legal (fun i:HFin n=>s.sector i):=
 legal_fun fun J _ h=>(scope52 s).map (Lift.plot_map₂ logBand
  (Lift.plot_map₂ (fun x y:ℝ=>x+y) (legal_auto (hlog s.a) J)
   (Lift.plot_map₂ (fun x y:ℝ=>x*y) ((hv52 n).map h) (legal_auto (s.threadWidth n) J)))
  (legal_auto (s.threadWidth n) J))
set_option synthInstance.maxSize 2048 in
theorem Pools.mean [Testable (HFin n)] {f : Slot → G.R} (p : Pools g s f)
  (hn : g.Mod n) (hg : g ≤ G) (hs : s.Good g) (hf : Legal f) :
  (pec (G.res g.v) (f s) (ravg (fun i : HFin n => f (s.sector i)))) := by
 let S (k : (fixed ℝ)) := G.res k * (f (s.spool n k) - f s)
 have h (i : HFin n) : G.Mod (hval i) := B35.down (hn.mono hg) (Slot.val_bounds i).1 (by linarith [(Slot.val_bounds i).2])
 have legalS : Legal (fun i : HFin n => S (hval i)) := by
  have hv := Scale.legal_res_of_mod (hv52 n) h
  unfold S
  let V (i : HFin n) := G.res (hval i)
  have hV : Legal V := hv
  change Legal (fun i : HFin n => V i * _)
  refine legal_fun fun J _ j=>(Scale.legal_mul.map (hV.map j)).app ?_
  refine (Scale.legal_sub.map (hf.map ((scope52 s).map ?_))).app (legal_auto (f s) J)
  exact Lift.plot_map₂ logBand (legal_auto (hlog s.a) J)
    (Lift.plot_map₂ (fun x y:ℝ=>x*y) ((hv52 n).map j) (legal_auto (s.threadWidth n) J))
 apply merry legalS (legal_fun fun _ _ a=>hf.map ((sector52 s n).map a))
 intro i
 have w := wind hn hg hs p i
 have c : S (hval (turn i)) = S ((hval i:(fixed ℝ))+1) := by
  rcases turn_val i with ⟨a,b⟩|a
  · rw [a,b]
    simp [S,s.spool_full (show 1 ≤ (n:(fixed ℝ)) by nlinarith [Slot.val_bounds i])]
  · rw [a]
 rw [c]
 unfold S
 dsimp only at w
 rw [Scale.res_add (h i) G.mod_one,Scale.res_one] at w ⊢
 unfold OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq at w ⊢
 convert w using 1
 ring
end OAI.NumberTheory.RankCircuits.Assembly
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX
open NSA Obj
variable {G: Scale} {κ: Sig G} {C: HX G κ} {s: Obs G}
variable {X Y Z: C.Obj} {I J: NSA.Obj.{0}} [G.Small I] [G.Small J]
namespace Dense.Runner
open NSA.Dense Growth NSA.Pin35
open NSA.Transfer NSA.Transfer.Prog
open NSA.ShelfModel hiding Letter
variable {R: Runner X Y} {k: (fixed ℕ)}
private abbrev S59:=ℕ×ℕ×Stack
private abbrev C59 (w:ℕ):=Fin w→Fin (w*w)×Fin w
private def jump59 (b w:ℕ) (x:S59) (s:C59 w) : S59:=
 if x.2.1=b then (x.1-1,w,fun i=>HX.Dense.unfoldBit (x.2.2 (i/2)))
 else (x.1,x.2.1-1,fun i=>if h:i < w then
  HX.Dense.packBit i (x.2.1-1-1-i) (s ⟨i,h⟩).1.val (s ⟨i,h⟩).2.val (x.2.2 (i+1)) (x.2.2 i) else 0)
private lemma st59 (j:Stage) : Rep j State (fun _=>S59):=
 rep_prod (rep_std j ℕ) (rep_prod (rep_std j ℕ) (rep_std j Stack))
private lemma coin59 {j:Stage} {W:Sample→ℕ} (hw:Rep j (width k) W):
  Rep j (Coins k) (fun i=>C59 (W i)):=
 rep_arr (rep_hfin hw) (rep_prod (rep_hfin (pm hw hw)) (rep_hfin hw))
private lemma drop59 {j:Stage} {W V:Sample→ℕ} {n:Hy ℕ} {F:Hy Stack} {L:Sample→Stack}
  {s:Coins k} {B:∀ i,C59 (W i)}
  (hw:Rep j (width k) W) (hn:Rep j n V) (hF:Rep j F L) (hs:Rep j s B):
  Rep j (down n F s) (fun a i=>if h:i < W a then
    HX.Dense.packBit i (V a-1-i) (B a ⟨i,h⟩).1.val (B a ⟨i,h⟩).2.val (L a (i+1)) (L a i) else 0):=
 rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
  (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
    (models_push _ _ _ _ _ _ _ models_empty hw) hn) (pm hw hw)) hs) hF)
set_option maxHeartbeats 650000 in
private lemma go59 (k:Hy ℕ) :
   ∃ N:Arr State (Arr (Coins k) State),∀ x s,N x s=next k x s:=by
 obtain ⟨j,W,hw⟩:=exists_rep_hy (width k)
 obtain ⟨r,B,hb⟩:=(rep_std j ℕ).exists_rep (base k)
 obtain ⟨N,hN⟩:=(rep_arr (st59 r.stage) (rep_arr (coin59 (k:=k) (hw.reidx r)) (st59 r.stage))).exists_represented
   (fun i=>jump59 (B i) (W (r i)))
 refine ⟨N,fun x s=>?_⟩
 obtain ⟨u,X,hx⟩:=(st59 r.stage).exists_rep x
 obtain ⟨v,S,hs⟩:=(coin59 (k:=k) ((hw.reidx r).reidx u)).exists_rep s
 have w:=((hw.reidx r).reidx u).reidx v
 have b:=(hb.reidx u).reidx v
 have a:=hx.reidx v
 have t:=rep_std v.stage ℕ
 have l:=rep_std v.stage Stack
 have d:=rep_ifst t (rep_prod t l) a
 have p:=rep_isnd t (rep_prod t l) a
 have n:=rep_ifst t l p
 have f:=rep_isnd t l p
 have c:=coin59 (k:=k) w
 have res:=rep_ieval c (st59 v.stage)
   (rep_ieval (st59 v.stage) (rep_arr c (st59 v.stage)) ((hN.reidx u).reidx v) a) hs
 have test:=tr_eq _ _ _ _ _ _ n b
 unfold next
 split <;> rename_i e
 · have y:=Lift.rep_map (fun F:Stack=>fun i:ℕ=>HX.Dense.unfoldBit (F (i/2))) f
   refine (res.eq_iff (rep_ipair t (rep_prod t l) (ps d (po _)) (rep_ipair t l w y))).mpr ?_
   filter_upwards [test.mp e] with i hi
   unfold jump59
   rw [if_pos hi]
 · have y:=drop59 (k:=k) w (ps n (po _)) f hs
   refine (res.eq_iff (rep_ipair t (rep_prod t l) d (rep_ipair t l (ps n (po _)) y))).mpr ?_
   filter_upwards [(tr_not _ _ test).mp e] with i hi
   unfold jump59
   rw [if_neg hi]
set_option maxHeartbeats 1000000 in
theorem vanish [Flat Y] (rule: R.Rules k) (h: Ready G k) (A: Hy Letter) :
  R.read k A=0:= by
 obtain ⟨N,hN⟩:=go59 k
 have:= h.cost
 have:= coins_nonempty k
 have:= Scale.small_hFin (succMod (size h).2.2.2.2)
 haveI:=Scale.Small.testable G (HFin (steps k+1))
 have a:3 ≤ base k ∧ base k ≤ width k:=by
  refine (ask (ad start k) _).use ?_
  rintro ⟨_,i⟩
  have g (t:ℕ):3 ≤ 100*(t+1) ∧ 100*(t+1) ≤ 100*(t+1)*2:=by omega
  exact g i
 have hx: Good k (node k (base k) (monoStack A)) :=
  good_mk.mpr ⟨le_rfl,le_rfl,a.2⟩
 have npos:= descend (steps k) N (countdown k) (Good k) (R.merit h)
  (fun x hx pos=> by
   obtain ⟨s,hs⟩:= advance rule h x hx pos
   exact ⟨s,by rw [hN]; exact hs⟩)
  _ hx (by rw [countdown_mk]; exact le_rfl) (cnt59 k) (gd59 k) (legal_merit _ _)
 have p:= den_pos h hx
 simp only [node,ifst_ipair,isnd_ipair] at p
 rw [merit_mk,div_le_iff₀ p,zero_mul] at npos
 have rk:= (total_init A (size h).2.1 a.1).trans npos
 unfold Hom.rank at rk
 have eqn:= Sub.dim_eq_zero.mp (le_antisymm rk (Sub.dim_nonneg _))
 apply Hom.ext; intro x
 have hx: (((R.read k A).range).contains (R.read k A x)):= Hom.mem_range.mpr ⟨x,rfl⟩
 simpa [eqn] using hx
end Dense.Runner
end OAI.NumberTheory.RankCircuits.HX
end
end
end
