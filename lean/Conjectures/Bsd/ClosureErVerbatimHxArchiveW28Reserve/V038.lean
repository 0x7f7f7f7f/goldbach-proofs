import Conjectures.Bsd.ClosureErVerbatimHxArchiveW28Reserve.V037
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2. -/
namespace OAI.NumberTheory.RankCircuits
namespace NSA
private theorem constPlot38 {α:Sort*} {β:Type*} {S T:Space}
    [Law α S] [Law β T] {x:β} (h:Legal x):Legal (fun _:α=>x):=
  legal_fun fun _ _ _=>h.plot
end NSA
namespace NSA
open OAI_S2Pin.NumberTheory.RankCircuits.Growth
private theorem small38 {g:Scale} {x y:Hy Real} (p:g.Tiny y) (h: |x| ≤y):g.Tiny x:=
  Grow.trans_much (Grow.of_abs_le (h.trans (le_abs_self _))) p
private theorem err38 {g:Scale} {x y:Hy Real} (p:AlmostLE g.v |x-y| 0) :
    AlmostEq g.v x y:=by
  exact small38 (g:=g) (y:=max (|x-y|-0) 0) p (by rw [sub_zero];exact le_max_left ..)
theorem bill38 {g v:Scale} {a b c:Hy Real} (gv:g≤v)
    (p:AlmostLE v.v |a-b| c) (h:g.Mod c):g.Mod a↔g.Mod b:=by
  have u:g.Mod (max (|a-b|-c) 0):=(Scale.Tiny.mono (G:=v) p gv).mod
  have d:g.Mod (a-b):=by
    refine Grow.trans (Grow.of_abs_le ?_) (u.add h)
    exact le_trans (sub_le_iff_le_add.mp (le_max_left (|a-b|-c) 0)) (le_abs_self _)
  constructor
  · intro x
    simpa only [sub_sub_cancel] using x.sub d
  · intro x
    simpa only [sub_add_cancel] using d.add x
private theorem cost38 {g:Scale} {x y:Hy Real} (h:g.Mod x) (u:g.Tiny y) :
    AlmostLE g.v (2*x*y) 0:=by
  have a:g.Mod 2:=by simpa only [std_ofNat] using g.mod_std 2
  apply B35.bound (u.mul_mod (a.mul h))
  rw [sub_zero,mul_comm]
private theorem dim38 {g G:Scale} {x y a b r w:G.R} (p:g.Tiny (x-y).val)
    (h:a+y=x) (l:b+r=w) (z:0≤b) (e:b≤a) :
    AlmostEq g.v r.val w.val:=by
  have t:g.Tiny a.val:=by rw [← h,add_sub_cancel_right] at p;exact p
  apply small38 t
  rw [← l,Scale.R.val_add,sub_add_cancel_right,abs_neg,abs_of_nonneg (D37.lo z)]
  exact Scale.R.val_le.mpr e
private theorem gap38 {g:Scale} {a b c x:Hy Real} (m:Much g.v 1 x)
    (p:g.Mod (a-b)) (q:g.Mod (a-c)) :
    g.Tiny (b/x)↔g.Tiny (c/x):=by
  have k:=Scale.Mod.sub p q
  rw [sub_sub_sub_cancel_left] at k
  have l:g.Tiny ((c-b)/x):=by rw [div_eq_mul_inv,mul_comm];exact (B35.bigInv m).mul_mod k
  rw [sub_div] at l
  exact ⟨fun e=>by simpa only [sub_add_cancel] using l.add e,
    fun e=>by simpa only [sub_sub_cancel] using e.sub l⟩
private theorem dist38 {g G:Scale} {x y p q u v:G.R} (hp:g.Mod p.val) (hq:g.Mod q.val)
    (a:x≤p+u) (b:u≤y+q) (c:y≤p+v) (d:v≤x+q) :
    g.Mod (x.val-y.val):=by
  refine Grow.trans (Grow.of_abs_le ?_) (hp.add hq)
  apply le_trans _ (le_abs_self _)
  have l:=Scale.R.val_le.mpr (a.trans (add_le_add_right b _))
  have r:=Scale.R.val_le.mpr (c.trans (add_le_add_right d _))
  simp only [Scale.R.val_add] at l r
  exact abs_le.mpr ⟨by linarith only [r],by linarith only [l]⟩
private theorem pair38 {g:Scale} {a x y b f d:Hy Real} (p:0<d)
    (n:0≤a-x) (u:0≤a-y) (w:g.Tiny ((a-x)/d))
    (v:AlmostLE g.v (x/d) (b/d*f)) (r:AlmostLE g.v (b*f/d) (y/d)):
    g.Tiny ((a-x+(a-y))/d):=by
  rw [mul_div_right_comm] at r
  have h:g.Tiny (max (x/d-y/d) 0):=B35.seq v r
  apply small38 (h.add (w.add w))
  rw [abs_of_nonneg (div_nonneg (add_nonneg n u) p.le)]
  simp only [add_div,sub_div]
  linarith only [le_max_left (x/d-y/d) (0:Hy Real)]
end NSA
section
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostLE → LeV38, AlmostEq → EqV38
-- Unit OAI.NumberTheory.RankCircuits.SQ.Command
section
noncomputable section
namespace SQ.Setup
open Growth NSA Tally HX HX.Obj Square Square.Curve
open scoped Classical
open scoped Square.CastFees HX.Sizes
variable {z:Station} (k:Setup z){s:Slot}
variable {A:z.mat} {u:k.space.Aut}
private theorem div38 {a b c:Hy Real} (p:k.f.Mod (a-b)) (q:k.f.Mod (a-c)) :
    k.f.Tiny (b/k.len)↔k.f.Tiny (c/k.len):=by
  apply gap38 _ p q
  intro e
  apply Scale.lt_def.mp k.gaps_f.2.2.1
  exact B35.down e (zero_le_two.trans k.T.two_le) k.len_bounds.1
theorem sky_ver (ha:k.J.Mod (z.price A)) :
    k.sky.Budget k.J k.sky (z.ver k.B A) 0:=by
  exact ((z.slot_ver_price k.size_B (k.lm37.mono k.gaps_T.2.2.le) z.worn_canon (ha.mono (k.ju37))).coarsen
    (k.ju37)).relax (cost38 ha k.tiny_B_nu)
theorem global_ver (ha:k.J.Mod (z.price A)) :
    k.globalSec.Budget k.J k.globalSec (z.ver k.B A) 0:=by
  simpa only [Hom.comp_id,Hom.id_comp,add_zero] using
    k.sky_globalSec.comp ((k.sky_ver ha).comp k.globalSec_sky)
theorem d_global_ver (ha:k.J.Mod (z.price A)) (hu:u.hom=z.ver k.B A) (X) :
    EqV38 (k.J.v) (k.globalSec.d (u.image X)) (k.globalSec.d X):=by
  have b:=k.global_ver ha
  rw [← hu] at b
  exact err38 (g:=k.J) (b.cost_aut X)
theorem fixed_ver_iff (ha:k.J.Mod (z.price A)) (hu:u.hom=z.ver k.B A) (X) :
    k.Fixed (u.image X)↔k.Fixed X:=by
  have act:=(z.action k.live_B).toVertAction
  have le:=(k.ju37).trans z.gaps_d.1.le
  have cheap:z.Cheap A:=ha.mono le
  constructor
  · intro fixed
    have b:=fixed.vert_preimage act le cheap
    rwa [← hu,Iso.preimage_image] at b
  · intro fixed
    rw [hu]
    exact fixed.vert_image act le cheap
theorem paid_ver_iff (hs:s.Good k.f) (ha:k.f.Mod (z.price A))
    {v:(z.X s).Aut} (hv:v.hom=z.ver s A) (U) :
    k.Paid s (v.image U)↔k.Paid s U:=by
  have b:=k.slot_ver_price (s:=s) (Slot.later35 hs.1 (k.fu37)) z.u.mod_zero k.ready_coat
    (A:=A) (ha.mono (k.fu37))
  change (k.body s 0).Budget z.u (k.body s 0) _ _ at b
  rw [← hv] at b
  have a:k.f.Mod 2:=by simpa only [std_ofNat] using k.f.mod_std 2
  exact bill38 (k.fu37) (b.cost_aut U) ((a.mul ha).mul (Slot.nu35 hs.1))
theorem carries_sky (s) (ha:z.ReadyVer k.J A) :
    Correction.Carries k.sky (k.scope s) k.sky (k.scope s)
      (z.ver k.B A) (fun i=>k.act s i A) where
  compat i:=⟨_,
    z.slot_spec_ver k.live_B (k.has i) _ _ (z.worn_canon _ (k.has i))
      (z.worn_canon _ (k.has i)) (ha.mod.mono ((k.ju37).trans z.gaps_d.1.le)) (ha.ok.flies ..),
    k.act_hi s (ha.ok.integralAt _)⟩
  legal:=legal_fun fun _ _ i=>((k.legal_act.app (legal_all s)).map i).app (legal_all A).plot
  legal_left:=k.legal_scope.app (legal_all s)
  legal_right:=k.legal_scope.app (legal_all s)
theorem scan_ver (s) (ha:z.ReadyVer k.J A) (hu:u.hom=z.ver k.B A) (X) :
    k.J.Tiny ((k.scan s (u.image X)).delta ((k.command s A).image (k.scan s X))):=by
  rw [hu]
  unfold scan command
  have e:=(k.carries_sky s ha).delta_image (k.sky_ver ha.mod)
    (hu ▸ u.bijective) (Scale.mod_zero _) X
  rw [zero_add,sub_self] at e
  unfold LeV38 at e
  rw [sub_zero,max_eq_left (D37.lo (Sub.delta_nonneg _ _))] at e
  exact e
theorem read_ver (hs:s.Good k.f) (ha:z.ReadyVer k.f A)
    {v:(z.X s).Aut} (hv:v.hom=z.ver s A) (U) :
    k.f.Mod ((k.read s (v.image U)).delta ((k.command s A).image (k.read s U))):=by
  have sz:=Slot.later35 hs.1 (k.fu37)
  have live:=z.live sz
  have c:=k.carries_ver live 0 0 k.ready_base k.ready_base
    (ha.mod.mono ((k.fu37).trans z.gaps_d.1.le)) (fun p _=>ha.ok.flies ..)
  have b:=z.slot_ver_ht sz z.u.mod_zero k.worn_base (ha.up (k.fu37))
  rw [hv,← k.read_slot live 0 k.ready_base, ← k.read_slot live 0 k.ready_base]
  unfold command
  have m:=ha.bound.mul (Slot.nu35 hs.1)
  have l:z.d<z.r:=lt_of_not_ge fun e=>z.gaps_d.2 (z.gaps.2.2.2.1.mono e)
  have e:=c.delta_image b (hv ▸ v.bijective) (m.mono (((k.fu37).trans z.gaps_d.1.le).trans l.le)) U
  rw [add_sub_cancel_right] at e
  have a:=(Scale.Tiny.mono (G:=z.u) e (k.fu37)).mod
  exact B35.down (a.add m) (D37.lo (Sub.delta_nonneg _ _))
    (sub_le_iff_le_add.mp (le_max_left ..))
variable [Soundness] (hs:s.Good k.f)
include hs
theorem dim_command (ha:z.ReadyVer k.J A) (hu:u.hom=z.ver k.B A)
    (M:(k.screen s).Sub) :
    EqV38 (k.J.v) (((k.command s A).image M).dim) (M.dim):=by
  have e:=k.scan_ver s ha hu ⊤
  rw [Hom.image_top,Iso.range_eq,k.scan_top hs,Sub.delta_eq] at e
  simp only [top_sup_eq,top_inf_eq] at e
  generalize k.command s A=f at *
  exact dim38 (g:=k.J) e (f.dim_inf_ker_add_image ⊤) (f.dim_inf_ker_add_image M)
    (Sub.dim_nonneg _) (Sub.dim_mono (inf_le_inf_right f.ker (show M≤ ⊤ from le_top)))
theorem leak_command (ha:z.ReadyVer k.J A) (hu:u.hom=z.ver k.B A)
    (M N:(k.screen s).Sub) :
    EqV38 (k.J.v) (((k.command s A).image M).leak ((k.command s A).image N)) (M.leak N):=by
  rw [Sub.leak_eq, ← Hom.image_sup,Sub.leak_eq]
  have t:=Scale.Tiny.sub (G:=k.J) (k.dim_command hs ha hu (M ⊔ N)) (k.dim_command hs ha hu N)
  simp only [Scale.R.val_sub]
  change k.J.Tiny (_-_)
  convert t using 1
  abel
theorem delta_command (ha:z.ReadyVer k.J A) (hu:u.hom=z.ver k.B A)
    (M N:(k.screen s).Sub) :
    EqV38 (k.J.v) (((k.command s A).image M).delta ((k.command s A).image N)) (M.delta N):=by
  unfold Sub.delta
  have t:=Scale.Tiny.add (G:=k.J) (k.leak_command hs ha hu M N) (k.leak_command hs ha hu N M)
  simp only [Scale.R.val_add]
  convert t using 1
  abel
omit [Soundness] hs in
private theorem plugin {a b c d:(k.screen s).Sub}
    (p:k.f.Mod (a.delta b)) (q:k.f.Mod (c.delta d)) :
    k.f.Mod ((a.delta c).val-(b.delta d).val):=by
  exact dist38 p q (a.delta_triangle b c)
    (by rw [c.delta_comm d];exact b.delta_triangle d c)
    (by rw [a.delta_comm b];exact b.delta_triangle a d) (a.delta_triangle c d)
variable {v:(z.X s).Aut}
theorem depiction_ver (ha:z.ReadyVer k.f A) (hu:u.hom=z.ver k.B A)
    (hv:v.hom=z.ver s A) (X U) :
    k.f.Mod (((k.scan s (u.image X)).delta (k.read s (v.image U))).val
      - ((k.scan s X).delta (k.read s U)).val):=by
  have a:=ha.up (k.gaps_f.2.2.1.trans k.gaps_J.2.2.1).le
  have p:k.f.Mod ((k.scan s (u.image X)).delta ((k.command s A).image (k.scan s X))):=by
    exact (Scale.Tiny.mono (G:=k.J) (k.scan_ver s a hu X) (k.ft37.trans k.tj37)).mod
  have d:=(Scale.Tiny.mono (G:=k.J) (k.delta_command hs a hu (k.scan s X) (k.read s U)) (k.ft37.trans k.tj37)).mod
  simpa only [sub_add_sub_cancel] using (k.plugin p (k.read_ver hs ha hv U)).add d
theorem depicts_ver_iff (ha:k.f.Mod (z.price A))
    (hu:u.hom=z.ver k.B A) (hv:v.hom=z.ver s A) (X U) :
    k.Depicts s (u.image X) (v.image U)↔k.Depicts s X U:=by
  have cu:=k.fixed_ver_iff (ha.mono (k.ft37.trans k.tj37)) hu X
  have cv:=k.paid_ver_iff hs ha hv U
  obtain ⟨D,N,d,n,_,f⟩ :=z.clear_ver ha (k.fu37)
  obtain ⟨b,hb,eb⟩ :=f k.live_B
  obtain ⟨w,hw,ew⟩ :=f (s:=s) (z.live (Slot.later35 hs.1 (k.fu37)))
  rw [← hu] at eb
  rw [← hv] at ew
  have q:=k.depiction_ver hs (u:=b*u) (v:=w*v) n eb ew X U
  rw [Iso.image_mul,Iso.image_mul] at q
  have p:=k.depiction_ver hs d hb hw (u.image X) (v.image U)
  constructor
  · intro h
    refine ⟨cu.mp h.fixed,cv.mp h.paid,?_⟩
    change k.f.Tiny (_/k.len)
    exact (div38 k p q).mp h.gap_len
  · intro h
    refine ⟨cu.mpr h.fixed,cv.mpr h.paid,?_⟩
    change k.f.Tiny (_/k.len)
    exact (div38 k p q).mpr h.gap_len
end SQ.Setup
end
end
-- Unit OAI.NumberTheory.RankCircuits.SQ.Project
section
noncomputable section
namespace SQ.Setup
open Growth NSA Tally HX HX.Obj Square Square.Curve
open scoped Classical
open scoped Square.CastFees HX.Sizes
variable {z:Station} (k:Setup z){s:Slot}
def lensEye (s:Slot) (x):(k.port s).Sensor (z.Vy x):=
  fun i=>(k.hi s i).comp (z.ey k.B (k.prime i) x)
def project (s:Slot) (x):=
  (k.port s).read (z.sec x) (k.lensEye s x)
theorem wt38:k.W≤k.T:=k.gaps_W.2.2.2.1.le
theorem fw38:k.f<k.W:=k.gaps_W.2.2.1
theorem wj38:k.W≤k.J:=k.wt38.trans k.tj37
theorem wu38:k.W≤z.u:=k.wt38.trans k.gaps_T.2.2.le
theorem wd38:k.W≤z.d:=k.wu38.trans z.gaps_d.1.le
theorem wg38:k.W≤z.G:=k.wu38.trans z.ug35
theorem fare38:k.W.Mod (z.fare k.p₀ k.offset):=
  B35.approx (B36.anti (B35.left k.wg38 k.fare_offset) (B35.right k.wg38 k.fare_offset)) (Scale.le_def.mp le_rfl)
theorem live38 {s} (h:s.Good k.f):z.Live s:=z.live (Slot.later35 h.1 k.fu37)
theorem lp38:Legal k.prime:=HMeasure.legal_ival (p:=HFinset.pred k.corr.remote)
theorem legal_lensEye:Legal k.lensEye:=
  legal_fun fun _ _ a=>plot_fun fun _ r1 _ x=>plot_fun fun _ r2 _ i =>
    by
      have p:=k.lp38.map i
      have t:=(x.r7 r2)
      have s:=((a.r7 r1).r7 r2)
      have y:=((z.legal_Y.map (legal_all k.B).plot).app p).app (legal_all Mode.canon).plot
      exact ((((Hom.legal_comp.map ((z.legal_Vy.map t).app p)).app y).app ((k.legal_node.map s).app i)).app
        ((k.legal_hi.map s).app i)).app (((z.legal_ey.map (legal_all k.B).plot).app p).app t)
theorem legal_project:Legal k.project:=
  legal_fun fun _ _ s=>plot_fun fun _ r1 _ x =>
    by
      have a:=(s.r7 r1)
      exact ((((Correction.Port.legal_read.map (k.legal_port.map a)).app (z.legal_V.map x)).app
        (z.legal_Vy.map x)).app (z.legal_sec.map x)).app ((k.legal_lensEye.map a).app x)
theorem carries_scope (s:Slot) {x} (hx:z.Width x) :
    Correction.Carries (z.sec x) (k.lensEye s x) k.sky (k.scope s)
      (z.ev k.B x) (fun _=>Hom.id _) where
  compat i:=⟨_,z.slot_spec_ev k.live_B (k.has i) hx _,by rw [Hom.id_comp]; rfl⟩
  legal:=legal_fun fun _ _ i=>Hom.legal_id.map ((k.port s).legal₀.map i)
  legal_left:=(k.legal_lensEye.app (legal_all s)).app (legal_all x)
  legal_right:=k.legal_scope.app (legal_all s)
theorem carries_lo (hs:z.Live s) {x} (hx:z.Width x) :
    Correction.Carries (z.sec x) (k.lensEye s x) (z.slot s x .canon)
      (k.eye s .canon) (z.ev s x)
      (fun i=>k.act s i (z.powMat k.p₀ k.offset)) where
  compat i:=by
    refine ⟨_,z.slot_spec_ev hs (k.has i) hx _, ?_⟩
    change (k.act s i _).comp ((k.hi s i).comp (z.ey k.B (k.prime i) x)) =
      (k.tuned s i .canon).comp (z.ey s (k.prime i) x)
    rw [k.tuned_canon hs,Hom.comp_assoc,k.lo_ey hs hx]
  legal:=legal_fun fun _ _ i=>((k.legal_act.app (legal_all s)).map i).app (legal_all (z.powMat k.p₀ k.offset)).plot
  legal_left:=(k.legal_lensEye.app (legal_all s)).app (legal_all x)
  legal_right:=(k.legal_eye.app (legal_all s)).app (legal_all Swatch.canon)
theorem project_eval (s:Slot) {x} (hx:z.Width x) (Z) :
    k.project s x Z≤k.scan s ((z.ev k.B x).image Z):=by
  have h:=(k.carries_scope s hx).image Z
  rw [(k.port s).identity, ← Iso.hom_refl,Iso.image_refl] at h
  exact h
theorem project_low (hs:z.Live s) {x} (hx:z.Width x) (Z) :
    (k.command s (z.powMat k.p₀ k.offset)).image (k.project s x Z)
      ≤k.read s ((z.ev s x).image Z):=by
  rw [← k.read_slot hs x k.ready_canon]
  exact (k.carries_lo hs hx).image Z
theorem project_eq_scan (s:Slot) (Z) :
    HX.EqAt (NSA.Scale.eye k.J _) (k.project s k.len Z) (k.scan s Z):=by
  have c:=k.carries_scope s k.live_B.mu
  rw [z.ev_self k.live_B] at c
  have d:=c.delta_image k.globalSec_sky (Iso.refl _).bijective (Scale.mod_zero _) Z
  rw [(k.port s).identity, ← Iso.hom_refl,Iso.image_refl, ← Iso.hom_refl,Iso.image_refl] at d
  change LeV38 (k.J.v) (((k.scan s Z).delta (k.project s k.len Z)).val) (0+k.sky.vol-k.globalSec.vol) at d
  rw [k.globalSec_vol,Sub.delta] at d
  rw [EqAt,Sub.leAt_eye,Sub.leAt_eye]
  rw [Scale.R.val_add,zero_add,Scale.R.val_zero,sub_zero] at d
  have v:=B35.seq d (B35.bound k.sky_vol (sub_zero _).le)
  have i:=D37.lo ((k.project s k.len Z).leak_nonneg (k.scan s Z))
  have j:=D37.lo ((k.scan s Z).leak_nonneg (k.project s k.len Z))
  change k.J.Tiny (max (_-0) 0) at v
  rw [sub_zero,max_eq_left (add_nonneg j i)] at v
  exact ⟨Grow.trans_much (K36.rise i (le_add_of_nonneg_left j)) v,
    Grow.trans_much (K36.rise j (le_add_of_nonneg_right i)) v⟩
variable [Soundness] (hs:s.Good k.f){X Y:k.space.Sub} {U:(z.X s).Sub}
include hs
theorem scan_close (fixed:k.Fixed X) (close:HX.EqAt (NSA.Scale.eye k.J _) X Y) :
    HX.LeAt (NSA.Scale.eye k.T _) (k.scan s X) (k.scan s Y):=by
  rw [Sub.leAt_eye]
  have t:=(close.1.tiny.mono k.tj37).mul_mod ((Slot.nu35 hs.1).mono k.ft37)
  have d:=B35.seq (k.scan_leak hs fixed (fixed.congr close)) (B35.bound t (sub_zero _).le)
  change k.T.Tiny (max (_-0) 0) at d
  rwa [sub_zero,max_eq_left (D37.lo (Sub.leak_nonneg ..))] at d
theorem scan_lands (fixed:k.Fixed X)
    (h:HX.LeAt (NSA.Scale.eye k.J _) ((z.ev s k.len).image X) U) :
    HX.LeAt (NSA.Scale.eye k.T _) (k.scan s X) (k.read s U):=by
  let K:=(z.ev s k.len).stop X U
  have near:HX.EqAt (NSA.Scale.eye k.J _) X K:=by
    refine ⟨Sub.leAt_iff.mpr (fun _ hx=> ?_),.of_le (Hom.stop_le ..)⟩
    exact Sub.mem_inf.mpr ⟨hx,Sub.leAt_iff.mp (Hom.image_leAt.mp h) hx⟩
  let A:=z.powMat k.p₀ k.offset
  have ha:z.ReadyVer k.J A:=⟨z.ok_powMat ..,B35.down (k.fare38.mono k.wj38) (z.ht_nonneg _) (z.ht_powMat ..)⟩
  have va:=(z.action k.live_B).toVertAction
  let u:k.space.Aut:=⟨z.ver k.B A,va.pow_bijective (ha.mod.mono (k.ju37.trans z.gaps_d.1.le))⟩
  have eq:HX.EqAt (NSA.Scale.eye k.J _) X (u.image K):=
    near.trans ((fixed.congr near).pow_eq va (k.ju37.trans z.gaps_d.1.le) (k.fare38.mono k.wj38)).symm
  apply (k.scan_close hs fixed eq).trans
  have m:HX.LeAt (NSA.Scale.eye k.T _) (k.scan s (u.image K)) ((k.command s A).image (k.scan s K)):=by
    have e:=k.scan_ver s ha (u:=u) rfl K
    rw [Sub.leAt_eye]
    unfold Sub.delta at e
    rw [Scale.R.val_add] at e
    exact Grow.trans_much (K36.rise (D37.lo (Sub.leak_nonneg ..))
      (le_add_of_nonneg_right (D37.lo (Sub.leak_nonneg ..)))) (e.mono k.tj37)
  have n:HX.LeAt (NSA.Scale.eye k.T _) ((k.command s A).image (k.scan s K)) ((k.command s A).image (k.project s k.len K)):=by
    rw [Sub.leAt_eye]
    exact D37.td ((k.project_eq_scan s K).2.tiny.mono k.tj37) (Sub.leak_nonneg ..)
      ((k.command s A).leak_image_le ..)
  have live:=k.live38 hs
  apply (m.trans n).trans
  exact .of_le ((k.project_low live k.live_B.mu K).trans
    (k.read_mono live (Hom.image_stop ..)))
set_option maxHeartbeats 500000 in
theorem depicts_eval (fixed:k.Fixed X) (paid:k.Paid s U)
    (land:HX.LeAt (NSA.Scale.eye k.J _) ((z.ev s k.len).image X) U)
    (size:LeV38 (k.f.v) (((z.rad s).hl s U).val) (X.dim.val/k.len*s.nu)) :
    k.Depicts s X U:=by
  refine ⟨fixed,paid,?_⟩
  change k.f.Tiny (_/k.len)
  unfold Sub.delta
  have h:=(k.scan s X).leak_eq (k.read s U)
  rw [sup_comm] at h
  have a:=k.scan_dim hs fixed
  have b:=paid.read_dim hs
  have t:=(k.scan_lands hs fixed land).tiny
  have j:=(k.read s U).leak_eq (k.scan s X)
  rw [h,Scale.R.val_sub] at t
  rw [Scale.R.val_add,h,j,Scale.R.val_sub,Scale.R.val_sub]
  have r:=D37.frac (B35.weaken k.ft37 (B35.right le_rfl a)) k.fl37.mod k.fp37
  have v:=B35.seq (B35.left le_rfl b) size
  have m:=t.mono k.ft37
  have w:=k.fl37.mul_mod m.mod
  rw [mul_comm,← div_eq_mul_inv] at w
  have n:=D37.lo ((k.scan s X).leak_nonneg (k.read s U))
  have u:=D37.lo ((k.read s U).leak_nonneg (k.scan s X))
  rw [h,Scale.R.val_sub] at n
  rw [j,Scale.R.val_sub] at u
  exact pair38 k.fp37 n u w v r
end SQ.Setup
end
end
-- Unit OAI.NumberTheory.RankCircuits.SQ.Clean
section
noncomputable section
namespace SQ.Setup
open Growth NSA Tally HX HX.Obj Square Square.Curve
open scoped Classical
open scoped Square.CastFees HX.Sizes
variable {z:Station} (k:Setup z)
def source (b) (Z:k.space.Sub):=(z.ev k.B b).preimage Z
def loss (b:(Hy ℝ)) (Z:k.space.Sub):z.G.R:=
  (z.V b).dim*(Z.dim/k.space.dim)-(k.source b Z).dim
abbrev debt:=k.loss k.W.v
structure Regular (C:(Hy ℝ)) (Z:k.space.Sub):Prop where
  fixed:k.Fixed Z
  nonneg:0≤C
  small:k.f.Mod C
  bound (U:k.space.Sub) :
    LeV38 (k.T.v) (k.globalSec.d U) (k.globalSec.d Z+C*Z.delta U)
structure Clean (C:(Hy ℝ)) (Z:k.space.Sub):Prop extends k.Regular C Z where
  mod_debt:k.f.Mod (k.debt Z)
def enter (s:Slot):HX.Hom (z.V k.W.v) (z.X s):=
  (z.ver s (z.powMat k.p₀ (- (k.offset:(Hy ℤ))))).comp (z.ev s k.W.v)
def enterY (s:Slot) (p:HPrime):HX.Hom (z.Vy k.W.v p) (z.Y s p (k.coat p)):=
  (z.verY s p .canon (k.coat p) (z.powMat k.p₀ (- (k.offset:(Hy ℤ))))).comp
    (z.ey s p k.W.v)
def loose (s:Slot) (Z:k.space.Sub):=
  (k.enter s).image (k.source k.W.v Z)
section
theorem legal_source:Legal k.source:=
  legal_fun fun _ _ b=>plot_fun fun _ r1 _ u =>
    (((Hom.legal_preimage.map (z.legal_V.map (b.r7 r1))).app (legal_all k.space).plot).app
      ((z.legal_ev.map (legal_all k.B).plot).app (b.r7 r1))).app u
theorem legal_loss:Legal k.loss:=
  legal_fun fun _ _ b=>plot_fun fun _ r1 _ u =>
    by
      have x:=z.legal_V.map (b.r7 r1)
      have a:=(Sub.legal_dim.map (legal_all k.space).plot).app u
      have c:=(Scale.legal_div_const k.space.dim).map a
      exact (Scale.legal_sub.map ((Scale.legal_mul.map (Obj.legal_dim.map x)).app c)).app
        ((Sub.legal_dim.map x).app ((k.legal_source.map (b.r7 r1)).app u))
theorem legal_debt:Legal k.debt:=
  k.legal_loss.app (legal_all k.W.v)
theorem legal_enter:Legal k.enter:=
  legal_fun fun _ _ s =>
    by
      have x:=z.legal_X.map s
      exact ((((Hom.legal_comp.map (legal_all (z.V k.W.v)).plot).app x).app x).app
        ((z.legal_ver.map s).app (legal_all _).plot)).app ((z.legal_ev.map s).app (legal_all k.W.v).plot)
theorem legal_enterY:Legal k.enterY:=
  legal_fun fun _ _ s=>plot_fun fun I r1 _ p =>
    by
      have x:=(s.r7 r1)
      have a:=(z.legal_Y.map x).app p
      have b:=legal_auto Mode.canon I
      have c:=k.coat.legal.map p
      exact ((((Hom.legal_comp.map ((z.legal_Vy.map (legal_all k.W.v).plot).app p)).app (a.app b)).app (a.app c)).app
        (((((z.legal_verY.map x).app p).app b).app c).app (legal_all _).plot)).app
        (((z.legal_ey.map x).app p).app (legal_all k.W.v).plot)
theorem legal_loose:Legal k.loose:=
  legal_fun fun _ _ s=>plot_fun fun _ r1 _ u =>
    (((Hom.legal_image.map (legal_all (z.V k.W.v)).plot).app (z.legal_X.map (s.r7 r1))).app
      (k.legal_enter.map (s.r7 r1))).app ((k.legal_source.app (legal_all k.W.v)).map u)
end
theorem wle38:k.W.v≤k.len:=(Scale.v_strictMono.monotone k.wt38).trans k.len_bounds.1
theorem exp_width:z.Width k.W.v:=⟨zero_le_two.trans k.W.two_le,Scale.le_def.mp k.wd38⟩
theorem ne38 {x:Hy ℝ} (h:1≤x) (m:z.G.Mod x):z.G.res x ≠ 0:=
  (zero_lt_one.trans_le (by simpa using B35.res z.G.mod_one m h)).ne'
theorem m38:z.G.Mod k.m:=by
  apply B35.down ((VF.N36.inv (one_le_two.trans k.W.two_le) (Scale.le_def.mp k.tg37)).add z.G.mod_one)
  · exact trop_hnatCast _
  exact k.m_bounds.2
variable {b:(Hy ℝ)}
theorem loss_eq (hb:z.Width b) (Z) :
    k.loss b Z=z.G.res b*(Z.dim/z.G.res k.len)-(k.source b Z).dim:=by
  rw [loss,z.dim_V hb,k.dim_space]
theorem debt_eq (Z) :
    k.debt Z=k.corr.c*Z.dim-(k.source k.W.v Z).dim:=by
  rw [debt,k.loss_eq k.exp_width]
  change _=(z.G.res k.m)⁻¹*_-_
  have e:z.G.res k.len=z.G.res k.m*z.G.res k.W.v:=by
    rw [k.len_eq,Scale.res_mul k.m38 (Scale.le_def.mp k.wg38)]
  rw [e]
  have p:=ne38 (z:=z) (one_le_two.trans k.W.two_le) (Scale.le_def.mp k.wg38)
  field_simp
theorem source_mono (b):Monotone (k.source b):=
  fun _ _ h=>(z.ev k.B b).preimage_mono h
@[simp] theorem source_top (b):k.source b ⊤ = ⊤ :=by simp [source]
theorem source_bot (hb:z.Width b) (le:b≤k.len):k.source b ⊥ = ⊥ :=by
  have e:=z.ev_inj k.live_B hb (by change LeV38 (z.G.v) (b) (k.len); exact B35.le le)
  simpa [source] using Hom.ker_eq_bot_iff.mpr e
theorem loss_top (b):k.loss b ⊤ = 0:=by
  have h:k.space.dim ≠ 0:=by rw [k.dim_space];exact ne38 (z:=z) ((one_le_two.trans k.W.two_le).trans k.wle38) (k.lm37.mono k.tg37)
  rw [loss,source_top,Sub.dim_top,Sub.dim_top,div_self h,mul_one,sub_self]
theorem loss_bot (hb:z.Width b) (le:b≤k.len):k.loss b ⊥ = 0:=by
  simp [loss,k.source_bot hb le]
@[simp] theorem debt_top:k.debt ⊤ = 0:=k.loss_top _
@[simp] theorem debt_bot:k.debt ⊥ = 0:=k.loss_bot k.exp_width k.wle38
theorem loose_mono (s):Monotone (k.loose s):=
  fun _ _ h=>(k.enter s).image_mono (k.source_mono _ h)
@[simp] theorem loose_bot (s):k.loose s ⊥ = ⊥ :=by
  rw [loose,k.source_bot k.exp_width k.wle38,Hom.image_bot]
variable {s:Slot}
theorem neg_fare:z.fare k.p₀ (- (k.offset:(Hy ℤ))) = -z.fare k.p₀ k.offset:=by
  exact z.fare_neg_exp k.p₀ _
theorem enter_surj (hs:s.Good k.f):(k.enter s).Surjective:=by
  have live:=k.live38 hs
  exact ((z.action live).pow_bijective (z.fee35 (by rw [k.neg_fare];exact (k.fare38.mono k.wd38).neg))).2.comp (z.ev_surj live k.exp_width (B35.le (B35.far (Slot.mu35 hs.1) (Scale.lt_def.mp k.fw38) (zero_lt_two.trans_le k.W.two_le)).le))
theorem loose_top (hs:s.Good k.f):k.loose s ⊤ = ⊤ :=by
  rw [loose,k.source_top,Hom.image_top]
  exact Hom.range_eq_top_iff.mpr (k.enter_surj hs)
variable {X:k.space.Sub} {C C':(Hy ℝ)}
theorem clean_bot (p:0≤C) (m:k.f.Mod C):k.Clean C ⊥ where
  fixed:=ScalarStableFor.bot
  nonneg:=p
  small:=m
  bound U:=by
    rw [Bundle.d_bot]
    simp only [Scale.R.val_zero,zero_add]
    exact B35.le ((show (k.globalSec.d U).val≤0 by simpa using Scale.R.val_le.mpr (k.globalSec_upper U)).trans
      (mul_nonneg p (D37.lo (Sub.delta_nonneg ⊥ U))))
  mod_debt:=by rw [debt_bot];simpa using k.f.mod_zero
theorem clean_top (p:0≤C) (m:k.f.Mod C):k.Clean C ⊤ where
  fixed:=ScalarStableFor.top
  nonneg:=p
  small:=m
  bound U:=by
    rw [Bundle.d_top,k.globalSec_vol]
    simp only [Scale.R.val_zero,zero_add]
    exact B35.le ((show (k.globalSec.d U).val≤0 by simpa using Scale.R.val_le.mpr (k.globalSec_upper U)).trans
      (mul_nonneg p (D37.lo (Sub.delta_nonneg ⊤ U))))
  mod_debt:=by rw [debt_top];simpa using k.f.mod_zero
variable {k}
theorem Regular.mono (h:k.Regular C X) (le:C≤C') (m:k.f.Mod C'):k.Regular C' X:=
  ⟨h.fixed,h.nonneg.trans le,m,fun U=>B35.seq (h.bound U) (B35.le (add_le_add_right (mul_le_mul_of_nonneg_right le (D37.lo (Sub.delta_nonneg ..))) _))⟩
theorem Clean.up (h:k.Clean C X) (le:C≤C') (m:k.f.Mod C'):k.Clean C' X:=
  ⟨h.toRegular.mono le m,h.mod_debt⟩
theorem Regular.mod_height (h:k.Regular C X) :
    k.f.Mod ((k.globalSec.d X).val/k.len):=by
  have t:=h.bound ⊥
  rw [Bundle.d_bot] at t
  rw [Scale.R.val_zero] at t
  have e:=D37.frac (B35.weaken k.ft37 t) k.fl37.mod k.fp37
  have d:=Scale.R.val_le.mpr (Sub.delta_le_dim X ⊥)
  rw [k.dim_space] at d
  have p:=B35.right k.tg37 (Scale.res_approx (k.lm37.mono k.tg37))
  have a:=D37.frac (B35.weaken k.ft37 (B35.seq (B35.le d) p)) k.fl37.mod k.fp37
  rw [div_self k.fp37.ne'] at a
  have b:=B36.scale a h.nonneg h.small
  apply B35.bounded h.small.neg k.f.mod_zero
  · exact B35.combine e b (by simp only [div_eq_mul_inv];apply le_of_eq;ring)
  exact B35.le (div_nonpos_of_nonpos_of_nonneg (by simpa using Scale.R.val_le.mpr (k.globalSec_upper X)) k.fp37.le)
theorem Regular.mod_d (h:k.Regular C X):k.T.Mod (k.globalSec.d X):=by
  simpa only [div_mul_cancel₀ _ k.fp37.ne'] using (h.mod_height.mono k.ft37).mul k.lm37
end SQ.Setup
end
end
-- Unit OAI.NumberTheory.RankCircuits.SQ.SourceVer
section
noncomputable section
namespace SQ.Setup
open Growth NSA Tally HX HX.Obj Square Square.Curve
open scoped Classical
open scoped Square.CastFees HX.Sizes
variable {z:Station} (k:Setup z)
variable {x y:(Hy ℝ)} {X Y:k.space.Sub}
variable {A:z.mat} {u:k.space.Aut}
theorem source_preimage (h:z.Pass x y A) (X) :
    (z.vx x y A).preimage (k.source y X) =
      k.source x ((z.ver k.B A).preimage X):=by
  unfold source
  rw [← Hom.preimage_comp,z.ev_vx k.live_B h,Hom.preimage_comp]
theorem source_one (wx:z.Width x) (wy:z.Width y) (le:x≤y) (X) :
    (z.vx x y 1).preimage (k.source y X)=k.source x X:=by
  rw [k.source_preimage (wx.pass wy (B35.le le)),z.ver_one k.live_B]
  congr 1; apply HX.Obj.Sub.ext;intro u;simp
theorem source_leak (h:z.Pass x y A) (X Y) :
    ((z.vx x y A).image (k.source x X)).leak (k.source y Y) ≤
    ((z.ver k.B A).image X).leak Y:=by
  rw [Hom.leak_image,k.source_preimage h,Hom.leak_image]
  exact (z.ev k.B x).leak_preimage_le ..
theorem source_scalar (fixed:k.Fixed X) {a:z.k.K}
    (h:z.Pass x y (z.scalar a)) (p:k.J.Mod (z.price (z.scalar a))) :
    HX.LeAt (NSA.Scale.eye k.J _) ((z.vx x y (z.scalar a)).image (k.source x X)) (k.source y X):=by
  rw [Sub.leAt_eye]
  exact D37.td (fixed a p).tiny (Sub.leak_nonneg ..) (k.source_leak h X X)
private theorem dim_source_pass (h:z.Pass x y A)
    (hx:x≤k.len) (hu:u.hom=z.ver k.B A) (X) :
    0≤(k.source y (u.image X)).dim-(k.source x X).dim ∧
    (k.source y (u.image X)).dim-(k.source x X).dim≤z.G.res y-z.G.res x:=by
  have e:=k.source_preimage h (u.image X)
  rw [← hu,Iso.preimage_image] at e
  rw [← e, ← z.dim_V h.left, ← z.dim_V h.right]
  have i:((z.ev k.B y).comp (z.vx x y A)).Injective:=by
    rw [z.ev_vx k.live_B h,← hu]
    exact u.injective.comp (z.ev_inj k.live_B h.left (by change LeV38 (_) (x) (k.len);exact B35.le hx))
  have j:(z.vx x y A).Injective:=by
    intro _ a b eq
    exact i (by simp [eq])
  generalize z.vx x y A=f at *
  generalize k.source y _=M
  rw [← j.dim_image (f.preimage M),Hom.image_preimage]
  have d:f.range.dim=(z.V x).dim:=j.rank
  constructor <;> linarith only [d,f.range.dim_inf_add_sup M,(f.range ⊔ M).dim_le,
    Sub.dim_mono (inf_le_right (a:=f.range) (b:=M))]
theorem debt_ver_ht (ha:z.ReadyVer k.f A) (hu:u.hom=z.ver k.B A) (X) :
    |k.debt (u.image X)-k.debt X| ≤z.G.res (z.ht A):=by
  let x:=k.W.v+z.ht A
  have wx:z.Width x:=⟨add_nonneg k.exp_width.1 (z.ht_nonneg _),k.exp_width.2.add (ha.bound.mono (k.fu37.trans z.gaps_d.1.le))⟩
  have e:z.G.res x=z.G.res k.W.v+z.G.res (z.ht A):=
    Scale.res_add (Scale.le_def.mp k.wg38) (ha.bound.mono (k.ft37.trans k.tg37))
  have h:=k.dim_source_pass (A:=A)
    ⟨k.exp_width,wx,ha.ok,B35.le le_rfl⟩ k.wle38 hu X
  have q:=k.dim_source_pass (k.exp_width.pass wx (B35.le (le_add_of_nonneg_right (z.ht_nonneg _))))
    (u:=1) k.wle38 (z.ver_one k.live_B).symm (u.image X)
  rw [Iso.image_one] at q
  unfold debt loss
  rw [Iso.dim_image]
  apply abs_le.mpr
  constructor <;> linarith only [h.1,h.2,q.1,q.2,e]
theorem debt_ver (ha:k.f.Mod (z.price A)) (hu:u.hom=z.ver k.B A) (X) :
    LeV38 (z.u.v) (|(k.debt (u.image X)).val-k.debt X|) (2*z.price A):=by
  obtain ⟨D,N,d,n,b,f⟩ :=z.clear_ver ha k.fu37
  obtain ⟨w,hw,e⟩ :=f k.live_B
  rw [← hu] at e
  have q:=k.debt_ver_ht (u:=w*u) n e X
  rw [Iso.image_mul] at q
  have p:=k.debt_ver_ht d hw (u.image X)
  have l:=B35.resLe z.ug35 (d.bound.mono (k.ft37.trans k.tg37)) p
  have r:=B35.resLe z.ug35 (n.bound.mono (k.ft37.trans k.tg37)) q
  simp only [Scale.R.val_abs,Scale.R.val_sub] at l r
  rw [two_mul]
  apply B35.seq _ (B35.plus b.1 b.2)
  apply B35.seq _ (B35.plus l r)
  apply B35.le
  rw [abs_sub_comm _ (k.debt (u.image X)).val]
  exact abs_sub_le ..
variable {C:(Hy ℝ)}
theorem regular_ver_iff (ha:k.J.Mod (z.price A))
    (hu:u.hom=z.ver k.B A) (X) :
    k.Regular C (u.image X)↔k.Regular C X:=by
  have fixed:=k.fixed_ver_iff ha hu X
  have e (Y):(u.image X).delta (u.image Y)=X.delta Y:=
    u.injective.delta_image ..
  constructor
  · intro h
    refine ⟨fixed.mp h.fixed,h.nonneg,h.small,fun Y=> ?_⟩
    have p:=h.bound (u.image Y)
    rw [e] at p
    exact B35.seq (B35.right k.tj37 (k.d_global_ver ha hu Y)) (B35.seq p
      (B35.plus (B35.left k.tj37 (k.d_global_ver ha hu X)) (B35.le le_rfl)))
  · intro h
    refine ⟨fixed.mpr h.fixed,h.nonneg,h.small,fun Y=> ?_⟩
    rw [← u.image_inv_image Y,e]
    exact B35.seq (B35.left k.tj37 (k.d_global_ver ha hu (u⁻¹.image Y))) (B35.seq (h.bound _)
      (B35.plus (B35.right k.tj37 (k.d_global_ver ha hu X)) (B35.le le_rfl)))
theorem clean_ver_iff (ha:k.f.Mod (z.price A))
    (hu:u.hom=z.ver k.B A) (X) :
    k.Clean C (u.image X)↔k.Clean C X:=by
  have r:=k.regular_ver_iff (C:=C) (ha.mono (k.ft37.trans k.tj37)) hu X
  have d:=k.debt_ver ha hu X
  have t:=bill38 k.fu37 d ((B35.twoMod k.f).mul ha)
  exact ⟨fun h=>⟨r.mp h.toRegular,t.mp h.mod_debt⟩,fun h=>⟨r.mpr h.toRegular,t.mpr h.mod_debt⟩⟩
end SQ.Setup
end
end
-- Unit OAI.NumberTheory.RankCircuits.SQ.Tight
section
noncomputable section
namespace SQ
open Growth NSA Tally HX HX.Obj Square Square.Curve
open scoped Classical
open scoped Square.CastFees
class Tight:Prop where
  loss_nonneg {z:Station} {k:Setup z} {Z} (h:k.Fixed Z)
      {b:(Hy ℝ)} (lo:0≤b) (hi:b≤2*k.W.v) :
    LeV38 (k.W.v) (0) (k.loss b Z)
  loss_le {z:Station} {k:Setup z} {Z} (h:k.Fixed Z)
      {b:(Hy ℝ)} (lo:0≤b) (hi:b≤k.W.v) :
    LeV38 (k.W.v) (k.loss b Z) (2*(k.debt Z).val)
  source_upper {z:Station} {k:Setup z} {C Z} (h:k.Regular C Z)
      {b:(Hy ℝ)} (lo:0≤b) (hi:b≤2*k.W.v) (U) :
    LeV38 (k.W.v) ((z.sec b).d U) (b*(k.globalSec.d Z).val/k.len+C*((k.loss b Z).val+(k.source b Z).delta U))
  source_lower {z:Station} {k:Setup z} {C Z} (h:k.Regular C Z)
      {b:(Hy ℝ)} (lo:0≤b) (hi:b≤2*k.W.v) :
    LeV38 (k.W.v) (b*(k.globalSec.d Z).val/k.len-C*(k.loss b Z).val) ((z.sec b).d (k.source b Z))
  spec_enter {z:Station} (k:Setup z) {s:Slot} (hs:s.Good k.f)
      {p} (hp:z.Has p) :
    (z.sec k.W.v).Spec (k.skin s) p (k.enter s) (k.enterY s p)
  loose {z:Station} {k:Setup z} {s:Slot} (hs:s.Good k.f)
      {C Z} (h:k.Clean C Z) :
    k.Depicts s Z (k.loose s Z)
  loose_rebate {z:Station} {k:Setup z} {s:Slot} (hs:s.Good k.f)
      {C Z} (h:k.Clean C Z) :
    LeV38 (k.f.v) (- ((k.body s 0).d (k.loose s Z)).val +
      (Scale.sumOn k.roof.pays
        ((z.sec k.W.v).refund (k.skin s) (k.enter s) (k.source k.W.v Z) ⊥)).val) ((C+s.nu)*((k.debt Z).val+s.mu)+C*(k.debt Z).val)
namespace Setup
variable {z:Station} {k:Setup z} {s:Slot}
    {Z:k.space.Sub} {U:(z.X s).Sub} {C:(Hy ℝ)}
variable [Tight]
theorem debt_nonneg (h:k.Fixed Z) :
    LeV38 (k.W.v) (0) (k.debt Z):=
  Tight.loss_nonneg h k.exp_width.1 (by rw [two_mul];exact le_add_of_nonneg_left k.exp_width.1)
variable [Soundness]
theorem Depicts.ev_source (hs:s.Good k.f) (h:k.Depicts s Z U)
    (clean:k.Clean C Z) {b:(Hy ℝ)} (lo:0≤b) (hi:b≤k.W.v) :
    HX.LeAt (NSA.Scale.eye k.f _) ((z.ev s b).image (k.source b Z)) U:=by
  have t:=Tight.loose hs clean
  have live:=k.live38 hs
  let e:(Hy ℤ):=k.offset
  have stable:HX.LeAt (NSA.Scale.eye k.f _) ((z.ver s (z.powMat k.p₀ e)).image (k.loose s Z)) (k.loose s Z):=
    t.paid.invariant hs (show k.W.Mod (z.price (z.powMat k.p₀ e)) from B35.down k.fare38.abs (z.price_nonneg _) (z.price_powMat ..))
  refine (LeAt.of_le ?_).trans (stable.trans (t.unique hs h).1)
  rw [loose,enter, ← Hom.image_comp, ← Hom.comp_assoc,
    (z.turn_inverse live (k.fare38.mono k.wd38)).1,Hom.id_comp]
  have wb:z.Width b:=⟨lo,B35.down k.exp_width.2 lo hi⟩
  have p:=z.ev_vx live (wb.pass k.exp_width (B35.le hi))
  rw [z.ver_one live,Hom.id_comp] at p
  rw [← p,Hom.image_comp]
  exact Hom.image_mono _ (Hom.image_le.mpr (k.source_one wb k.exp_width hi Z).ge)
end Setup
end SQ
end
end
end
theorem D37.positive38 {G:NSA.Scale} {x:G.R} (p:0<x):0<x.val:=by
  simpa only [NSA.Scale.R.val_zero] using NSA.Scale.R.val_lt.mpr p
namespace C38
open NSA OAI_S2Pin.NumberTheory.RankCircuits.Growth
variable {g G:Scale} {a b x y:G.R} {r:Hy ℝ}
theorem rise (u:g≤G) (h:g.Mod r):Growth.Grow (G.res g.v).val r 1:=by
  have m:=Scale.res_approx (G:=G) (Scale.le_def.mp u)
  have n: |g.v-(G.res g.v).val| ≤1:=le_of_not_ge fun e=>m (Grow.of_abs_le (by rwa [abs_one]))
  apply Grow.mono_scale h
  have j:=g.two_le
  change Growth.Grow _ (max 2 |g.v|) 1
  rw [abs_of_nonneg (zero_le_two.trans j),max_eq_right j]
  have t:=Grow.add (Grow.refl (g:=(G.res g.v).val) 1) (K36.same (G.res g.v).val)
  exact Grow.trans (K36.rise (zero_le_two.trans j) (by linarith [(abs_le.mp n).2])) t
theorem interval {l t:Hy ℝ} (u:g≤G) (m:g.Mod l) (n:g.Mod r) (h:l<t∧t≤r) :
    Growth.Grow (G.res g.v).val t 1:=
  rise u (Z37.absmod (m.abs.add n.abs) (abs_le.mpr (by
    constructor <;> linarith only [h.1,h.2,le_abs_self l,neg_le_abs l,le_abs_self r,neg_le_abs r])))
theorem changeG (u:g≤G):Growth.Grow (G.res g.v) x y↔Growth.Grow g.v x.val y.val:=by
  change Growth.Grow (G.res g.v).val x.val y.val↔_
  exact ⟨fun h=>Grow.mono_scale h ((B35.twoMod g).max (B35.resMod u (B35.selfMod g)).abs),
    fun h=>Grow.mono_scale h (rise u ((B35.twoMod g).max (B35.selfMod g).abs))⟩
theorem pass (u:g≤G):AlmostLE (G.res g.v) x y↔AlmostLE g.v x.val y.val:=
  not_congr (changeG (x:=1) (y:=max (x-y) 0) u)
theorem same (u:g≤G):AlmostEq (G.res g.v) x y↔AlmostEq g.v x.val y.val:=
  not_congr (changeG (x:=1) (y:=x-y) u)
end C38
-- Unit OAI.NumberTheory.RankCircuits.WFlags.Dye
section
noncomputable section
section
open NSA Growth Tally HX HX.Obj
namespace HX.CutMap
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {κH:HX.Sig G} {H:HX G κH} {X:C.Obj} {Y:H.Obj}
variable (f:CutMap X Y)(k:G.R)
def Homothetic:= ∀ u:X.Sub,(f u).dim=k*u.dim
namespace Homothetic
variable {f k} (h:f.Homothetic k)
include h
lemma dim (u):(f u).dim=k*u.dim:=h u
lemma total:Y.dim=k*X.dim:=by simpa [f.top] using h ⊤
lemma meet (u v) :
    k*(u ⊓ v).dim≤(f u ⊓ f v).dim:=by
  rw [←h]
  exact Sub.dim_mono (le_inf (f.mono inf_le_left) (f.mono inf_le_right))
lemma leak (u v):(f u).leak (f v)≤k*u.leak v:=by
  rw [Sub.leak,Sub.leak,h u,mul_sub]
  gcongr; exact h.meet _ _
variable (F B:X.Flag)
end Homothetic
lemma Homothetic.over {f:CutMap X Y} {k:G.R} (h:f.Homothetic k) (F B:X.Flag):(f.map F).over (f.map B)≤k*F.over B:=by
  simp only [Flag.over_layer,←Piece.integral_smul]
  with_reducible_and_instances apply Piece.Layer.both
  intro x
  simp only [Piece.Layer.Rule.Goal,Flag.overDensity_val,Piece.smul_val]
  exact h.leak _ _
namespace Homothetic
variable {f k} (h:f.Homothetic k)
include h
variable (F B:X.Flag)
lemma d₁:(f.map F).d₁ (f.map B)≤k*F.d₁ B:=by
  rw [Flag.d₁,Flag.d₁,mul_add]
  exact add_le_add (h.over ..) (h.over ..)
lemma tr:(f.map F).tr=k*F.tr:=by
  unfold Flag.tr
  simp only [Flag.lift_layer _ _ (Sub.legal_dim.app (legal_all _)),←Piece.integral_smul]
  with_reducible_and_instances apply Piece.Layer.both
  intro x
  simp only [Piece.Layer.Rule.Goal,Flag.density_val,Piece.smul_val]
  rw [cut_map,←map_zero f,cut_map,h,h,mul_sub]
lemma meet_eq {u v} (com:u≤v∨v≤u) :
    (f u ⊓ f v).dim=k*(u ⊓ v).dim:=by
  rcases com with l|l
  · rw [inf_of_le_left l,inf_of_le_left (f.mono l),h]
  · rw [inf_of_le_right l,inf_of_le_right (f.mono l),h]
lemma moment (u):k*F.moment u≤(f.map F).moment (f u):=by
  unfold Flag.moment
  simp (disch:=exact legal_fun fun _ _ b=>(Sub.legal_dim.app (legal_all _)).map (((Sub.legal_inf.app (legal_all _)).app (legal_all _)).map b)) only [Flag.lift_layer,←Piece.integral_smul]
  with_reducible_and_instances apply Piece.Layer.both
  intro x
  simp only [Piece.Layer.Rule.Goal,Flag.density_val,Piece.smul_val]
  rw [←map_zero f,cut_map,cut_map,mul_sub,h.meet_eq (v:=(0:X.Flag).cut x)
    (by rw [Flag.cut_zero]; split <;> simp)]
  exact sub_le_sub_right (h.meet ..) _
lemma moment_zero (x) :
    (f.map F).moment (f ((0:X.Flag).cut x))=k*F.moment ((0:X.Flag).cut x):=by
  rw [Flag.cut_zero]; split
  · simp [f.top,h.tr]
  · simp [f.bot]
lemma pair:k*F.pair B≤(f.map F).pair (f.map B):=by
  unfold Flag.pair
  simp only [Flag.lift_layer _ _ ((Flag.legal_moment.app (legal_all _)).app (legal_all _)),←Piece.integral_smul]
  with_reducible_and_instances apply Piece.Layer.both
  intro x
  simp only [Piece.Layer.Rule.Goal,Flag.density_val,Piece.smul_val]
  rw [←map_zero f,cut_map,cut_map,mul_sub,h.moment_zero]
  exact sub_le_sub_right (h.moment ..) _
lemma pair_exact (e: ∀ x y,
      f (F.cut x) ⊓ f (B.cut y)=f (F.cut x ⊓ B.cut y)) :
    (f.map F).pair (f.map B)=k*F.pair B:=by
  unfold Flag.pair
  simp only [Flag.lift_layer _ _ ((Flag.legal_moment.app (legal_all _)).app (legal_all _)),←Piece.integral_smul]
  with_reducible_and_instances apply Piece.Layer.both
  intro x
  simp only [Piece.Layer.Rule.Goal,Flag.density_val,Piece.smul_val]
  rw [←map_zero f,cut_map,cut_map,mul_sub,h.moment_zero]
  congr 1
  unfold Flag.moment
  simp (disch:=exact legal_fun fun _ _ b=>(Sub.legal_dim.app (legal_all _)).map (((Sub.legal_inf.app (legal_all _)).app (legal_all _)).map b)) only [Flag.lift_layer,←Piece.integral_smul]
  with_reducible_and_instances apply Piece.Layer.both
  intro y
  simp only [Piece.Layer.Rule.Goal,Flag.density_val,Piece.smul_val]
  rw [←map_zero f,cut_map,cut_map,mul_sub,h.meet_eq (v:=(0:X.Flag).cut y)
    (by rw [Flag.cut_zero]; split <;> simp),e x y,h]
lemma pair_self:(f.map F).pair (f.map F)=k*F.pair F:=by
  apply h.pair_exact
  intro x y
  rcases le_total x y with l | l
  · rw [inf_of_le_right (F.antitone l),inf_of_le_right (f.mono (F.antitone l))]
  · rw [inf_of_le_left (F.antitone l),inf_of_le_left (f.mono (F.antitone l))]
end Homothetic
end HX.CutMap
namespace Square.Curve.Bundle
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {κH:HX.Sig G} {H:HX G κH} {t:Roof G} {W:Curve C H t}
  {X Y:C.Obj} {X' Y':HPrime→H.Obj} {p:HPrime}
  (a:W.Bundle X X') (b:W.Bundle Y Y')
variable [W.Sound] (hp:p ∈ t.primes)
lemma dye_homothetic:(a.dye hp).Homothetic (G.res t.bar):=a.dim_red hp
include hp
variable (F B:X.Flag)
lemma dy_mono:Monotone (a.dy p):=by
  intro F B h; rw [a.dy_eq hp,a.dy_eq hp]; exact CutMap.map_mono _ h
lemma over_dy :
    (a.dy p F).over (a.dy p B)≤G.res t.bar*F.over B:=by
  rw [a.dy_eq hp,a.dy_eq hp]
  exact (a.dye_homothetic hp).over ..
lemma d₁_dy :
    (a.dy p F).d₁ (a.dy p B)≤G.res t.bar*F.d₁ B:=by
  rw [a.dy_eq hp,a.dy_eq hp]
  exact (a.dye_homothetic hp).d₁ ..
lemma tr_dy:(a.dy p F).tr=G.res t.bar*F.tr:=by
  rw [a.dy_eq hp]
  exact (a.dye_homothetic hp).tr F
lemma pair_dy:G.res t.bar*F.pair B≤(a.dy p F).pair (a.dy p B):=by
  rw [a.dy_eq hp,a.dy_eq hp]
  exact (a.dye_homothetic hp).pair ..
lemma self_dy:(a.dy p F).pair (a.dy p F)=G.res t.bar*F.pair F:=by
  rw [a.dy_eq hp]
  exact (a.dye_homothetic hp).pair_self F
lemma dy_shift (x m):a.dy p (F.shift x m)=(a.dy p F).shift x m:=by
  rw [a.dy_eq hp,a.dy_eq hp,CutMap.map_shift]
lemma dy_scale (x m):a.dy p (F.scale x m)=(a.dy p F).scale x m:=by
  rw [a.dy_eq hp,a.dy_eq hp,CutMap.map_scale]
lemma dy_within {F:X.Flag} {l r} (h:F.Within l r) :
    (a.dy p F).Within l r:=by rw [a.dy_eq hp]; exact h.map _
lemma dy_on {F:X.Flag} {s} (h:F.On s) :
    (a.dy p F).On s:=by rw [a.dy_eq hp]; exact h.map _
omit hp
variable {a b F}
variable {f:HX.Hom X Y} {f':HX.Hom (X' p) (Y' p)}
lemma Spec.dy_via (hf:a.Spec b p f f') {Z} (h:F.Via f Z) :
    (a.dy p F).Via f' (b.dy p Z):=by
  intro x
  rw [cut_dy a hf.mem,cut_dy b hf.mem]
  exact (hf.red_image _).trans (b.red_mono hf.mem (h x))
lemma Spec.dy_leak (hf:a.Spec b p f f') (F:X.Flag) (Z:Y.Flag) :
    (a.dy p F).leak f' (b.dy p Z)≤G.res t.bar*F.leak f Z:=by
  simp only [Flag.leak_layer,←Piece.integral_smul]
  with_reducible_and_instances apply Piece.Layer.both
  intro x
  simp only [Piece.Layer.Rule.Goal,Flag.leakDensity_val,Piece.smul_val]
  rw [cut_dy a hf.mem,cut_dy b hf.mem]
  exact (Sub.leak_mono_left (hf.red_image _) _).trans (b.red_leak hf.mem ..)
lemma Spec.dy_move {u:HX.Obj.Iso X Y} {v:HX.Obj.Iso (X' p) (Y' p)}
    (h:a.Spec b p u.hom v.hom) (F:X.Flag) :
    b.dy p (u.move F)=v.move (a.dy p F):=by
  apply HX.Obj.Flag.ext;intro x
  rw [cut_dy b h.mem,Iso.cut_move,Iso.cut_move,cut_dy a h.mem,h.red_eq v.injective]
end Square.Curve.Bundle
end
end
end
-- Unit OAI.NumberTheory.RankCircuits.WFlags.Lift
section
noncomputable section
section
open NSA Growth Tally HX HX.Obj
variable {G g:Scale}
variable {κC:HX.Sig G} {C:HX G κC} {V:C.Obj} {X Y:V.Flag}
section
variable {F:Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
private theorem nearScale {g t:F} (e: |g-t| ≤1) :
    Growth.Grow t (max 2 |g|) 1:=by
  have a: |g| ≤1 + |t| :=by
    calc
      _ = |g-t+t| :=by rw [sub_add_cancel]
      _≤ |g-t| + |t| :=abs_add_le ..
      _≤_:=add_le_add e le_rfl
  have m:=OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.scale_self t
  have l:=Growth.two_le_scale t
  have b:max 2 |g| ≤1+Growth.scale t:=
    max_le (l.trans (le_add_of_nonneg_left zero_le_one))
      (a.trans (add_le_add le_rfl (le_max_right ..)))
  have u:=OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.add (OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.refl (1:F)) m
  apply OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.trans _ u
  apply OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.of_abs_le
  rw [abs_of_pos (show 0<max 2 |g| from Growth.scale_pos g)]
  exact b.trans (le_abs_self _)
private theorem nearGrowth {g t x y:F} (e: |g-t| ≤1) :
    Growth.Grow g x y↔Growth.Grow t x y:=by
  exact ⟨fun h=>h.mono_scale (nearScale e),fun h=>h.mono_scale
    (nearScale (by rwa [abs_sub_comm]))⟩
private theorem perturb {g x y K:F} (bad: ¬ OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE g x y) (km:Growth.Grow g K 1) :
    ∃ d:F,0<d∧Growth.Grow g d 1∧Growth.Grow g d⁻¹ 1∧ ¬ OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE g x (y+4*K*d):=by
  let v:=x-y
  have vl:Growth.Grow g 1 (max v 0):=Classical.byContradiction bad
  have vp:0<v:=by
    apply lt_of_not_ge
    intro q
    rw [max_eq_right q] at vl
    exact one_ne_zero vl.eq_zero
  rw [max_eq_left vp.le] at vl
  let b:=10*(1 + |K|)
  have base:0<b:=by unfold b; positivity
  have num:0<min 1 v:=lt_min zero_lt_one vp
  let d:=min 1 v/b
  have p:0<d:=div_pos num base
  have dm:Growth.Grow g d 1:=by
    apply OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.of_abs_le
    rw [abs_of_pos p,abs_one]
    apply (div_le_iff₀ base).mpr
    unfold b
    linarith only [min_le_left (1:F) v,abs_nonneg K]
  have bk:Growth.Grow g b 1:=by
    have k:Growth.Grow g |K| 1:=OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.trans (OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.of_abs_le (abs_abs K).le) km
    simpa [nsmul_eq_mul,b,mul_add] using
      (OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.nsmul (g:=g) (1+|K|) 10).trans ((OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.refl 1).add k)
  have w:Growth.Grow g 1 (min 1 v):=by
    rcases le_total 1 v with hv|hv
    · rw [min_eq_left hv]; exact OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.refl _
    · rw [min_eq_right hv]; exact vl
  have di:Growth.Grow g d⁻¹ 1:=by
    simpa [d,div_eq_mul_inv,num.ne',base.ne',mul_comm] using
      (bk.trans w).mul (OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.refl ((min 1 v)⁻¹))
  refine ⟨d,p,dm,di,?_⟩
  have e:4*K*d≤v/2:=by
    unfold d
    rw [←mul_div_assoc,div_le_iff₀ base]
    unfold b
    linarith [mul_nonneg vp.le (abs_nonneg K),
      mul_le_mul_of_nonneg_left (min_le_right (1:F) v) (abs_nonneg K),
      mul_le_mul_of_nonneg_right (le_abs_self K) num.le]
  intro err
  apply err
  let q:=max (x-(y+4*K*d)) 0
  have z:v≤q+q:=by
    unfold q
    unfold v at *
    linarith only [e,le_max_left (x-(y+4*K*d)) 0]
  refine vl.trans (OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.trans (OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.of_abs_le ?_) ((OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.refl q).add (OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.refl q)))
  rw [abs_of_pos vp]
  exact z.trans (le_abs_self _)
private theorem moveAlmost {g x y a c:F} (rearr:x-y≤a-c) (core:OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE g a c) :
    OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE g x y:=by
  intro z
  apply core
  refine OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.trans z (OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.of_abs_le ?_)
  rw [abs_of_nonneg (le_max_right ..),abs_of_nonneg (le_max_right ..)]
  exact max_le_max rearr le_rfl
private theorem moveModerate {g t x y:F} (e: |g-t| ≤1)
    (a: |x-y| ≤1) (m:Growth.Grow g x 1):Growth.Grow t y 1:=by
  apply (nearGrowth e).mp
  have h:Growth.Grow g (y-x) 1:=OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.of_abs_le (by rwa [abs_one,abs_sub_comm])
  simpa only [sub_add_cancel] using h.add m
private theorem shrinkAdd {g x y r s:F}
    (a:OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE g 0 x) (b:OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE g 0 y) (e:r-s = -x + -y):OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE g r s:=by
  intro p
  rw [e] at p
  by_cases z: -x≤ -y
  · apply b
    refine OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.trans p (OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.trans (OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.of_abs_le ?_) ((OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.refl _).add (OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.refl _)))
    rw [zero_sub,abs_of_nonneg (le_max_right ..),abs_of_nonneg
      (add_nonneg (le_max_right ..) (le_max_right ..))]
    exact max_le (add_le_add (z.trans (le_max_left ..)) (le_max_left ..))
      (add_nonneg (le_max_right ..) (le_max_right ..))
  · apply a
    refine OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.trans p (OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.trans (OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.of_abs_le ?_) ((OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.refl _).add (OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.refl _)))
    rw [zero_sub,abs_of_nonneg (le_max_right ..),abs_of_nonneg
      (add_nonneg (le_max_right ..) (le_max_right ..))]
    exact max_le (add_le_add (le_max_left ..) ((le_of_not_ge z).trans (le_max_left ..)))
      (add_nonneg (le_max_right ..) (le_max_right ..))
end
private theorem residueGap {x:(Hy ℝ)} (m:G.Mod x) :
    |x-(G.res x).val| ≤1:=by
  apply le_of_not_ge
  intro e
  exact Scale.res_approx m (OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.of_abs_le (by rwa [abs_one]))
private theorem liftModerate (hg:g≤G) (x:G.R) :
    g.Mod x.val↔Growth.Grow (G.res g.v) x 1:=
  nearGrowth (x:=x.val) (y:=1) (residueGap (G:=G) (Scale.le_def.mp hg))
namespace HX.Obj.Flag
lemma Fits.far (hx:X.Fits g) {t} (h: ¬ g.Mod t) :
    X.cut t=(0:V.Flag).cut t:=by
  obtain ⟨b,_,m,hb⟩ :=hx.bound
  have q:b< |t| :=by
    apply lt_of_not_ge
    intro e
    exact h (OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.trans (OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.of_abs_le (e.trans (le_abs_self _))) m)
  rw [cut_zero]
  split
  · rename_i n
    rw [abs_of_nonpos n] at q
    exact hb.low (by linarith only [q])
  · rename_i n
    rw [abs_of_pos (lt_of_not_ge n)] at q
    exact hb.high q
lemma lift_lip (X Y:V.Flag) (f:V.Sub→G.R) (K:G.R)
    (lip: ∀ u v, |f u-f v| ≤K*(u.leak v+v.leak u))
    (l:Legal f:=by solve_by_elim [legal_all,constPlot38]) :
    |X.lift f-Y.lift f| ≤K*X.d₁ Y:=by
  rw [abs_le]
  unfold Flag.d₁
  constructor
  all_goals
    simp only [Flag.over_layer,Flag.lift_layer _ _ l,←Piece.integral_add,←Piece.integral_sub,←Piece.integral_smul,←Piece.integral_neg]
    with_reducible_and_instances apply Piece.Layer.both
    intro t
    simp only [Piece.Layer.Rule.Goal,Flag.density_val,Flag.overDensity_val,Piece.add_val,Piece.sub_val,Piece.smul_val,Piece.neg_val]
    linarith [abs_le.mp (lip (X.cut t) (Y.cut t))]
lemma Fits.lift_through (hx:X.Fits g) (hg:g≤G) (f:V.Sub→G.R)
    (lo:f ⊥ = 0) (hi:f ⊤ = 0)
    (h: ∀ u,OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (G.res g.v) (0) (f u))
    (l:Legal f:=by solve_by_elim [legal_all,constPlot38]) :
    OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (G.res g.v) (0) (X.lift f):=by
  simp only [Flag.lift_layer _ _ l]
  with_reducible_and_instances apply Piece.Layer.right
  intro t
  simp only [Piece.Layer.Rule.Goal,Piece.zero_val,Flag.density_val]
  by_cases m:g.Mod t
  · right; refine ⟨?_,C38.rise hg m⟩
    rw [cut_zero]; split <;> simpa [lo,hi] using h (X.cut t)
  · left; simp [hx.far m]
end HX.Obj.Flag
structure LiftSpec (g:Scale) (f:V.Sub→G.R) (K:G.R):Prop where
  mono:g≤G
  legal_f:Legal f
  super (u v):OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (G.res g.v) (f u+f v) (f (u ⊓ v)+f (u ⊔ v))
  lip (u v): |f u-f v| ≤K*(u.leak v+v.leak u)
  nonneg:0≤K
  bound:g.Mod (K*V.dim:G.R)
namespace LiftSpec
variable {f:V.Sub→G.R} {K:G.R} (h:LiftSpec g f K)
include h
lemma sort (hx:X.Fits g) (hy:Y.Fits g) :
    OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (G.res g.v) (X.lift f+Y.lift f) ((X ⊓ Y).lift f+(X ⊔ Y).lift f):=by
  have lf:Legal f:=h.legal_f
  simp only [Flag.lift_layer _ _ lf,←Piece.integral_add]
  with_reducible_and_instances apply Piece.Layer.both
  intro t
  simp only [Piece.Layer.Rule.Goal,Flag.density_val,Piece.add_val]
  by_cases m:g.Mod t
  · right; refine ⟨?_,C38.rise h.mono m⟩
    rw [Flag.cut_inf,Flag.cut_sup]
    exact moveAlmost (by apply le_of_eq;abel) (h.super (X.cut t) (Y.cut t))
  · left; simp [hx.far m,hy.far m]
set_option maxHeartbeats 500000 in
lemma defect (F:V.Frame) (small:g.Mod (hcard F.index)) (u) :
    OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (G.res g.v) (0) (F.defect f u):=by
  have lf:Legal f:=h.legal_f
  have card:=D37.grow (x:=G.res (hcard F.index)) h.mono (B35.resMod h.mono small)
  let w (i:F.index):=Frame.gap f (F.pre i) (F.post i ⊓ u)
  have lw:Legal w:=legal_fun fun P _ i=>
    (((Frame.legal_gap.map (legal_auto V P)).app (lf P)).app
      (F.legal_pre.map i)).app (((Sub.legal_inf.map (legal_auto V P)).app
      (F.legal_post.map i)).app (legal_auto u P))
  change OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (G.res g.v) 0 (Scale.sum w)
  have : Testable F.index:=Scale.Small.testable G _
  by_cases ne:Nonempty F.index
  swap
  · exact Growth.AlmostLE.of_le (Scale.sum_nonneg lw fun i=>(ne ⟨i⟩).elim)
  obtain ⟨i,b⟩:=lw.exists_min
  have z:=Scale.sum_mono (legalK (w i)) lw b
  rw [Scale.sum_const] at z
  have p:=B35.nonneg (small.mono h.mono) (trop_hnatCast _)
  apply Growth.AlmostLE.trans _ (Growth.AlmostLE.of_le z)
  rw [←mul_zero (G.res (hcard F.index))]
  refine Growth.AlmostLE.mul_left_nonneg ?_ p card
  unfold w Frame.gap
  exact moveAlmost (by apply le_of_eq; abel) (h.super (F.pre i) (F.post i ⊓ u))
lemma grain_add (hx:X.Fits g) (hy:Y.Fits g) {s:Grain G}
    (ox:X.On s) (oy:Y.On s) (mc:g.Mod s.card) :
    OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (G.res g.v) (X.lift f+Y.lift f) ((X+Y).lift f):=by
  have lf:Legal f:=h.legal_f
  obtain ⟨F,x,y,o,_,_,eq⟩ :=ox.frame oy
  have small:g.Mod (hcard F.index):=by
    have mul (n:(Hy ℕ)):((n*n:(NSA.fixed Nat)):(NSA.fixed Real))=(n:(NSA.fixed Real))*(n:(NSA.fixed Real)):=hnatCast_mul n n
    rw [eq,mul]
    exact mc.mul mc
  have p {Z:V.Flag} (hz:Z.Fits g):OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (G.res g.v) (0) (Z.lift (F.defect f)):=
    hz.lift_through h.mono _ (F.defect_bot f) (F.defect_top f) (h.defect F small) ((F.legal_defect.app lf))
  rw [x.lift_add y o f lf]
  exact shrinkAdd (p hx) (p hy) (by abel)
set_option maxHeartbeats 500000 in
lemma grain_error (hx:X.Fits g) (hy:Y.Fits g)
    (d:(Hy ℝ)) (hd:0<d) (md:g.Mod d) (nd:g.Mod d⁻¹) :
    OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (G.res g.v) (X.lift f+Y.lift f) ((X+Y).lift f+4*(K*V.dim)*G.res d):=by
  have hg:=h.mono
  have lf:Legal f:=h.legal_f
  have dr:0≤G.res d:=by
    rw [← Scale.res_zero (G:=G)]
    apply (Scale.res_le_iff G.mod_zero (md.mono hg)).mpr
    change G.Tiny (max (0-d) 0)
    rw [max_eq_right (sub_nonpos.mpr hd.le)]
    exact G.tiny_zero
  obtain ⟨b,bn,mb,hx',hy'⟩ :=hx.both hy
  let s:=Grain.mesh G (-b) b d ((neg_nonpos.mpr bn).trans bn) hd
    (mb.neg.mono hg) (mb.mono hg) (nd.mono hg)
  have w:s.HasMesh (-b) b _ d:=Grain.mesh_spec
  have wx:X.Within s.lo s.hi:=by rw [w.lo,w.hi]; exact hx'
  have wy:Y.Within s.lo s.hi:=by rw [w.lo,w.hi]; exact hy'
  let r (Z:V.Flag):=Z.round s.ends
  have o Z:(r Z).On s:=Flag.round_on ..
  have fi Z:(r Z).Fits g:=(o Z).within.fits
    (by rw [w.lo]; exact mb.neg) (by rw [w.hi]; exact mb)
  have ds (Z:V.Flag) (u:Z.Within s.lo s.hi):Z.d₁ (r Z)≤G.res d*V.dim:=by
    obtain ⟨l,e⟩ :=u.round_bounds s.ends w.fine (md.mono hg)
    simpa only [max_eq_left dr] using Flag.d₁_le_of_bracket l e
  have card:(s.card:(Hy ℝ))≤(b - -b)/d+2:=Grain.mesh_card
  have mc:g.Mod (s.card:(Hy ℝ)):=by
    have mt:g.Mod 2:=by simpa only [one_add_one_eq_two] using g.mod_one.add g.mod_one
    have q:=((mb.sub mb.neg).mul nd).add mt
    rw [div_eq_mul_inv] at card
    refine OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.trans (OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.of_abs_le ?_) q
    rw [abs_of_nonneg (trop_hnatCast _)]
    exact card.trans (le_abs_self _)
  have core:=h.grain_add (fi X) (fi Y) (o X) (o Y) mc
  have lx:=abs_le.mp (X.lift_lip (r X) _ _ h.lip lf)
  have ly:=abs_le.mp (Y.lift_lip (r Y) _ _ h.lip lf)
  have la:=abs_le.mp ((X+Y).lift_lip (r X+r Y) _ _ h.lip lf)
  have ux:=mul_le_mul_of_nonneg_left (ds X wx) h.nonneg
  have uy:=mul_le_mul_of_nonneg_left (ds Y wy) h.nonneg
  have add:(X+Y).d₁ (r X+r Y)≤X.d₁ (r X)+Y.d₁ (r Y):=Flag.d₁_add_add ..
  have ua:=mul_le_mul_of_nonneg_left add h.nonneg
  have rearr:X.lift f+Y.lift f-((X+Y).lift f+4*(K*V.dim)*G.res d) ≤
      (r X).lift f+(r Y).lift f-(r X+r Y).lift f:=by
    linarith only [lx.2,ly.2,la.1,ux,uy,ua]
  exact moveAlmost rearr core
set_option maxHeartbeats 500000 in
lemma add (hx:X.Fits g) (hy:Y.Fits g) :
    OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (G.res g.v) (X.lift f+Y.lift f) ((X+Y).lift f):=by
  by_contra bad
  have hg:=h.mono
  have km:=(liftModerate hg (K*V.dim)).mp h.bound
  obtain ⟨d,p,dm,di,e⟩ :=perturb bad km
  have err:=h.grain_error hx hy d.val (D37.positive38 p)
    ((liftModerate hg d).mpr dm) ((liftModerate hg d⁻¹).mpr di)
  rw [Scale.res_val] at err
  exact e err
set_option maxHeartbeats 500000 in
lemma seg (hx:X.Fits g) (hy:Y.Fits g) {t:(Hy ℝ)} (lo:0≤t) (hi:t≤1) :
    OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (G.res g.v) ((1-G.res t)*X.lift f+G.res t*Y.lift f) ((X.seg Y t).lift f):=by
  have lf:Legal f:=h.legal_f
  have mt:g.Mod t:=OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.of_abs_le
    ((abs_of_nonneg lo).le.trans (hi.trans (le_abs_self _)))
  have ma:=mt.mono h.mono
  have nn:0≤G.res t:=by
    rw [← Scale.res_zero (G:=G)]
    apply (Scale.res_le_iff G.mod_zero ma).mpr
    change G.Tiny (max (0-t) 0)
    rw [max_eq_right (sub_nonpos.mpr lo)]
    exact G.tiny_zero
  have ub:G.res t≤1:=by
    rw [← Scale.res_one (G:=G)]
    apply (Scale.res_le_iff ma G.mod_one).mpr
    change G.Tiny (max (t-1) 0)
    rw [max_eq_right (sub_nonpos.mpr hi)]
    exact G.tiny_zero
  have unit:=(mt.max g.mod_zero).min g.mod_one
  unfold Flag.seg
  refine Growth.AlmostLE.trans ?_ (h.add (hx.scale (g.mod_one.sub unit)) (hy.scale unit))
  rw [X.lift_scale f _ _ lf,Y.lift_scale f _ _ lf,max_eq_left lo,min_eq_left hi,
    Scale.res_sub G.mod_one ma,Scale.res_one,max_eq_left (sub_nonneg.mpr ub),max_eq_left nn]
  exact Growth.AlmostLE.refl _
end LiftSpec
end
end
end
-- Unit OAI.NumberTheory.RankCircuits.WFlags.Degree
section
noncomputable section
section
open NSA Growth Tally HX HX.Obj
namespace Square.Curve.Bundle
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {κH:HX.Sig G} {H:HX G κH} {t:Roof G} {W:Curve C H t}
  {X Y:C.Obj} {X' Y':HPrime→H.Obj} {p:HPrime}
  (a:W.Bundle X X') (b:W.Bundle Y Y')
variable [C.Compact] (F B:X.Flag)
omit [C.Compact] in
@[simp] theorem dg_zero (k:t.Speed:=t.fast):a.dg 0 k=0:=by
  rw [dg,Flag.lift_zero]
theorem ld38 (k:t.Speed):Legal (fun u=>a.d u k):=
  legal_fun fun _ _ u=>((((legal_d.app (legal_all X)).app a.legal_hot).app (legal_all a)).map u).app (legal_all k).plot
@[simp] theorem dg_const (x mx) (k:t.Speed:=t.fast) :
    a.dg (X.const x mx) k=G.res x*a.vol k:=by
  rw [dg,Flag.lift_const _ x mx (a.ld38 k),a.d_top k,a.d_bot k,sub_zero]
@[simp] theorem dg_scale (x mx) (k:t.Speed:=t.fast) :
    a.dg (F.scale x mx) k=max (G.res x) 0*a.dg F k:=by
  exact F.lift_scale _ x mx (a.ld38 k)
@[simp] theorem dg_shift (x mx) (k:t.Speed:=t.fast) :
    a.dg (F.shift x mx) k=a.dg F k+G.res x*a.vol k:=by
  rw [dg,Flag.lift_shift _ _ x mx (a.ld38 k),a.d_top k,a.d_bot k,sub_zero]
  rfl
variable [W.Graded]
theorem mr38 (k:t.Speed):t.h.Mod k.rate:=
  D37.md (B35.resMod t.gaps.2.2.le (B35.selfMod _)) k.nonneg k.le
theorem liftSpec (k:t.Speed:=t.fast) :
    LiftSpec t.h (fun u=>a.d u k) k.rate where
  mono:=t.gaps.2.2.le
  legal_f:=a.ld38 k
  super u v:=(C38.pass t.gaps.2.2.le).mpr (a.super u v k)
  lip u v:=a.d_lip u v k
  nonneg:=k.nonneg
  bound:=(mr38 k).mul (a.mod_dim.mono t.gaps.2.1.le)
theorem dg_lip (k:t.Speed:=t.fast) :
    |a.dg F k-a.dg B k| ≤k.rate*F.d₁ B:=
  F.lift_lip B _ _ (a.liftSpec k).lip (a.liftSpec k).legal_f
variable {F B}
theorem mod_dg (hf:F.Fits t.h) (k:t.Speed:=t.fast):t.h.Mod (a.dg F k):=by
  obtain ⟨b,_,m,hb⟩ :=hf.bound
  have e:=a.dg_lip F 0 k
  rw [a.dg_zero k,sub_zero] at e
  apply D37.ma _ e
  rw [Scale.R.val_mul]
  apply (mr38 k).mul
  apply D37.md _ (F.d₁_nonneg 0) (hb.d₁_zero (m.mono t.gaps.2.2.le))
  rw [Scale.R.val_mul,Scale.R.val_max,Scale.R.val_zero]
  exact ((B35.resMod t.gaps.2.2.le m).max t.h.mod_zero).mul (a.mod_dim.mono t.gaps.2.1.le)
theorem dg_sort (hf:F.Fits t.h) (hb:B.Fits t.h) (k:t.Speed:=t.fast) :
    OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (G.res t.h.v) (a.dg F k+a.dg B k) (a.dg (F ⊓ B) k+a.dg (F ⊔ B) k):=
  (a.liftSpec k).sort hf hb
theorem dg_add (hf:F.Fits t.h) (hb:B.Fits t.h) (k:t.Speed:=t.fast) :
    OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (G.res t.h.v) (a.dg F k+a.dg B k) (a.dg (F+B) k):=
  (a.liftSpec k).add hf hb
theorem dg_seg (hf:F.Fits t.h) (hb:B.Fits t.h) {u:(Hy ℝ)}
    (l:0≤u) (r:u≤1) (k:t.Speed:=t.fast) :
    OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (G.res t.h.v) ((1-G.res u)*a.dg F k+G.res u*a.dg B k) (a.dg (F.seg B u) k):=
  (a.liftSpec k).seg hf hb l r
end Square.Curve.Bundle
end
end
end
-- Unit OAI.NumberTheory.RankCircuits.WFlags.Cap
section
noncomputable section
section
open NSA Growth Tally HX HX.Obj
namespace HX.Obj.Flag
variable {G g:Scale} {κC:HX.Sig G} {C:HX G κC} {V:C.Obj} {F:V.Flag} {l r:(Hy ℝ)}
lemma Within.window (h:F.Within l r) (e:l≤r) (f:V.Sub→G.R) (b:f ⊥ = 0)
    (ml:G.Mod l:=by solve_by_elim [Scale.Mod.mono,Scale.Mod.neg,Scale.mod_zero,Scale.mod_one,le_refl]) (mr:G.Mod r:=by solve_by_elim [Scale.Mod.mono,Scale.Mod.neg,Scale.mod_zero,Scale.mod_one,le_refl])
    (d:Legal f:=by solve_by_elim [legal_all,constPlot38]) :
    F.lift f-G.res l*f ⊤ = lineInt l r (fun x=>f (F.cut x)) ml mr:=by
  rw [h.lift e f ml mr d,b,mul_zero,sub_zero]; ring
end HX.Obj.Flag
namespace NSA
lemma lineInt_le {G g:Scale} (hg:g≤G) {l r:(Hy ℝ)} (ml:g.Mod l) (mr:g.Mod r)
    {A B:(Hy ℝ)→G.R}
    (h: ∀ x,l<x→x≤r→OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (G.res g.v) (A x) (B x))
    (a:Legal A:=by solve_by_elim [legal_all,constPlot38]) (b:Legal B:=by solve_by_elim [legal_all,constPlot38]) :
    OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (G.res g.v) (lineInt l r A (ml.mono hg) (mr.mono hg)) (lineInt l r B (ml.mono hg) (mr.mono hg)):=by
  simp (disch:=assumption) only [lineInt_layer]
  with_reducible_and_instances apply Piece.Layer.both
  intro x
  simp only [Piece.Layer.Rule.Goal,Piece.window_val]
  split
  · exact .inr ⟨h x ‹_∧_›.1 ‹_∧_›.2,C38.interval hg ml mr ‹_∧_›⟩
  · exact .inl le_rfl
end NSA
namespace Square.Curve.Bundle
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {κH:HX.Sig G} {H:HX G κH} {t:Roof G} {W:Curve C H t}
  {X Y:C.Obj} {X' Y':HPrime→H.Obj} {p:HPrime}
  (a:W.Bundle X X') (b:W.Bundle Y Y')
variable [C.Compact] {F:X.Flag} {l r:(Hy ℝ)}
theorem lc38 (F:X.Flag) (k:t.Speed):Legal (fun x=>a.d (F.cut x) k):=
  legal_fun fun _ _ x=>(a.ld38 k).map (((Flag.legal_cut.app (legal_all _)).app (legal_all F)).map x)
lemma dg_window (h:F.Within l r) (e:l≤r) (k:t.Speed:=t.fast)
    (ml:G.Mod l:=by solve_by_elim [Scale.Mod.mono,Scale.Mod.neg,Scale.mod_zero,Scale.mod_one,le_refl]) (mr:G.Mod r:=by solve_by_elim [Scale.Mod.mono,Scale.Mod.neg,Scale.mod_zero,Scale.mod_one,le_refl]) :
    a.dg F k-G.res l*a.vol k=lineInt l r (fun x=>a.d (F.cut x) k) ml mr:=by
  have:Legal X':=a.legal_hot
  exact h.window e (fun u=>a.d u k) (a.d_bot k) ml mr (a.ld38 k)
variable {g:Scale} (hg:g≤G)(ml:g.Mod l)(mr:g.Mod r)
variable (h:F.Within l r)(e:l≤r)
include hg ml mr h e
lemma dg_window_upper {c:G.R} {k:t.Speed}
    (bound: ∀ x,l<x→x≤r→OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (G.res g.v) (a.d (F.cut x) k) (c)) :
    OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (G.res g.v) (a.dg F k-G.res l*a.vol k) ((G.res r-G.res l)*c):=by
  have:Legal X':=a.legal_hot
  rw [a.dg_window h e k (ml.mono hg) (mr.mono hg), ←lineInt_const (ma:=ml.mono hg) (mb:=mr.mono hg) e]
  exact lineInt_le hg ml mr bound (a.lc38 F k) (constPlot38 (legal_all _))
lemma dg_window_lower {c:G.R} {k:t.Speed}
    (bound: ∀ x,l<x→x≤r→OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (G.res g.v) (c) (a.d (F.cut x) k)) :
    OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (G.res g.v) ((G.res r-G.res l)*c) (a.dg F k-G.res l*a.vol k):=by
  have:Legal X':=a.legal_hot
  rw [a.dg_window h e k (ml.mono hg) (mr.mono hg), ←lineInt_const (ma:=ml.mono hg) (mb:=mr.mono hg) e]
  exact lineInt_le hg ml mr bound (constPlot38 (legal_all _)) (a.lc38 F k)
lemma dg_window_compare {B:Y.Flag} (i:B.Within l r) {c:G.R} {k:t.Speed}
    (cmp: ∀ x,l<x→x≤r →
      OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (G.res g.v) (a.d (F.cut x) k) (b.d (B.cut x) k+c)) :
    OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (G.res g.v) (a.dg F k-G.res l*a.vol k) (b.dg B k-G.res l*b.vol k+(G.res r-G.res l)*c):=by
  have:Legal X':=a.legal_hot
  have:Legal Y':=b.legal_hot
  rw [a.dg_window h e k (ml.mono hg) (mr.mono hg),b.dg_window i e k (ml.mono hg) (mr.mono hg), ←lineInt_const (ma:=ml.mono hg) (mb:=mr.mono hg) e]
  simp (disch:=first | exact a.lc38 F k | exact b.lc38 B k | exact constPlot38 (legal_all _)) only [lineInt_layer,←Piece.integral_add]
  with_reducible_and_instances apply Piece.Layer.both
  intro x
  simp only [Piece.Layer.Rule.Goal,Piece.window_val,Piece.add_val]
  split
  · exact .inr ⟨cmp x ‹_∧_›.1 ‹_∧_›.2,C38.interval hg ml mr ‹_∧_›⟩
  · exact .inl (by simp)
omit hg ml mr h e
variable [W.Graded]
lemma dg_move (u:HX.Obj.Iso X Y) (h:F.Within l r) (e:l≤r) (k:t.Speed:=t.fast)
    (ml:t.h.Mod l:=by solve_by_elim [Scale.Mod.mono,Scale.Mod.neg,le_refl]) (mr:t.h.Mod r:=by solve_by_elim [Scale.Mod.mono,Scale.Mod.neg,le_refl]) :
    OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (G.res t.h.v) (a.dg F k-G.res l*a.vol k) (b.dg (u.move F) k-G.res l*b.vol k +
      (G.res r-G.res l)*a.pole b u.hom k):=by
  apply a.dg_window_compare b t.gaps.2.2.le ml mr h e (h.move u)
  intro x _ _
  rw [Iso.cut_move]
  exact (C38.pass t.gaps.2.2.le).mpr (a.push_inj b u.hom u.injective (F.cut x) k)
lemma dg_auto (u:X.Aut) (h:F.Within l r) (e:l≤r) (k:t.Speed:=t.fast)
    (ml:t.h.Mod l:=by solve_by_elim [Scale.Mod.mono,Scale.Mod.neg,le_refl]) (mr:t.h.Mod r:=by solve_by_elim [Scale.Mod.mono,Scale.Mod.neg,le_refl]) :
    OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (G.res t.h.v) (a.dg F k) (a.dg (u.move F) k +
      (G.res r-G.res l)*a.pole a u.hom k):=by
  exact moveAlmost (by apply le_of_eq;abel) (a.dg_move a u h e k ml mr)
end Square.Curve.Bundle
end
end
end
-- Unit OAI.NumberTheory.RankCircuits.WFlags.Reserve
section
noncomputable section
section
open NSA Growth Tally HX HX.Obj
variable {G s r:Scale}
lemma spend (hs:s≤r) (hr:r≤G) {x y:G.R} (b:G.R) (m:r.Mod b)
    (h: ∀ c:G.R,0<c→Growth.Grow (G.res r.v) (1) (c)→OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (G.res s.v) (x) (y+c*b)) :
    OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (G.res s.v) (x) (y):=by
  by_contra k
  have pos:0<x-y:=sub_pos.mpr (lt_of_not_ge fun e=>k ((C38.pass (hs.trans hr)).mpr (B35.le (Scale.R.val_le.mpr e))))
  let c:=(x-y)/(2*(1+|b|))
  have l:Growth.Grow (G.res r.v) (1) ((x-y)):=by
    have d:Growth.Grow (G.res s.v) 1 (max (x-y) 0):=not_not.mp k
    rw [max_eq_left pos.le] at d
    apply Grow.mono_scale d
    have a:(2:G.R)≤G.res s.v:=by
      simpa using B35.res (B35.twoMod _) (Scale.le_def.mp (hs.trans hr)) s.two_le
    change Growth.Grow _ (max 2 |G.res s.v|) 1
    rw [abs_of_nonneg (zero_le_two.trans a),max_eq_right a]
    exact D37.grow hr (B35.resMod hr (Scale.le_def.mp hs))
  have u:Growth.Grow (G.res r.v) (b) (1):=D37.grow hr m
  have p:0<2*(1+|b|):=by positivity
  have d:=Grow.add (Grow.refl (g:=G.res r.v) 1) (Grow.trans (Grow.of_abs_le (abs_abs b).le) u)
  have w:=Grow.mul (Grow.add d d) (Grow.refl c)
  unfold c at w
  rw [one_mul,← two_mul,mul_div_cancel₀ _ p.ne'] at w
  have e:=h c (div_pos pos p) (Grow.trans l w)
  have a:c*b≤(x-y)/2:=by
    unfold c
    rw [div_mul_eq_mul_div,div_le_iff₀ p]
    linarith [mul_le_mul_of_nonneg_left (le_abs_self b) pos.le]
  apply k
  have j:=Much.add (x:=max (x-(y+c*b)) 0) (y:=max (x-(y+c*b)) 0) e e
  refine Grow.trans_much (Grow.of_abs_le ?_) j
  rw [abs_of_nonneg (le_max_right ..)]
  apply max_le _ (abs_nonneg _)
  exact le_trans (by linarith only [a,le_max_left (x-(y+c*b)) 0]) (le_abs_self _)
lemma spend_abs (hs:s≤r) (hr:r≤G) {x y:G.R} (b:G.R) (m:r.Mod b)
    (h: ∀ c:G.R,0<c→Growth.Grow (G.res r.v) (1) (c) →
      OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (G.res s.v) (x) (y+c*b)∧OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (G.res s.v) (y) (x+c*b)) :
    OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (G.res s.v) (x) (y):=
  AlmostLE.antisymm (spend hs hr b m fun c hc hl=>(h c hc hl).1)
    (spend hs hr b m fun c hc hl=>(h c hc hl).2)
namespace Square.Curve.Bundle
variable {κC:HX.Sig G} {C:HX G κC} {κH:HX.Sig G} {H:HX G κH} {t:Roof G} {W:Curve C H t}
  {X Y:C.Obj} {X' Y':HPrime→H.Obj} {p:HPrime}
  (a:W.Bundle X X') (b:W.Bundle Y Y')
def reserve (F:X.Flag) (l u:(Hy ℝ))
    (ml:G.Mod l:=by solve_by_elim [Scale.Mod.mono,Scale.Mod.neg,Scale.mod_zero,Scale.mod_one,le_refl]) (mu:G.Mod u:=by solve_by_elim [Scale.Mod.mono,Scale.Mod.neg,Scale.mod_zero,Scale.mod_one,le_refl]):G.R:=
  lineInt l u (fun x=>a.cap-a.d (F.cut x)) ml mu
variable [C.Compact] {F:X.Flag} {l u:(Hy ℝ)}
open scoped HX.Sizes
lemma reserve_eq (h:F.Within l u) (e:l≤u)
    (ml:G.Mod l:=by solve_by_elim [Scale.Mod.mono,Scale.Mod.neg,Scale.mod_zero,Scale.mod_one,le_refl]) (mu:G.Mod u:=by solve_by_elim [Scale.Mod.mono,Scale.Mod.neg,Scale.mod_zero,Scale.mod_one,le_refl]) :
    a.reserve F l u ml mu =
      (G.res u-G.res l)*a.cap-(a.dg F-G.res l*a.vol):=by
  have:Legal X':=a.legal_hot
  rw [a.dg_window h e t.fast ml mu, ←lineInt_const (ma:=ml) (mb:=mu) e]
  unfold reserve
  have c:Legal (fun x=>a.cap-a.d (F.cut x)):=
    legal_fun fun _ _ x=>(Scale.legal_sub.map (legal_all a.cap).plot).app ((a.lc38 F t.fast).map x)
  simp (disch:=first | exact c | exact a.lc38 F t.fast | exact constPlot38 (legal_all _)) only [lineInt_layer,←Piece.integral_sub]
  with_reducible_and_instances apply Piece.Layer.both
  intro x
  simp only [Piece.Layer.Rule.Goal,Piece.window_val,Piece.sub_val]
  split <;> simp
lemma mod_reserve [W.Graded] (h:F.Within l u) (e:l≤u)
    (cost:t.r.Mod (a.dg F))
    (ml:t.r.Mod l) (mu:t.r.Mod u) :
    t.r.Mod (a.reserve F l u (ml.mono (t.gaps.2.1.le.trans t.gaps.2.2.le)) (mu.mono (t.gaps.2.1.le.trans t.gaps.2.2.le))):=by
  have d:=t.gaps.2.1.le.trans t.gaps.2.2.le
  rw [a.reserve_eq h e (ml.mono d) (mu.mono d)]
  have m:=B35.resMod d ml
  exact (((B35.resMod d mu).sub m).mul a.mod_cap).sub (cost.sub (m.mul (a.mod_vol _)))
end Square.Curve.Bundle
end
end
end
-- Unit OAI.NumberTheory.RankCircuits.WFlags.Wear
section
noncomputable section
section
open NSA Growth Tally HX HX.Obj
namespace Square.Curve.Bundle
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {κH:HX.Sig G} {H:HX G κH} {t:Roof G} {W:Curve C H t}
  {X Y:C.Obj} {X' Y':HPrime→H.Obj} {p:HPrime}
  (a:W.Bundle X X') (b:W.Bundle Y Y')
variable {X₀:HPrime→H.Obj}
  {a₀:W.Bundle X X₀}
  {i: ∀ p,HX.Hom (X₀ p) (X' p)}
  {s:Scale}
theorem fee38 {a:W.Bundle X X'} (h:a.Shrink a₀ i s):Legal (a.fee i):=
  ((((legal_fee.app (legal_all X)).app a.legal_hot).app a₀.legal_hot).app (legal_all a)).app h.legal_i
lemma fee_mono [W.Sound] (hx:Legal X₀) (hi:Legal i):Monotone (a.fee i):=by
  have:Legal X':=a.legal_hot
  intro u v uv
  unfold fee
  apply Scale.sumOn_mono _ (a.legal_wear_p hx hi _) (a.legal_wear_p hx hi _)
  intro p hp
  exact Sub.leak_mono_left (a.red_mono (t.only hp) uv) _
namespace Shrink
open scoped HX.Sizes
variable [C.Compact] [W.Graded] {a} (h:a.Shrink a₀ i s)
include h
lemma bounded (u:X.Sub) :
    t.r.Mod (a₀.d u-a.d u:G.R)∧t.r.Mod (a.fee i u):=by
  have lo:=a₀.grade a (Hom.id X) ⊤ u
  have hi:=a₀.grade a (Hom.id X) u ⊥
  rw [Hom.id_stop,top_inf_eq,Hom.id_pass,top_sup_eq,d_top _ _,d_top _ _] at lo
  rw [Hom.id_stop,inf_bot_eq,Hom.id_pass,sup_bot_eq,d_bot _ _,d_bot _ _] at hi
  constructor
  · have k:=(B35.approx h.pole_zero s.mod_zero).mono h.le
    apply B35.bounded (((a₀.mod_vol t.fast).sub (a.mod_vol t.fast)).sub k) k
    · exact B35.move (B35.weaken t.gaps.2.1.le lo) (by simp only [Scale.R.val_sub];apply le_of_eq;abel)
    · exact B35.move (B35.weaken t.gaps.2.1.le hi) (by simp only [Scale.R.val_sub,Scale.R.val_zero];apply le_of_eq;abel)
  · have m:=(Scale.Tiny.mod (G:=s) (x:=a₀.vol.val-(a.vol-a.fee i ⊤).val) h.volume).mono h.le
    have d:=((a₀.mod_vol t.fast).sub m)
    apply D37.md _ (a.fee_nonneg a₀.legal_hot h.legal_i u) (a.fee_mono a₀.legal_hot h.legal_i le_top)
    simpa only [Scale.R.val_sub,sub_sub_cancel] using (a.mod_vol t.fast).sub d
lemma error (u:X.Sub) {c:G.R} (pc:0<c) (lc:Growth.Grow (G.res t.r.v) (1) (c)) :
    OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (G.res s.v) (|a₀.d u-(a.d u-a.fee i u)|) (c*(a.cap-a.d u)):=by
  by_cases j:t.r.Mod (a.d u)
  · apply (C38.pass (h.le.trans (t.gaps.2.1.le.trans t.gaps.2.2.le))).mpr
    exact B35.bound (Scale.Tiny.abs (G:=s) (x:=(a₀.d u).val-(a.d u-a.fee i u).val) (h.degree j))
      (sub_le_self _ (D37.lo (mul_nonneg pc.le (sub_nonneg.mpr (a.d_le_cap u)))))
  have m:=h.bounded u
  have k:=m.1.add m.2
  rw [Scale.R.val_sub,show (a₀.d u).val-(a.d u).val+(a.fee i u).val=(a₀.d u).val-((a.d u).val-(a.fee i u).val) by abel] at k
  have q:=t.gaps.2.1.le.trans t.gaps.2.2.le
  apply (C38.pass (h.le.trans q)).mpr
  apply B35.le
  apply le_of_not_ge
  intro bad
  have w:=Grow.mul lc (Grow.refl (a.cap-a.d u))
  rw [one_mul] at w
  have d:=(C38.changeG q).mp w
  have n:t.r.Mod (a.cap-a.d u:G.R):=Grow.trans d (B35.down k.abs (D37.lo (mul_nonneg pc.le (sub_nonneg.mpr (a.d_le_cap u)))) bad)
  exact j (by simpa only [Scale.R.val_sub,sub_sub_cancel] using a.mod_cap.sub n)
variable {F:X.Flag}
lemma line_eq {l u} (cost:t.r.Mod (a.dg F))
    (ml:s.Mod l) (mu:s.Mod u) (hf:F.Within l u) (e:l≤u)
    {Ml:G.Mod l} {Mu:G.Mod u} :
    OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (G.res s.v) (lineInt l u (fun x=>a₀.d (F.cut x)) Ml Mu) (lineInt l u (fun x=>a.d (F.cut x)) Ml Mu -
      lineInt l u (fun x=>a.fee i (F.cut x)) Ml Mu):=by
  have:Legal X':=a.legal_hot
  have:Legal X₀:=a₀.legal_hot
  have:Legal i:=h.legal_i
  have gt:=h.le
  have q:=t.gaps.2.1.le.trans t.gaps.2.2.le
  have v:=gt.trans q
  refine spend_abs gt q (a.reserve F l u Ml Mu)
    (a.mod_reserve hf e cost (ml.mono gt) (mu.mono gt)) ?_
  intro c pc lc
  have k:Legal (fun x=>a.fee i (F.cut x)):=
    legal_fun fun _ _ y=>(fee38 h).map (((Flag.legal_cut.app (legal_all _)).app (legal_all F)).map y)
  have b:Legal (fun x=>a.cap-a.d (F.cut x)):=
    legal_fun fun _ _ y=>(Scale.legal_sub.map (legal_all a.cap).plot).app ((a.lc38 F t.fast).map y)
  unfold reserve
  constructor
  all_goals
    simp (disch:=first | exact k | exact b | exact a₀.lc38 F t.fast | exact a.lc38 F t.fast) only [lineInt_layer,←Piece.integral_add,←Piece.integral_sub,←Piece.integral_smul]
    with_reducible_and_instances apply Piece.Layer.both
    intro x
    simp only [Piece.Layer.Rule.Goal,Piece.window_val,Piece.add_val,Piece.sub_val,Piece.smul_val]
    split
  · right; refine ⟨?_,C38.interval v ml mu ‹_∧_›⟩
    exact moveAlmost (by linarith only [le_abs_self (a₀.d (F.cut x)-(a.d (F.cut x)-a.fee i (F.cut x)))]) (h.error (F.cut x) pc lc)
  · left; simp
  · right; refine ⟨?_,C38.interval v ml mu ‹_∧_›⟩
    exact moveAlmost (by linarith only [neg_le_abs (a₀.d (F.cut x)-(a.d (F.cut x)-a.fee i (F.cut x)))]) (h.error (F.cut x) pc lc)
  · left; simp
lemma dg_fee (hf:F.Fits s) (cost:t.r.Mod (a.dg F)) :
    OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (G.res s.v) (a₀.dg F) (a.dg F-F.lift (a.fee i)):=by
  have:Legal X':=a.legal_hot
  have:Legal X₀:=a₀.legal_hot
  have:Legal i:=h.legal_i
  have gt:=h.le
  obtain ⟨u,p,m,w⟩ :=hf.bound
  have e: -u≤u:=neg_le_self p
  have v:=gt.trans (t.gaps.2.1.le.trans t.gaps.2.2.le)
  have aM:=m.mono v
  have line:=h.line_eq (Ml:=aM.neg) (Mu:=aM) cost m.neg m w e
  have bot:a.fee i ⊥ = 0:=
    a.fee_vanish a₀.legal_hot h.legal_i _ (fun p hp=>(a.red_bot (t.only hp)).le.trans bot_le)
  rw [←a₀.dg_window w e t.fast aM.neg aM, ←a.dg_window w e t.fast aM.neg aM,
    ←Flag.Within.window w e _ bot aM.neg aM (fee38 h)] at line
  have vol:OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (G.res s.v) (G.res (-u)*a₀.vol) (G.res (-u)*a.vol-G.res (-u)*a.fee i ⊤):=by
    rw [←mul_sub]
    let c:=G.res (-u)
    have d:OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (G.res s.v) (a₀.vol-(a.vol-a.fee i ⊤)) (1):=(C38.same v).mpr h.volume
    have cm:Growth.Grow (G.res s.v) (c) (1):=D37.grow v (B35.resMod v m.neg)
    have z:OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (G.res s.v) (c*a₀.vol-c*(a.vol-a.fee i ⊤)) (1):=by
      rw [← mul_sub]
      intro w
      have t:=Grow.mul cm (Grow.refl (a₀.vol-(a.vol-a.fee i ⊤)))
      rw [one_mul] at t
      exact d (Grow.trans w t)
    unfold c at z
    exact z
  apply (C38.same v).mpr
  have j:=(C38.same v).mp vol
  have k:=(C38.same v).mp line
  simp only [Scale.R.val_sub] at j k
  apply B36.anti
  · exact B35.combine (B35.left le_rfl k) (B35.left le_rfl j) (by simp only [Scale.R.val_sub];apply le_of_eq;abel)
  · exact B35.combine (B35.right le_rfl k) (B35.right le_rfl j) (by simp only [Scale.R.val_sub];apply le_of_eq;abel)
end Shrink
section
variable [C.Compact] [W.Graded]
open scoped HX.Sizes
lemma dg_move_mod {F:X.Flag} (u:HX.Obj.Iso X Y) (hf:F.Fits t.r) (k:t.Speed)
    (p:t.r.Mod (a.pole b u.hom k)) :
    t.r.Mod (a.dg F k-b.dg (u.move F) k:G.R):=by
  obtain ⟨d,n,m,w⟩ :=hf.bound
  have e: -d≤d:=neg_le_self n
  have rh:=t.gaps.2.1.le
  have w1:=m.mono rh
  have l:=a.dg_move b u w e k w1.neg w1
  have r:=b.dg_move a u.symm (Flag.Within.move u w) e k w1.neg w1
  have q:=a.pole_inverse b u.hom u.symm.hom (by apply Hom.ext;intro x;simp) (by apply Hom.ext;intro x;simp) k
  simp at r
  have v:=rh.trans t.gaps.2.2.le
  have x:=B35.resMod v m.neg
  have y:=(B35.resMod v m).sub x
  have z:=x.mul ((a.mod_vol k).sub (b.mod_vol k))
  have back:=((p.sub (a.mod_vol k)).add (b.mod_vol k))
  have z1:=((C38.pass t.gaps.2.2.le).mp l)
  have z2:=((C38.pass t.gaps.2.2.le).mp r)
  have t2:=(Scale.Tiny.mono (G:=t.h) (x:=(a.pole b u.hom k-a.vol k).val-(b.pole a u.symm.hom k-b.vol k).val) q rh).mod
  have back':t.r.Mod (b.pole a u.symm.hom k):=by
    convert back.sub t2 using 1
    simp only [Scale.R.val_sub];abel
  simp only [Scale.R.val_sub,Scale.R.val_add,Scale.R.val_mul] at z1 z2
  apply B35.bounded (z.sub (y.mul back')) (z.add (y.mul p))
  · exact B35.move (B35.weaken rh z2) (by simp only [Scale.R.val_sub];apply le_of_eq;ring)
  · exact B35.move (B35.weaken rh z1) (by simp only [Scale.R.val_sub];apply le_of_eq;ring)
lemma Shrink.mod_dg {a} (h:Shrink a a₀ i s) {F} (hf:F.Fits t.r) :
    t.r.Mod (a₀.dg F)↔t.r.Mod (a.dg F):=by
  have d:=a₀.dg_move_mod a (Iso.refl X) hf t.fast (by
    change t.r.Mod (a₀.pole a (Hom.id X))
    exact (B35.approx h.pole_zero s.mod_zero).mono h.le)
  rw [Iso.move_refl] at d
  rw [Scale.R.val_sub] at d
  exact ⟨fun m=>by simpa only [sub_sub_cancel] using m.sub d,
    fun m=>by simpa only [sub_add_cancel] using d.add m⟩
end
lemma wear_le {u v:X.Sub} {p} (g:(X' p).Aut)
    (rigid:g.image (i p).range=(i p).range)
    (map:g.image (a.red p u)≤a.red p v) :
    a.wear i u p≤a.wear i v p:=by
  rw [wear,←g.leak_image,rigid]
  exact Sub.leak_mono_left map _
lemma lift_fee_le [W.Sound] {a} (h:Shrink a a₀ i s)
    {F B:X.Flag} (δ:(Hy ℝ))
    (dom: ∀ p ∈ t.pays, ∀ x,a.wear i (B.cut x) p≤a.wear i (F.cut (x-δ)) p)
    (m:G.Mod δ:=by solve_by_elim [Scale.Mod.mono,Scale.Mod.neg,Scale.mod_zero,Scale.mod_one,le_refl]) :
    B.lift (a.fee i)≤F.lift (a.fee i)+G.res δ*a.fee i ⊤ :=by
  have:Legal X':=a.legal_hot
  have:Legal X₀:=a₀.legal_hot
  have:Legal i:=h.legal_i
  have l:B.lift (a.fee i)≤(F.shift δ m).lift (a.fee i):=by
    simp only [Flag.lift_layer _ _ (fee38 h)]
    with_reducible_and_instances apply Piece.Layer.both
    intro x
    simp only [Piece.Layer.Rule.Goal,Flag.density_val]
    rw [Flag.cut_shift]
    refine sub_le_sub ?_ le_rfl
    unfold fee
    apply Scale.sumOn_mono _ (h.legal_wear_p _) (h.legal_wear_p _)
    intro p hp; exact dom p hp x
  rwa [F.lift_shift _ δ m (fee38 h),a.fee_vanish a₀.legal_hot h.legal_i ⊥
    (fun p hp=>(a.red_bot (t.only hp)).le.trans bot_le),sub_zero] at l
lemma Shrink.dg_transport [C.Compact] [W.Graded] {a} (h:Shrink a a₀ i s)
    {F:X.Flag} (u:X.Aut)
    {l r:(Hy ℝ)} (hf:F.Within l r) (e:l≤r)
    (ml:s.Mod l) (mr:s.Mod r)
    (aff:t.r.Mod (a₀.dg F)) (pole:t.r.Mod (a.pole a u.hom))
    (δ:(Hy ℝ))
    (dom: ∀ p ∈ t.pays, ∀ x,
      a.wear i ((u.move F).cut x) p≤a.wear i (F.cut (x-δ)) p)
    (m:G.Mod δ:=by solve_by_elim [Scale.Mod.mono,Scale.Mod.neg,Scale.mod_zero,Scale.mod_one,le_refl]) :
    OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (G.res s.v) (a₀.dg F) (a₀.dg (u.move F) +
      (G.res r-G.res l)*a.pole a u.hom+G.res δ*a.fee i ⊤):=by
  have le:=h.le
  have fi:=hf.fits ml mr
  have fi':=(hf.move u).fits ml mr
  have a1:=(h.mod_dg (fi.up le)).mp aff
  have a2:t.r.Mod (a.dg (u.move F)):=by
    simpa only [Scale.R.val_sub,sub_sub_cancel] using a1.sub (a.dg_move_mod a u (fi.up le) t.fast pole)
  have v:=le.trans t.gaps.2.1.le
  have q:=v.trans t.gaps.2.2.le
  have hi:=a.dg_auto u hf e t.fast (ml.mono v) (mr.mono v)
  have si:OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (G.res s.v) (a.dg F) (a.dg (u.move F) +
      (G.res r-G.res l)*a.pole a u.hom):=(C38.pass q).mpr (B35.weaken v ((C38.pass t.gaps.2.2.le).mp hi))
  have j:=B35.left le_rfl ((C38.same q).mp (h.dg_fee fi a1))
  have k:=B35.right le_rfl ((C38.same q).mp (h.dg_fee fi' a2))
  have w:=B35.plus ((C38.pass q).mp si) (B35.le (g:=s) (Scale.R.val_le.mpr (lift_fee_le h δ dom m)))
  apply (C38.pass q).mpr
  exact B35.combine (B35.plus j k) w (by simp only [Scale.R.val_sub,Scale.R.val_add];apply le_of_eq;abel)
end Square.Curve.Bundle
end
end
end
namespace C38
open NSA OAI_S2Pin.NumberTheory.RankCircuits.Growth
variable {G g:Scale} {x:Hy ℝ}
theorem nz (h:g.Mod x⁻¹) (p:0<x): ¬g.Tiny x:=by
  intro j
  have m:=j.mul_mod h
  rw [mul_inv_cancel₀ p.ne'] at m
  exact m (Grow.refl _)
theorem ip (m:g.Mod x) (n:g.Mod x⁻¹) (p:0<x):0<g.res x⁻¹:=by
  refine lt_of_le_of_ne (B35.nonneg n (inv_pos.mpr p).le) fun e=> ?_
  have t:=Scale.res_mul m n
  rw [mul_inv_cancel₀ p.ne',Scale.res_one,← e,mul_zero] at t
  exact one_ne_zero t
theorem unit (u:g<G) {a:G.R} (p:0≤a) (h:¬g.Tiny a.val):G.res G.v⁻¹≤a:=by
  have m:=B35.bigInv (Scale.lt_def.mp u)
  have l:=Scale.Tiny.mono (Scale.res_approx (m.mod.mono u.le)) u.le
  by_contra! k
  exact h (D37.td (by simpa only [sub_sub_cancel] using m.sub l) p k.le)
theorem prodUnit (u:g<G) {a b:G.R} (p:0≤a) (h:0<x) (m:g.Mod x⁻¹) (n:g.Mod b.val)
    (e:AlmostEq g.v (b*a).val x):G.res G.v⁻¹≤a:=by
  apply unit u p
  intro t
  have z:=t.mul_mod n
  rw [mul_comm] at z
  exact nz m h (by simpa only [Scale.R.val_mul,sub_sub_cancel] using z.sub (show g.Tiny (b.val*a.val-x) from e))
theorem ratio (p:0<x) (h:1≤x) (k:x≤2):1≤G.res x∧G.res x≤2:=by
  have m:=B35.down (B35.twoMod G) p.le k
  exact ⟨by simpa using B35.res G.mod_one m h,by simpa using B35.res m (B35.twoMod G) k⟩
end C38
-- Unit OAI.NumberTheory.RankCircuits.Weave.Weft
section
noncomputable section
namespace Square
open NSA HX Growth
namespace Station
open Params Chassis Sheets Plates Trial Factory
variable (z:Station)
open RateGrid
def weftCut (s:Slot) (i:Index z.G):HX.Hom (z.X s) (z.X s):=
  z.rad s (s.fcut (l i))
abbrev weftAt (s:Slot) (i:Index z.G):z.C.Obj:=
  (z.weftCut s i).ker.quo
def weft (s:Slot):z.C.Obj:=
  HX.Obj.pi (fun i:Index z.G=>z.weftAt s i)
abbrev weftProj (s:Slot) (i:Index z.G):HX.Hom (z.X s) (z.weftAt s i):=
  (z.weftCut s i).ker.proj
open Transfer.Prog in
private theorem hv38 {n:Hy ℕ}:Legal (@hval n):=
  legal_fun fun J x a=>plot_read ((ρ:(_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun _=>ℕ) (fun ρ=>ρ.2.val)
    (plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ=>Fin ρ.2)
      (legal_auto (push PUnit.{1} (fun _=>ℕ) (fixed ℕ) empty n) J) a)
theorem legal_weftCut:Legal z.weftCut:=
  legal_fun fun _ _ s=>plot_fun fun J r1 _ i =>
    by
      have t:=(s.r7 r1)
      refine (z.legal_rad.map t).app ?_
      have h:=(hv38 (n:=count z.G)).map i
      unfold Slot.fcut Slot.a Slot.b HB.a HB.b Slot.I l
      have hs:Plot (fun _ : J => size z.G):=(legal_all (size z.G)).plot
      exact p36 _
theorem legal_weftAt:Legal z.weftAt:=
  legal_fun fun _ _ s=>plot_fun fun _ r1 _ i =>
    by
      have t:=(s.r7 r1)
      have x:=z.legal_X.map t
      exact (HX.Obj.Sub.legal_quo.map x).app (((Hom.legal_ker.map x).app x).app ((z.legal_weftCut.map t).app i))
theorem legal_weft:Legal z.weft:=
  legal_fun fun _ _ s=>((HX.Obj.legal_pi.map (legal_all (Index z.G)).plot).app (plot_proof _)).app (z.legal_weftAt.map s)
theorem legal_weftProj:Legal z.weftProj:=
  legal_fun fun _ _ s=>plot_fun fun _ r1 _ i =>
    by
      have t:=(s.r7 r1)
      have x:=z.legal_X.map t
      exact (HX.Obj.Sub.legal_proj.map x).app (((Hom.legal_ker.map x).app x).app ((z.legal_weftCut.map t).app i))
theorem proj38:Legal (fun s (U:(z.X s).Sub)=>HX.Obj.Sub.pi (fun i=>(z.weftProj s i).image U)):=
  legal_fun fun _ _ s=>plot_fun fun _ r1 _ u =>
    by
      have a:=(s.r7 r1)
      refine (((HX.Obj.Sub.legal_pi.map (legal_all (Index z.G)).plot).app (plot_proof _)).app (z.legal_weftAt.map a)).app ?_
      refine plot_fun fun _ r _ i=> ?_
      have b:=a.r7 r
      exact (((Hom.legal_image.map (z.legal_X.map b)).app ((z.legal_weftAt.map b).app i)).app
        ((z.legal_weftProj.map b).app i)).app (u.r7 r)
theorem image38 {s:Slot} (U:(z.X s).Sub):
    Legal (fun i=>(z.weftProj s i).image U):=
  legal_fun fun _ _ i=>(((Hom.legal_image.map (legal_all (z.X s)).plot).app
    ((z.legal_weftAt.app (legal_all s)).map i)).app
    ((z.legal_weftProj.app (legal_all s)).map i)).app (legal_all U).plot
def weaver (s:Slot):CutMap (z.X s) (z.weft s) where
  toFun U:=HX.Obj.Sub.pi (fun i=>(z.weftProj s i).image U)
  mono U V le:=HX.Obj.Sub.pi_mono (fun i=>Hom.image_mono (z.weftProj s i) le)
    (z.legal_weftAt.app (legal_all s)) (z.image38 V)
  bot:=by simp;rfl
  top:=by
    have eq (i):(z.weftProj s i).image ⊤ = ⊤ :=(HX.Obj.Sub.proj_surjective _).range
    simp only [eq]
    exact HX.Obj.Sub.pi_top (z.legal_weftAt.app (legal_all s))
  legal:=z.proj38.app (legal_all s)
def weave (s:Slot):(z.X s).Flag→(z.weft s).Flag:=
  (z.weaver s).map
theorem legal_weaver:Legal z.weaver:=
  legal_fun fun _ _ s=>z.proj38.map s
theorem legal_weave:Legal z.weave:=
  legal_fun fun _ _ s=>((CutMap.legal_map.map (z.legal_X.map s)).app (z.legal_weft.map s)).app (z.legal_weaver.map s)
variable {s:Slot}
theorem weaver_eq (U:(z.X s).Sub) :
    z.weaver s U=HX.Obj.Sub.pi (fun i=>(z.weftProj s i).image U):=rfl
theorem weaver_sup (U V:(z.X s).Sub) :
    z.weaver s (U ⊔ V)=z.weaver s U ⊔ z.weaver s V:=by
  simp only [weaver_eq,Hom.image_sup]
  exact HX.Obj.Sub.pi_sup (z.legal_weftAt.app (legal_all s)) (z.image38 U) (z.image38 V)
theorem cut_weave (X:(z.X s).Flag) (t:(Hy ℝ)) :
    (z.weave s X).cut t=z.weaver s (X.cut t):=rfl
theorem monotone_weave:Monotone (z.weave s):=
  (z.weaver s).map_mono
theorem weave_zero:z.weave s 0=0:=(z.weaver s).map_zero
theorem weave_const (a:(Hy ℝ)) (m:z.G.Mod a) :
    z.weave s ((z.X s).const a m)=(z.weft s).const a m:=
  (z.weaver s).map_const a m
theorem weave_sup (X Y:(z.X s).Flag) :
    z.weave s (X ⊔ Y)=z.weave s X ⊔ z.weave s Y:=by
  apply HX.Obj.Flag.ext;intro t;exact z.weaver_sup _ _
end Station
end Square
end
end
-- Unit OAI.NumberTheory.RankCircuits.Weave.Density
section
noncomputable section
namespace Square
open NSA HX Growth
namespace Station
open Params Chassis Sheets Plates Trial Factory
open RateGrid
open HX.Obj
def weftRate (z:Station) (s:Slot):z.G.R:=s.hrate z.G/N z.G
theorem legal_weftRate (z:Station):Legal z.weftRate:=by
  exact legal_fun fun _ _ s=>(Scale.legal_div_const (N z.G)).map ((Slot.legal_hrate z.G).map s)
theorem weftRate_pos {z:Station} {s:Slot} (hs:z.Live s):0<z.weftRate s:=by
  rw [weftRate,hs.inRange.hrate]
  exact div_pos (C38.ip hs.inRange.1.1 hs.inRange.1.2.1 s.a_pos) (N_pos _)
variable (z:Station){s:Slot}
theorem dim_weftProj (i:Index z.G) (U:(z.X s).Sub) :
    ((z.weftProj s i).image U).dim=((z.weftCut s i).image U).dim:=by
  have e {Y:z.C.Obj} (f:HX.Hom (z.X s) Y) :
      (f.image U).dim=U.leak f.ker:=by
    rw [← Sub.leak_bot,Hom.leak_image,Hom.preimage_bot]
  rw [e,e,weftProj,Sub.proj_ker]
variable (hs:z.Live s)
include hs
theorem weaver_dim (U:(z.X s).Sub) :
    z.weftRate s*(z.weaver s U).dim=(z.rad s).hl s U:=by
  rw [(z.rad_sized hs).hl_sum,weaver_eq]
  unfold weft
  rw [Sub.dim_pi (fun i=>(z.weftProj s i).image U) (z.legal_weftAt.app (legal_all s)) (z.image38 U)]
  simp only [z.dim_weftProj]
  rfl
theorem weft_dim :
    z.weftRate s*(z.weft s).dim=(z.rad s).hl s ⊤ :=by
  rw [← z.weaver_dim hs,CutMap.top]; rfl
theorem weaver_leak (U V:(z.X s).Sub) :
    z.weftRate s*(z.weaver s U).leak (z.weaver s V) =
      (z.rad s).hl s (U ⊔ V)-(z.rad s).hl s V:=by
  rw [← z.weaver_dim hs,← z.weaver_dim hs,weaver_sup,← mul_sub]
  congr 1
  unfold Sub.leak
  linarith only [Sub.dim_inf_add_sup (z.weaver s U) (z.weaver s V)]
theorem weaver_leak_bounds (U V:(z.X s).Sub) :
    z.G.res s.b⁻¹*U.leak V≤z.weftRate s*(z.weaver s U).leak (z.weaver s V) ∧
    z.weftRate s*(z.weaver s U).leak (z.weaver s V)≤z.G.res s.a⁻¹*U.leak V:=by
  rw [z.weaver_leak hs,show U.leak V=(U ⊔ V).dim-V.dim by
      unfold Sub.leak; linarith only [Sub.dim_inf_add_sup U V]]
  exact ⟨(z.rad_sized hs).hl_slope_lower hs.inRange le_sup_right,
    (z.rad_sized hs).hl_slope_upper hs.inRange le_sup_right⟩
theorem weft_bounds :
    z.G.res s.b⁻¹*(z.X s).dim≤z.weftRate s*(z.weft s).dim ∧
    z.weftRate s*(z.weft s).dim≤z.G.res s.a⁻¹*(z.X s).dim:=by
  simpa [CutMap.top,CutMap.bot] using z.weaver_leak_bounds hs ⊤ ⊥
end Station
end Square
end
end
-- Unit OAI.NumberTheory.RankCircuits.Weave.Rate
section
noncomputable section
namespace Square
open NSA HX Growth
namespace Station
open Params Chassis Sheets Plates Trial Factory
open HX.Obj
def WeftOK (z:Station) (s:Slot):=
  z.Live s∧s.Good z.d
theorem weftOK (z:Station) {s:Slot} (hs:s.Good z.u):z.WeftOK s:=
  ⟨z.live hs.1,Slot.good37 hs z.gaps_d.1.le⟩
variable {z:Station} {s:Slot}
end Station
section
open Station
open Params Chassis Sheets Plates Trial Factory
open HX.Obj
variable {z:Station} {s:Slot}
theorem Params.Live.weft_dim (hs:z.Live s) :
    OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (z.d.v) ((z.weftRate s*(z.weft s).dim).val) (s.nu):=by
  rw [z.weft_dim hs]
  simpa only [Scale.R.val_one,one_mul] using (z.rad_sized hs).hl_top hs.warm
end
namespace Station
open Params Chassis Sheets Plates Trial Factory
open HX.Obj
variable {z:Station} {s:Slot}
namespace WeftOK
variable (hw:z.WeftOK s)
include hw
theorem unit_X:(z.X s).volumeUnit=(z.X s).dim:=by
  apply volumeUnit_eq
  rw [z.dim_X hw.1]
  have m:=Slot.mu35 hw.2.1
  apply C38.unit hw.1.warm.2 (B35.nonneg (m.mono z.dg35) s.mu_pos.le)
  intro t
  have b:=Scale.Tiny.mono (Scale.res_approx (m.mono z.dg35)) z.dg35
  exact C38.nz (Slot.miMu37 hw.2) s.mu_pos (by simpa only [sub_add_cancel] using b.add t)
theorem unit_weft:(z.weft s).volumeUnit=(z.weft s).dim:=by
  apply volumeUnit_eq
  apply C38.prodUnit hw.1.warm.2 (z.weft s).dim_nonneg s.nu_pos (Slot.miNu37 hw.2) _ hw.1.weft_dim
  rw [weftRate,hw.1.inRange.hrate,div_eq_mul_inv]
  exact (B35.resMod z.dg35 hw.2.1.2.1).mul (RateGrid.tiny_inverse _ hw.1.warm.2).mod
theorem pos_X:0<(z.X s).dim:=hw.unit_X ▸ volumeUnit_pos _
theorem pos_weft:0<(z.weft s).dim:=hw.unit_weft ▸ volumeUnit_pos _
theorem compare {x y:z.G.R} (x0:0≤x)
    (lo:z.G.res s.b⁻¹*x≤z.weftRate s*y)
    (hi:z.weftRate s*y≤z.G.res s.a⁻¹*x) :
    y/(z.weft s).volumeUnit≤z.G.res (s.b/s.a)*(x/(z.X s).volumeUnit) ∧
    x/(z.X s).volumeUnit≤z.G.res (s.b/s.a)*(y/(z.weft s).volumeUnit):=by
  let r:=z.weftRate s
  let a:=z.G.res s.a⁻¹
  let b:=z.G.res s.b⁻¹
  let X:=(z.X s).dim
  let Y:=(z.weft s).dim
  have a0:0<a:=C38.ip hw.1.inRange.1.1 hw.1.inRange.1.2.1 s.a_pos
  have b0:0<b:=C38.ip (Slot.mb36 hw.1.inRange.1) (Slot.mi36 hw.1.inRange.1 s.lt.le) s.b_pos
  have x':0<X:=hw.pos_X
  have y':0<Y:=hw.pos_weft
  have r0:0<r:=weftRate_pos hw.1
  obtain ⟨l,u⟩ :b*X≤r*Y∧r*Y≤a*X:=z.weft_bounds hw.1
  have ratio:z.G.res (s.b/s.a)=a/b:=by
    rw [← inv_div_inv]
    unfold a b
    exact Scale.res_div hw.1.inRange.1.2.1 (Slot.mi36 hw.1.inRange.1 s.lt.le)
      (C38.nz (by rw [inv_inv];exact Slot.mb36 hw.1.inRange.1) (inv_pos.mpr s.b_pos))
  rw [hw.unit_X,hw.unit_weft,ratio,
    ← mul_div_mul_left y Y r0.ne']
  constructor
  · rw [div_mul_div_comm]
    exact div_le_div₀ (mul_nonneg a0.le x0) hi (mul_pos b0 x') l
  · rw [← div_le_iff₀' (div_pos a0 b0),div_eq_mul_inv (x/_),inv_div,mul_comm (x/_),
      div_mul_div_comm]
    have nn:0≤r*y:=(mul_nonneg b0.le x0).trans lo
    exact div_le_div₀ nn lo (mul_pos r0 y') u
end WeftOK
end Station
end Square
end
end
-- Unit OAI.NumberTheory.RankCircuits.Weave.Metric
section
noncomputable section
namespace Square
open NSA HX Growth
namespace Station
open Params Chassis Sheets Plates Trial Factory
open HX.Obj
variable (z:Station){s:Slot}
theorem weave_shift (X:(z.X s).Flag) (a:(Hy ℝ)) (m:z.G.Mod a) :
    z.weave s (X.shift a m)=(z.weave s X).shift a m:=
  (z.weaver s).map_shift ..
variable {z}
namespace WeftOK
variable (hw:z.WeftOK s)
include hw
omit hw in
theorem ratio_one:1≤z.G.res (s.b/s.a):=by
  exact (C38.ratio (div_pos s.b_pos s.a_pos) ((one_le_div s.a_pos).mpr s.lt.le) s.de37).1
omit hw in
theorem ratio_two:z.G.res (s.b/s.a)≤2:=by
  exact (C38.ratio (div_pos s.b_pos s.a_pos) ((one_le_div s.a_pos).mpr s.lt.le) s.de37).2
variable (X Y:(z.X s).Flag)
theorem nowe (x:z.G.R) :
    (z.weave s X).nowe (z.weave s Y) x≤z.G.res (s.b/s.a)*X.nowe Y x ∧
    X.nowe Y x≤z.G.res (s.b/s.a)*(z.weave s X).nowe (z.weave s Y) x:=by
  rw [Flag.nowe_eq,Flag.nowe_eq,Flag.owe_eq_val,Flag.owe_eq_val,← weave_shift]
  refine hw.compare (Flag.over_nonneg ..) ?_ ?_
  · simp only [Flag.over_layer,←Piece.integral_smul]
    with_reducible_and_instances apply Piece.Layer.both
    intro t
    simp only [Piece.Layer.Rule.Goal,Flag.overDensity_val,Piece.smul_val]
    exact (z.weaver_leak_bounds hw.1 ..).1
  · simp only [Flag.over_layer,←Piece.integral_smul]
    with_reducible_and_instances apply Piece.Layer.both
    intro t
    simp only [Piece.Layer.Rule.Goal,Flag.overDensity_val,Piece.smul_val]
    exact (z.weaver_leak_bounds hw.1 ..).2
theorem ntail_sq (x:z.G.R) :
    (z.weave s X).ntail (z.weave s Y) x^2≤z.G.res (s.b/s.a)*X.ntail Y x^2 ∧
    X.ntail Y x^2≤z.G.res (s.b/s.a)*(z.weave s X).ntail (z.weave s Y) x^2:=by
  constructor <;> apply Arena.Pt.tail_sq_le_of_owe_le_mul _ _ _ _
    (le_trans zero_le_one ratio_one)
  · exact fun _ _=>(hw.nowe X Y _).1
  · exact fun _ _=>(hw.nowe X Y _).2
theorem nd_sq :
    (z.weave s X).nd (z.weave s Y)^2≤z.G.res (s.b/s.a)*X.nd Y^2 ∧
    X.nd Y^2≤z.G.res (s.b/s.a)*(z.weave s X).nd (z.weave s Y)^2:=by
  constructor <;> apply Arena.Pt.d_sq_le_of_owe_le_mul _ _ _ _
    (le_trans zero_le_one ratio_one)
  · exact fun _ _=>(hw.nowe X Y _).1
  · exact fun _ _=>(hw.nowe Y X _).1
  · exact fun _ _=>(hw.nowe X Y _).2
  · exact fun _ _=>(hw.nowe Y X _).2
theorem nd :
    (z.weave s X).nd (z.weave s Y)≤z.G.res (s.b/s.a)*X.nd Y ∧
    X.nd Y≤z.G.res (s.b/s.a)*(z.weave s X).nd (z.weave s Y):=by
  have r:1≤z.G.res (s.b/s.a):=ratio_one
  have e:=hw.nd_sq X Y
  have aux (a b c:z.G.R) (hc:1≤c) (hb:0≤b)
      (h:a^2≤c*b^2):a≤c*b:=by
    have v:c≤c^2:=by nlinarith
    have q:=h.trans (mul_le_mul_of_nonneg_right v (sq_nonneg b))
    rw [← mul_pow] at q
    exact (le_abs_self _).trans ((sq_le_sq.mp q).trans
      (abs_of_nonneg (mul_nonneg (zero_le_one.trans hc) hb)).le)
  exact ⟨aux _ _ _ r (X.nd_nonneg Y) e.1,
    aux _ _ _ r ((z.weave s X).nd_nonneg (z.weave s Y)) e.2⟩
theorem nd₁ :
    (z.weave s X).nd₁ (z.weave s Y)≤z.G.res (s.b/s.a)*X.nd₁ Y ∧
    X.nd₁ Y≤z.G.res (s.b/s.a)*(z.weave s X).nd₁ (z.weave s Y):=by
  unfold Flag.nd₁ Arena.Pt.d₁
  constructor <;> rw [mul_add]
  · exact add_le_add (hw.nowe X Y _).1 (hw.nowe Y X _).1
  · exact add_le_add (hw.nowe X Y _).2 (hw.nowe Y X _).2
omit hw in
theorem abs_ratio {x y:z.G.R} (h:x≤z.G.res (s.b/s.a)*y∧y≤z.G.res (s.b/s.a)*x) :
    |x-y| ≤(z.G.res (s.b/s.a)-1)*y:=by
  rcases le_total x y with e|e
  · rw [abs_of_nonpos (sub_nonpos.mpr e)]
    have u:=mul_le_mul_of_nonneg_left e (sub_nonneg.mpr
      (show 1≤z.G.res (s.b/s.a) from ratio_one))
    linarith only [h.2,u]
  · rw [abs_of_nonneg (sub_nonneg.mpr e)]
    linarith only [h.1]
theorem abs_nowe (a:z.G.R) :
    |(z.weave s X).nowe (z.weave s Y) a-X.nowe Y a| ≤
      (z.G.res (s.b/s.a)-1)*X.nowe Y a:=abs_ratio (hw.nowe ..)
theorem abs_ntr :
    |((z.weave s X).ntr-(z.weave s Y).ntr)-(X.ntr-Y.ntr)| ≤
      (z.G.res (s.b/s.a)-1)*X.nd₁ Y:=by
  have t₁:=Arena.Pt.owe_neg X.unitPt Y.unitPt 0
  have t₂:=Arena.Pt.owe_neg (z.weave s X).unitPt (z.weave s Y).unitPt 0
  simp only [neg_zero,zero_mul,add_zero] at t₁ t₂
  unfold Flag.ntr
  rw [← t₂,← t₁,sub_sub_sub_comm]
  unfold Flag.nd₁ Arena.Pt.d₁
  rw [mul_add]
  exact (abs_sub _ _).trans (add_le_add (hw.abs_nowe X Y 0) (hw.abs_nowe Y X 0))
theorem unit_mass :
    (z.weft s).unitView.mass=1:=by
  rw [mass_unitView,hw.unit_weft,div_self hw.pos_weft.ne']
end WeftOK
end Station
end Square
end
end
-- Unit OAI.NumberTheory.RankCircuits.Weave.Equivariant
section
noncomputable section
namespace Square
open NSA HX Growth
namespace Station
open Params Chassis Sheets Plates Trial Factory
open HX.Obj
variable {z:Station} {s:Slot}
variable (hs:z.Live s)
variable (i:(z.X s).Aut)
variable (hi: ∀ a:(Hy ℝ),(z.rad s a).comp i.hom=i.hom.comp (z.rad s a))
include hs hi
theorem equiv_weaver (U:(z.X s).Sub) :
    (z.weaver s (i.image U)).dim=(z.weaver s U).dim:=by
  apply mul_left_cancel₀ (weftRate_pos hs).ne'
  rw [weaver_dim z hs,weaver_dim z hs]
  have e x:((z.rad s x).image (i.image U)).dim=((z.rad s x).image U).dim:=by
    rw [← Hom.image_comp,hi,Hom.image_comp,i.dim_image]
  simp only [RadialView.hl,e]
theorem equiv_weaver_leak (U V:(z.X s).Sub) :
    (z.weaver s (i.image U)).leak (z.weaver s (i.image V)) =
      (z.weaver s U).leak (z.weaver s V):=by
  rw [Sub.leak_eq,Sub.leak_eq,← weaver_sup,← weaver_sup,← Hom.image_sup,
    equiv_weaver hs i hi,equiv_weaver hs i hi]
variable (X Y:(z.X s).Flag)
theorem equiv_weave_nowe (x:z.G.R) :
    (z.weave s (i.move X)).nowe (z.weave s (i.move Y)) x =
    (z.weave s X).nowe (z.weave s Y) x:=by
  rw [Flag.nowe_eq,Flag.nowe_eq,Flag.owe_eq_val,Flag.owe_eq_val,
    ← weave_shift,← weave_shift,← Iso.move_shift]
  congr 1
  simp only [Flag.over_layer]
  with_reducible_and_instances apply Piece.Layer.both
  intro t
  simp only [Piece.Layer.Rule.Goal,Flag.overDensity_val]
  exact equiv_weaver_leak hs i hi _ _
theorem equiv_weave_nd :
    (z.weave s (i.move X)).nd (z.weave s (i.move Y)) =
      (z.weave s X).nd (z.weave s Y):=by
  apply le_antisymm <;> apply Arena.Pt.d_le_of_owe_le
  · exact fun _ _=>(equiv_weave_nowe hs i hi X Y _).le
  · exact fun _ _=>(equiv_weave_nowe hs i hi Y X _).le
  · exact fun _ _=>(equiv_weave_nowe hs i hi X Y _).ge
  · exact fun _ _=>(equiv_weave_nowe hs i hi Y X _).ge
theorem equiv_weave_nd₁ :
    (z.weave s (i.move X)).nd₁ (z.weave s (i.move Y)) =
      (z.weave s X).nd₁ (z.weave s Y):=by
  exact congrArg₂ (·+·) (equiv_weave_nowe hs i hi X Y 0) (equiv_weave_nowe hs i hi Y X 0)
theorem equiv_weave_ntr :
    (z.weave s (i.move X)).ntr=(z.weave s X).ntr:=by
  rw [Flag.ntr_eq,Flag.ntr_eq]
  congr 1
  unfold Flag.tr
  simp only [Flag.lift_layer _ _ (Sub.legal_dim.app (legal_all _))]
  with_reducible_and_instances apply Piece.Layer.both
  intro t
  simp only [Piece.Layer.Rule.Goal,Flag.density_val]
  rw [cut_weave,cut_weave,Iso.cut_move,equiv_weaver hs i hi]
end Station
end Square
end
end
-- Unit OAI.NumberTheory.RankCircuits.SQ.Canvas
section
noncomputable section
namespace SQ.Setup
open Growth NSA Tally HX HX.Obj Square Square.Curve
open scoped Classical
open scoped Square.CastFees HX.Sizes
end SQ.Setup
section
section
open SQ SQ.Setup
open Growth NSA Tally HX HX.Obj Square Square.Curve
open scoped Classical
open scoped Square.CastFees HX.Sizes
set_option maxHeartbeats 500000 in
open NSA.HMeasure in
private theorem avg38 {I:NSA.Obj} {G g:Scale} (e:g≤G) (μ:HMeasure I)
    [HMeasure.SlimSupport μ] [G.ModMass μ] [g.ModMass μ] {f:I→G.R}
    (k:Legal f) (h:∀ t,g.Mod (f t).val):g.Mod (reval μ f).val:=by
  have m:=B35.resMod e (g.mod_mass μ)
  have : Testable (SupportObj μ):=SlimSupport.test
  by_cases ne:Nonempty (SupportObj μ)
  swap
  · have z:reval μ f=0:=by
      rw [←reval_zero μ]
      exact reval_congr μ k (legalK _) fun i hi=>(ne ⟨isub i (HFinset.mem_pred.mpr hi)⟩).elim
    rw [z,Scale.R.val_zero];exact g.mod_zero
  have w:Legal (fun i:SupportObj μ=>f (ival i)):=legal_subfun k
  obtain ⟨i,a⟩:=w.exists_min
  obtain ⟨j,b⟩:=w.exists_max
  have d:=reval_mono_on μ (legalK (f (ival i))) k fun x hx=>by simpa using a (isub x (HFinset.mem_pred.mpr hx))
  have u:=reval_mono_on μ k (legalK (f (ival j))) fun x hx=>by simpa using b (isub x (HFinset.mem_pred.mpr hx))
  rw [reval_const] at d u
  refine D37.mid ?_ ?_ d u
  · rw [Scale.R.val_mul];exact m.mul (h (ival i))
  rw [Scale.R.val_mul];exact m.mul (h (ival j))
theorem HX.Obj.Flag.Fits.mod_lift
    {G g:Scale} {κC:HX.Sig G} {C:HX G κC} {V:C.Obj} {X:V.Flag}
    (hx:X.Fits g) (f:V.Sub→G.R)
    (h: ∀ t,g.Mod (f (X.cut t)).val) (l:Legal f:=by solve_by_elim [legal_all,constPlot38]) :
    g.Mod (X.lift f).val:=by
  by_cases e:g≤G
  swap; · exact (X.lift f).mod.mono (le_of_not_ge e)
  obtain ⟨a,nn,m,b⟩ :=hx.bound
  have n:=m.mono e
  have hm:g.Mod (lineInt (-a) a (fun t=>f (X.cut t)) n.neg n).val:=by
    unfold lineInt
    have:=Scale.line_mass_approx n.neg n
    letI:g.ModMass (G.line (-a) a n.neg n):=⟨B35.approx (Scale.Tiny.mono this e)
      ((m.sub m.neg).max g.mod_zero)⟩
    have k:Legal (fun t=>f (X.cut t)):=
      legal_fun fun _ _ t=>l.map (((Flag.legal_cut.app (legal_all V)).app (legal_all X)).map t)
    exact avg38 e (G.line (-a) a n.neg n) k h
  have x:=h (-a)
  have y:=h (a+1)
  rw [b.low le_rfl] at x
  rw [b.high (by linarith)] at y
  rw [b.lift (by linarith only [nn]) f n.neg n l]
  exact (((B35.resMod e m.neg).mul x).sub ((B35.resMod e m).mul y)).add hm
end
end
namespace SQ.Setup
open Growth NSA Tally HX HX.Obj Square Square.Curve
open scoped Classical
open scoped Square.CastFees HX.Sizes
variable {z:Station} (k:Setup z)
variable (s:Slot)
def height (X:k.space.Flag):= -k.globalSec.dg X/z.G.res k.len
def deficit (X:k.space.Flag):=X.lift k.debt
def energy (U:(z.X s).Flag):= -(k.body s 0).dg U/z.G.res s.mu
def hEnergy (U:(z.X s).Flag):= -(k.body s 0).dg U/z.G.res s.nu
private theorem lg38 {G:Scale} {κC:HX.Sig G} {κH:HX.Sig G} {C:HX G κC} {H:HX G κH} {t:Roof G}
    {W:Curve C H t} [C.Compact] {X:C.Obj} {Y:HPrime→H.Obj}
    (a:W.Bundle X Y) (b:G.R):Legal (fun F=> -a.dg F/b):=by
  simp only [div_eq_mul_inv]
  have d:=((Curve.Bundle.legal_dg.app (legal_all X)).app a.legal_hot).app (legal_all a)
  exact legal_fun fun _ _ f=>(Scale.legal_mul.map (Scale.legal_neg.map
    ((d.map f).app (legal_all t.fast).plot))).app (legal_all b⁻¹).plot
theorem legal_height:Legal k.height:=lg38 _ _
theorem legal_deficit:Legal k.deficit:=
  legal_fun fun _ _ x=>((Flag.legal_lift.app (legal_all k.space)).map x).app k.legal_debt.plot
theorem legal_energy:Legal (k.energy s):=
  lg38 _ _
theorem legal_hEnergy:Legal (k.hEnergy s):=
  lg38 _ _
structure FixedFlag (X:k.space.Flag):Prop where
  fits:X.Fits k.f
  cut (t):k.Fixed (X.cut t)
structure PaidFlag (U:(z.X s).Flag):Prop where
  fits:U.Fits k.f
  cut (t):k.Paid s (U.cut t)
structure CleanFlag (C:(Hy ℝ)) (X:k.space.Flag):Prop where
  fits:X.Fits k.f
  cut (t):k.Clean C (X.cut t)
structure Portrait (X:k.space.Flag) (U:(z.X s).Flag):Prop where
  globalFits:X.Fits k.f
  fits:U.Fits k.f
  cut (t):k.Depicts s (X.cut t) (U.cut t)
variable {k s}
variable {X Y:k.space.Flag} {U V:(z.X s).Flag} {C:(Hy ℝ)}
theorem CleanFlag.fixed (h:k.CleanFlag C X):k.FixedFlag X:=
  ⟨h.fits,fun t=>(h.cut t).fixed⟩
theorem Portrait.fixed (h:k.Portrait s X U):k.FixedFlag X:=
  ⟨h.globalFits,fun t=>(h.cut t).fixed⟩
theorem Portrait.paid (h:k.Portrait s X U):k.PaidFlag s U:=
  ⟨h.fits,fun t=>(h.cut t).paid⟩
variable {r:(Hy ℝ)} {mr:z.G.Mod r}
theorem Portrait.shift (h:k.Portrait s X U) (m:k.f.Mod r) :
    k.Portrait s (X.shift r mr) (U.shift r mr):=by
  refine ⟨h.globalFits.shift m,h.fits.shift m,fun t=> ?_⟩
  rw [Flag.cut_shift,Flag.cut_shift]; exact h.cut _
variable (k)
theorem portrait_zero [Soundness] (hs:s.Good k.f):k.Portrait s 0 0:=by
  refine ⟨Flag.fits_zero,Flag.fits_zero,fun t=> ?_⟩
  simp only [Flag.cut_zero]
  split
  · exact k.depict_top hs
  · exact k.depict_bot (k.live38 hs)
theorem cleanFlag_zero (nn:0≤C) (m:k.f.Mod C):k.CleanFlag C 0:=by
  refine ⟨Flag.fits_zero,fun t=> ?_⟩
  rw [Flag.cut_zero]
  split
  · exact k.clean_top nn m
  · exact k.clean_bot nn m
theorem height_shift (X) (m:z.G.Mod r):k.height (X.shift r m)=k.height X:=by
  unfold height
  rw [k.globalSec.dg_shift X r m,k.globalSec_vol,mul_zero,add_zero]
theorem height_zero:k.height 0=0:=by simp [height,Bundle.dg]
theorem height_nonneg (X):0≤k.height X:=by
  refine div_nonneg (neg_nonneg.mpr ?_) (B35.nonneg (k.lm37.mono k.tg37) k.fp37.le)
  unfold Bundle.dg
  simp only [Flag.lift_layer _ _ (k.globalSec.ld38 _)]
  with_reducible_and_instances apply Piece.Layer.left
  intro t
  simp only [Piece.Layer.Rule.Goal,Piece.zero_val,Flag.density_val]
  rw [Flag.cut_zero]
  split
  · rw [Bundle.d_top,k.globalSec_vol,sub_zero]; exact k.globalSec_upper _
  · rw [Bundle.d_bot,sub_zero]; exact k.globalSec_upper _
variable {k}
theorem FixedFlag.deficit_nonneg [Tight] (h:k.FixedFlag X) :
    OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (z.G.res k.W.v) (0) (k.deficit X):=by
  unfold deficit
  simp only [Flag.lift_layer _ _ k.legal_debt]
  with_reducible_and_instances apply Piece.Layer.right
  intro t
  simp only [Piece.Layer.Rule.Goal,Piece.zero_val,Flag.density_val]
  by_cases m:k.f.Mod t
  · have d0:k.debt ((0:k.space.Flag).cut t)=0:=by
      rw [Flag.cut_zero]
      split
      · exact k.debt_top
      · exact k.debt_bot
    rw [d0,sub_zero]
    right
    exact ⟨(C38.pass k.wg38).mpr (debt_nonneg (h.cut t)),C38.rise k.wg38 (m.mono k.fw38.le)⟩
  · rw [h.fits.far m,sub_self]
    left; exact le_rfl
theorem CleanFlag.mod_deficit (h:k.CleanFlag C X):k.f.Mod (k.deficit X).val:=
  h.fits.mod_lift k.debt (fun t=>(h.cut t).mod_debt) k.legal_debt
theorem CleanFlag.mod_height (h:k.CleanFlag C X):k.f.Mod (k.height X).val:=by
  have b:=h.fits.mod_lift (fun W=>k.globalSec.d W/z.G.res k.len)
    (fun t=>by
      have g:=k.ft37.trans k.tg37
      have d:=k.lm37.mono k.tg37
      have u:=B35.resMod g (h.cut t).mod_height
      rw [Scale.res_div (k.globalSec.d _).mod d (C38.nz (k.fl37.mod.mono g) k.fp37),Scale.res_val] at u
      exact u)
    (legal_fun fun _ _ x=>(Scale.legal_div_const _).map ((k.globalSec.ld38 _).map x))
  rw [X.lift_div (fun W=>k.globalSec.d W) (z.G.res k.len) (k.globalSec.ld38 _)] at b
  unfold height Bundle.dg; rw [neg_div]
  exact b.neg
theorem PaidFlag.mod_dg (h:k.PaidFlag s U):k.f.Mod ((k.body s 0).dg U).val:=
  h.fits.mod_lift (fun W=>(k.body s 0).d W) (fun t=>h.cut t) ((k.body s 0).ld38 _)
end SQ.Setup
end
end
-- Unit OAI.NumberTheory.RankCircuits.SQ.Eng.Board
section
noncomputable section
namespace SQ.Eng
open Growth NSA Tally HX HX.Obj Square Square.Curve
open scoped Classical
variable {z:Station} (k:Setup z){I:Type}
structure Board (z:Station) (I:Type) where
  s:I→Slot
  d:I→(Hy ℝ)
  p:I→(Hy ℝ)
structure Weather (m:Scale) (ε lam b:(Hy ℝ)):Prop where
  scales: ⊥ < m∧m<k.g
  movement:0<ε∧OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (ε) (1)∧m.Mod ε⁻¹
  slope:0<lam∧Growth.Grow (2) (lam) (1)∧Growth.Grow (2) (1) (lam)
  slow:0<b∧OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (1) (b)∧OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (b*ε) (1)
structure Anchor (m:Scale) (a:Slot):Prop where
  good:a.Good k.g
  thin:m.Tiny a.mu∧m.Tiny a.ell
  deep:m.Tiny a.nu⁻¹
  cheap:m.Tiny (k.tax a/a.nu)
namespace Board
variable (Q:Board z I)
def α (i):=Q.p i/(2*Q.d i)
def v [Fintype I] (ε:(Hy ℝ)):= ∑ i,Q.p i*(Q.s i).mu/(2*ε)
def h [Fintype I] (ε:(Hy ℝ)):= ∑ i,Q.p i*(Q.s i).nu/(2*ε)
def blemish (ε:(Hy ℝ)) (i):=Q.p i*k.tax (Q.s i)/ε^2
def j [Fintype I] (ε:(Hy ℝ)):= ∑ i,Q.blemish k ε i
structure Fair (ε:(Hy ℝ)):Prop where
  freq (i):Growth.Grow (2) ((Q.s i).a) (1)∧Growth.Grow (2) (1) ((Q.s i).a)
  broad (i):Growth.Grow (2) (1) ((Q.s i).ell)
  thickness (i):Growth.Grow (2) ((Q.s i).t) (ε)∧Growth.Grow (2) (ε) ((Q.s i).t)
  apart:Pairwise fun i j=>(Q.s i).Apart (Q.s j)
  radius (i):0<Q.d i∧Growth.Grow (2) (Q.d i) (ε)∧Growth.Grow (2) (ε) (Q.d i)
  active (i):0<Q.p i∧Q.p i≤1/4∧Growth.Grow (2) (1) (Q.p i)
def Clear (m:Scale) (a:Slot):Prop:=
  ∀ i,m.Tiny (HitSide.lo.error a (Q.s i))
end Board
def prox (lam:(Hy ℝ)) (X Z:k.space.Flag):(Hy ℝ):=
  (k.height Z).val+lam*(Z.nd X).val^2/2
def price (lam:(Hy ℝ)) (s:Slot) (x F:(z.X s).Flag):(Hy ℝ):=
  (k.energy s F).val+lam*(F.nd x).val^2/2
def Prox (m:Scale) (ε lam:(Hy ℝ)) (X Y:k.space.Flag):Prop:=
  ∀ Z:k.space.Flag,Z.box (20*m.v)→k.FixedFlag Z →
    OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (m.v) (prox k lam X Y) (prox k lam X Z+ε^3)
def AnchorRecovery (m:Scale) (ε:(Hy ℝ)) (a:Slot) (x:(z.X a).Flag) (ξ:(Hy ℝ)):Prop:=
  ∃ F:(z.X a).Flag,F.box (2*m.v) ∧
    OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (m.v) ((F.nd x).val) (ε^3) ∧
    OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (m.v) ((k.hEnergy a F).val) (ξ+ε^3)
def AnchorPay (m : Scale) (ε lam τ : (Hy ℝ)) (a : Slot) (xa ya : (z.X a).Flag) : Prop :=
  OAI.NumberTheory.RankCircuits.Growth.Grow (2) (τ) (1) ∧
  ∃ ξ η : (Hy ℝ), m.Mod ξ ∧ m.Mod η ∧
  (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (m.v) (lam * (ξ - η)) (τ * ε ^ 2 + ε ^ 3)) ∧
  AnchorRecovery k m ε a xa ξ ∧ AnchorRecovery k m ε a ya η ∧
  ∃ C : (Hy ℝ), 0 ≤ C ∧ OAI.NumberTheory.RankCircuits.Growth.Grow (2) (C) (1) ∧ ∀ F : (z.X a).Flag, F.box (20 * m.v) →
    OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (m.v) (η) ((k.hEnergy a F).val + C * ε ^ 2 * (F.nd ya).val + ε ^ 3)
namespace Board
variable (Q:Board z I)
abbrev Flags:= ∀ i,(z.X (Q.s i)).Flag
def score (ε lam:(Hy ℝ)) (i:I) (x R T:(z.X (Q.s i)).Flag):(Hy ℝ):=
  Q.α i*(Q.s i).mu*(price k lam (Q.s i) x R-price k lam (Q.s i) x T)/ε^2
structure Alignment (m:Scale) (a:Slot) (X:k.space.Flag) (xa:(z.X a).Flag)
    (x:Q.Flags):Prop where
  box:X.box m.v
  anchorBox:xa.box m.v
  mainBox (i):(x i).box m.v
  anchor:k.Portrait a X xa
  main (i):k.Portrait (Q.s i) X (x i)
  height:m.Mod (k.height X).val
  cost (i):m.Mod (k.energy (Q.s i) (x i)).val
  pool (i):m.Tiny
    (((z.poolLow a (Q.s i)).map xa).nd₁ ((z.poolHigh a (Q.s i)).map (x i))).val
structure Valid (m:Scale) (ε lam b:(Hy ℝ)) (a:Slot)
    (X Y:k.space.Flag) (xa ya:(z.X a).Flag) (x y:Q.Flags):Prop where
  weather:Weather k m ε lam b
  anchor:Anchor k m a
  fair:Q.Fair ε
  clear:Q.Clear m a
  cross (i):z.PoolCross a (Q.s i)
  first:Q.Alignment k m a X xa x
  second:Q.Alignment k m a Y ya y
  prox:Prox k m ε lam X Y
structure Ideal (ε:(Hy ℝ)) (y L:Q.Flags):Prop where
  nudge (i):(L i).Nudged (y i) (Q.d i)
  mean (i):OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) ((L i).ntr.val-(y i).ntr.val) (ε)
  meanH (i) :
    OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) ((z.weave (Q.s i) (L i)).ntr.val-(z.weave (Q.s i) (y i)).ntr.val) (ε)
def hd (i) (X Y:(z.X (Q.s i)).Flag):(Hy ℝ):=
  ((z.weave (Q.s i) X).nd (z.weave (Q.s i) Y)).val
def echoCost [Fintype I] (y L Z:Q.Flags):(Hy ℝ):=
  ∑ i,Q.α i*(Q.s i).nu*((Q.hd i (Z i) (L i))^2-(Q.hd i (y i) (L i))^2)/2
structure Echo [Fintype I] (m:Scale) (ε lam b δ:(Hy ℝ))
    (X Y:k.space.Flag) (y L:Q.Flags):Prop where
  gap:0≤δ∧Growth.Grow (2) (δ) (1)
  bound (Z:k.space.Flag) (P:Q.Flags) {c:(Hy ℝ)} (clean:k.CleanFlag c Z)
      (portraits: ∀ i,k.Portrait (Q.s i) Z (P i))
      (box:Z.box (20*m.v)) (boxes: ∀ i,(P i).box (20*m.v))
      (near:Growth.Grow (2) ((Z.nd Y).val) (ε/b)) :
    OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (2) (0) ((prox k lam X Z-prox k lam X Y+Q.echoCost y L P
      + δ*ε*Q.h ε*(Z.nd Y).val)/(ε^2/b))
end Board
end SQ.Eng
end
end
-- Unit OAI.NumberTheory.RankCircuits.SQ.Eng.Routes
section
noncomputable section
namespace SQ.Eng.Board
open Growth NSA Tally HX HX.Obj Square Square.Curve
open scoped Classical
variable {z:Station} {k:Setup z} {I:Type} {Q:Board z I}
def polar {g:Scale} {D:Arena g} {V:D.Obj} (d e:g.R) (A B S T:V.Pt):g.R:=
  let U:=S.shift (-d)
  let W:=T.shift (-e)
  max 0 (((A.d U)^2+(B.d W)^2-(U.d W)^2)/2-2*(d+e)*A.d₁ B)
theorem legal_polar {g:Scale} (D:Arena g) :
    Legal (@polar g D):=
  legal_fun fun _ _ v=>plot_fun fun _ r1 _ d=>plot_fun fun _ r2 _ e =>
  plot_fun fun _ r3 _ a=>plot_fun fun _ r4 _ b=>plot_fun fun _ r5 _ s =>
  plot_fun fun _ r6 _ t =>
    by
      have w:=((((((v.r7 r1).r7 r2).r7 r3).r7 r4).r7 r5).r7 r6)
      have x:=(((((d.r7 r2).r7 r3).r7 r4).r7 r5).r7 r6)
      have y:=((((e.r7 r3).r7 r4).r7 r5).r7 r6)
      have i:=(((a.r7 r4).r7 r5).r7 r6)
      have j:=((b.r7 r5).r7 r6)
      have h:=Arena.Pt.legal_shift.map w
      have u:=(h.app (s.r7 r6)).app (Scale.legal_neg.map x)
      have q:=(h.app t).app (Scale.legal_neg.map y)
      have l:=Arena.Pt.legal_d.map w
      have m:=(Arena.Pt.legal_d₁.map w).app i
      have c:=(Scale.legal_mul.map (legal_all (2:g.R)).plot).app ((Scale.legal_add.map x).app y)
      have a1:=(Scale.legal_pow 2).map ((l.app i).app u)
      have b1:=(Scale.legal_pow 2).map ((l.app j).app q)
      have r:=(Scale.legal_pow 2).map ((l.app u).app q)
      have z:=(Scale.legal_div_const 2).map ((Scale.legal_sub.map ((Scale.legal_add.map a1).app b1)).app r)
      exact (Scale.legal_max.map (legal_all (0:g.R)).plot).app ((Scale.legal_sub.map z).app ((Scale.legal_mul.map c).app (m.app j)))
structure Edge (Q:Board z I) (k:Setup z) where
  low:I
  high:I
  p:HPrime
  n:(Hy ℕ)
  limited:Growth.Grow (2) (p.num) (1)
  has:z.Has p
  coat:k.coat p = .canon
  ne:p ≠ k.p₀
  lowLive:z.Live (Q.s low)
  highLive:z.Live (Q.s high)
  Arc:NSA.Obj.{0}
  small:k.g.Small Arc
  lo:Arc→Slot
  hi:Arc→Slot
  legal_lo:Legal lo
  legal_hi:Legal hi
  sub_lo (r):(lo r).RadSub (Q.s low)
  sub_hi (r):(hi r).RadSub (Q.s high)
  pair (r):z.Pairing (lo r) (hi r) p n
  disjoint:Pairwise fun r r'=>(lo r).Apart (lo r')
namespace Edge
variable (e:Q.Edge k)
instance small_G:z.G.Small e.Arc:=e.small.mono (k.gaps_g.2.2.1.le.trans (k.ft37.trans k.tg37))
abbrev node (r:e.Arc):=z.Lens (e.lo r) (e.hi r) e.p
theorem legal_node:Legal e.node:=
  legal_fun fun _ _ r=>((z.legal_Lens.map (e.legal_lo.map r)).app (e.legal_hi.map r)).app (legal_all e.p).plot
abbrev readLow (r):CutMap (z.X (Q.s e.low)) (e.node r):=
  z.loCut (e.pair r) e.lowLive (e.sub_lo r).le
abbrev readHigh (r):CutMap (z.X (Q.s e.high)) (e.node r):=
  z.hiCut (e.pair r) e.highLive (e.sub_hi r).le
theorem legal_readLow:Legal e.readLow:=
  legal_fun fun _ _ r=>(((((((z.legal_loCut.map (legal_all (Q.s e.low)).plot).app (legal_all e.p).plot).app
    (e.legal_lo.map r)).app (e.legal_hi.map r)).app (legal_all e.n).plot).app (plot_proof _)).app (plot_proof _)).app (plot_proof _)
theorem legal_readHigh:Legal e.readHigh:=
  legal_fun fun _ _ r=>(((((((z.legal_hiCut.map (legal_all (Q.s e.high)).plot).app (legal_all e.p).plot).app
    (e.legal_lo.map r)).app (e.legal_hi.map r)).app (legal_all e.n).plot).app (plot_proof _)).app (plot_proof _)).app (plot_proof _)
def rate (y L:Q.Flags) (r:e.Arc):=
  polar (z.G.res (Q.d e.low)) (z.G.res (Q.d e.high))
    ((e.readLow r).map (y e.low)).unitPt ((e.readHigh r).map (y e.high)).unitPt
    ((e.readLow r).map (L e.low)).unitPt ((e.readHigh r).map (L e.high)).unitPt
theorem legal_rate (y L:Q.Flags):Legal (e.rate y L):=
  legal_fun fun _ _ r=>by
    have b:=e.legal_node.map r
    have l:=((CutMap.legal_map.map (legal_all (z.X (Q.s e.low))).plot).app b).app (e.legal_readLow.map r)
    have h:=((CutMap.legal_map.map (legal_all (z.X (Q.s e.high))).plot).app b).app (e.legal_readHigh.map r)
    have n:=Flag.legal_unitPt.map b
    exact ((((((legal_polar _).map (HX.Obj.legal_unitView.map b)).app (legal_all (z.G.res (Q.d e.low))).plot).app
      (legal_all (z.G.res (Q.d e.high))).plot).app (n.app (l.app (legal_all (y e.low)).plot))).app
      (n.app (h.app (legal_all (y e.high)).plot))).app (n.app (l.app (legal_all (L e.low)).plot)) |>.app
        (n.app (h.app (legal_all (L e.high)).plot))
def reward (y L:Q.Flags):=
  z.G.res (Q.α e.low*Q.α e.high)*Scale.sum fun r=>(e.node r).dim*e.rate y L r
end Edge
structure Routes (Q:Board z I) (k:Setup z) (E:Type) where
  edge:E→Q.Edge k
  injective:Function.Injective fun i =>
    ((edge i).p,(edge i).n,(edge i).low,(edge i).high)
  compatible (i j):(edge i).p=(edge j).p →
    (edge i).low ≠ (edge j).high ∧
    ((edge i).low=(edge j).low∨(edge i).high=(edge j).high →
      (edge i).n=(edge j).n)
def Routes.reward {E} [Fintype E] (r:Q.Routes k E) (y L:Q.Flags):=
  ∑ i,(r.edge i).reward y L
end SQ.Eng.Board
end
end
-- Unit OAI.NumberTheory.RankCircuits.SQ.Eng.Contract
section
noncomputable section
namespace SQ.Eng
open Growth NSA Tally HX HX.Obj Square Square.Curve
open scoped Classical
variable {z:Station} {I:Type}
namespace Board
structure Award [Fintype I] (Q : Board z I) (k : Setup z)
    (m : Scale) (ε lam b τ : (Hy ℝ)) (X Y : k.space.Flag) (x y R : Q.Flags) : Prop where
  box (i) : (R i).box (10 * m.v)
  cost (i) : m.Mod (k.energy (Q.s i) (R i)).val
  near (i) : OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (((R i).nd (y i)).val) (ε)
  /- Solo test. -/

  single (i : I) (T : (z.X (Q.s i)).Flag) (nudge : T.Nudged (R i) (Q.d i / 3)) :
    OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (2) (Q.score k ε lam i (x i) (R i) T) (τ + 1000 * Q.blemish k ε i)
  /- Joint test. -/

  pay {E} [Fintype E] (routes : Q.Routes k E) (δ : (Hy ℝ)) (L : Q.Flags)
      (ideal : Q.Ideal ε y L) (echo : Q.Echo k m ε lam b δ X Y y L)
      (T : Q.Flags) (nudge : ∀ i, (T i).Nudged (R i) (Q.d i / 3))
      (close : ∀ i, OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (((T i).nd (L i)).val) (ε)) :
    OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (2) ((∑ i, Q.score k ε lam i (x i) (R i) (T i)) + (routes.reward y L).val / ε ^ 2) (τ + (1 + 100*δ) * Q.h ε * Q.v ε + 1000 * Q.j k ε)
end Board
class Engine : Prop where
  award {z : Station} {k : Setup z} {I : Type} [Fintype I] {Q : Board z I}
      {m : Scale} {ε lam b τ : (Hy ℝ)} {a : Slot} {X Y : k.space.Flag}
      {xa ya : (z.X a).Flag} {x y : Q.Flags}
      (valid : Q.Valid k m ε lam b a X Y xa ya x y)
      (pay : AnchorPay k m ε lam τ a xa ya) :
    ∃ R, Q.Award k m ε lam b τ X Y x y R
end SQ.Eng
end
end
namespace C38
open NSA OAI_S2Pin.NumberTheory.RankCircuits.Growth
variable {w u t a r x y b:Hy ℝ} {g:Scale}
theorem fee (m:g.Tiny w) (n:g.Mod b) (p:0<w) (j:w≤1) (q:0<u) (z:u^10=w)
    (h:0<a) (v:a^2=w) (e:u/2≤x) (f:x≤2*u) (c:w^2/2≤t) (d:t≤2*w^2) (k:w⁻¹^8≤r) :
    g.Tiny (x/b⁻¹+t/a+a/(r*t)+(hsqrt (hsqrt r))⁻¹/x):=by
  have l:w≤u:=by
    by_contra! y
    exact y.not_ge (z.ge.trans (pow_le_of_le_one q.le (y.le.trans j) (by decide:10≠0)))
  have s:0<x:=(half_pos q).trans_le e
  have i:0<t:=(by positivity:0<w^2/2).trans_le c
  have o:0<r:=(by positivity:0<w⁻¹^8).trans_le k
  have A:a≤1:=by nlinarith only [v,j]
  have D:w≤a:=by nlinarith only [v,A,h]
  have T:g.Tiny u:=by
    intro h
    apply m
    simpa only [one_pow,z] using Grow.pow h 10
  have L:g.Tiny (2*u):=by rw [two_mul];exact T.add T
  have U:g.Tiny (2*w):=by rw [two_mul];exact m.add m
  rw [div_inv_eq_mul]
  refine (((Scale.Tiny.mul_mod (Grow.trans_much (K36.rise s.le f) L) n).add
    (Grow.trans_much (K36.rise (div_pos i h).le ?_) U)).add
    (Grow.trans_much (K36.rise (div_pos h (mul_pos o i)).le ?_) U)).add
    (Grow.trans_much (K36.rise (div_nonneg (inv_nonneg.mpr (trop_hsqrt _).1) s.le) ?_) U)
  · rw [div_le_iff₀ h]
    exact d.trans (by rw [sq,mul_assoc];gcongr)
  · rw [div_le_iff₀ (mul_pos o i)]
    refine A.trans (le_trans ?_ (mul_le_mul_of_nonneg_left
      (mul_le_mul k c (by positivity) o.le) (by positivity)))
    rw [inv_pow]
    field_simp
    exact pow_le_one₀ p.le j
  · have z1:w⁻¹^2≤hsqrt (hsqrt r):=by
      apply (pow_le_pow_iff_left₀ (by positivity) (trop_hsqrt _).1 (by decide:4≠0)).mp
      rw [show hsqrt (hsqrt r)^4=(hsqrt (hsqrt r)^2)^2 by ring,
        Z37.ss (trop_hsqrt _).1,Z37.ss o.le,← pow_mul]
      exact k
    rw [div_le_iff₀ s]
    refine (inv_anti₀ (by positivity) z1).trans ?_
    rw [inv_pow,inv_inv]
    nlinarith only [mul_le_mul_of_nonneg_left (l.trans (by linarith only [e]:u≤2*x)) p.le]
end C38
-- Unit OAI.NumberTheory.RankCircuits.VF.Pool
section
noncomputable section
namespace Archive
open VF
open NSA Growth ScaleSeq Square HX HX.Obj Igneous
section
variable (z:Archive)
abbrev Pool (s:Slot):z.main.H.View gS:=
  (z.main.pool s hiSlot).volView gS ((QS_strictMono.monotone (by decide:1000000≤200000000)).trans N36.camp)
theorem legal_Pool:Legal z.Pool:=
  legal_fun fun _ _ s=>((HX.Obj.legal_volView (g:=gS)).map ((z.main.legal_pool.map s).app (legal_all hiSlot).plot)).app (plot_proof fun _=>(QS_strictMono.monotone (by decide:1000000≤200000000)).trans N36.camp)
example (s:Slot):z.main.G.Small (z.main.hitIdx s hiSlot):=inferInstance
end
variable {s:Slot} {p:HPrime}
theorem high38 (l:Low s):2*wickRatio⁻¹^8≤hitRatio s hiSlot:=by
  unfold hitRatio
  rw [div_eq_mul_inv,show hiSlot.a=anchorFreq from hiSlot_eq.1,inv_pow]
  exact mul_le_mul (K36.cap B35.twice (Q_large 2000000).2 (Q_pos _)).le
    (inv_anti₀ s.a_pos l.1.2) (inv_pos.mpr (s.a_pos.trans_le l.1.2)).le (Q_pos _).le
theorem pw38 (h:wickRatio⁻¹^8≤p.num):OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much 2 (1:Hy ℝ) p.num:=by
  rw [wickRatio,inv_inv] at h
  exact Much.trans_grow (Q_large 10000000).2 (K36.rise (Q_pos _).le
    ((le_self_pow₀ (N36.one _) (by decide:8≠0)).trans h))
theorem pool_error (l:Low s):gS.Tiny (HitSide.lo.error s hiSlot):=by
  unfold HitSide.error
  change gS.Tiny (s.ell/hiSlot.ell+_+_+_/s.ell)
  have m:(QS 3000000).Tiny wickRatio:=by
    apply B35.bigInv
    intro v
    apply Q_gap (by decide:3000000<10000000)
    apply Grow.mono_scale v
    let q:=QS 3000000
    change Growth.Grow _ (max 2 |(QS 3000000).v|) 1
    rw [abs_of_nonneg (zero_le_two.trans q.two_le),max_eq_right q.two_le]
    exact (QS_cmp _).1
  have j:=inv_pos.mpr (Q_pos 10000000)
  have b:=lowWidth_rule
  have d:hiSlot.t^2=wickRatio:=by rw [hiSlot_eq.2.2];exact Z37.ss j.le
  rw [show hiSlot.ell=(Q 3000000)⁻¹ from hiSlot_eq.2.1]
  apply Scale.Tiny.mono _ (QS_strictMono.monotone (by decide:1000000≤3000000))
  exact C38.fee m (N36.mq le_rfl) j (inv_le_one_of_one_le₀ (N36.one _)) b.1 b.2
    hiSlot.t_pos d l.2.1 l.2.2.1 l.2.2.2.1 l.2.2.2.2
    ((le_mul_of_one_le_left (pow_nonneg (inv_pos.mpr j).le 8) one_le_two).trans (high38 l))
theorem pool_num (l:Low s) (h:HitSide.lo.Eligible s hiSlot p) :
    (wickRatio⁻¹)^8≤p.num∧p.num≤Q 20000001:=by
  refine ⟨(le_div_iff₀ zero_lt_two).mpr (by rw [mul_comm];exact high38 l) |>.trans h.num.1,h.num.2.trans ?_⟩
  have b:Q 20000000*s.a≥1:=by
    simpa only [mul_inv_cancel₀ (Q_pos 20000000).ne'] using mul_le_mul_of_nonneg_left l.1.1 (Q_pos 20000000).le
  have d:hitRatio s hiSlot≤Q 20000000*Q 20000000:=by
    rw [hitRatio,show hiSlot.a=anchorFreq from hiSlot_eq.1]
    apply (div_le_iff₀ s.a_pos).mpr
    rw [mul_assoc]
    exact (Q_strictMono.monotone (by decide:2000000≤20000000)).trans (le_mul_of_one_le_right (Q_pos _).le b)
  apply (mul_le_mul_of_nonneg_left d zero_le_two).trans
  have v:=K36.same (Q 20000000)
  exact (K36.cap (by simpa only [one_mul] using Grow.mul (Grow.weaken B35.twice) (Grow.mul v v))
    (Q_gap (by decide:20000000<20000001)) (Q_pos _)).le
variable (z:Archive)
theorem poolCross (l:Low s):z.main.PoolCross s hiSlot:=
  z.main.poolCross_of z.effective (Slot.good37 l.good (QS_strictMono.monotone (by decide:20000000≤200000000))) z.main_slots
    (fun v=>pool_error l (Grow.weaken v))
    (fun p hp=>(z.main_primes p).mpr ((pool_num l hp).2.trans (Q_strictMono.monotone (by decide:20000001≤100000000))))
theorem pool_hits_num (l:Low s) (hp:p ∈ z.main.hits s hiSlot) :
    (wickRatio⁻¹)^8≤p.num∧p.num≤Q 20000001:=
  pool_num l (z.main.hits_eligible hp)
theorem pool_test (l:Low s) (hp:p ∈ z.main.hits s hiSlot) :
    TestPrime z.E p:=
  z.main_test p (z.main.hits_has hp) (pw38 (z.pool_hits_num l hp).1)
variable [PlaceAPI]
theorem pool_pays (l:Low s) (hp:p ∈ z.main.hits s hiSlot) :
    p ∈ z.vf.roof.pays:=
  (z.vf.pays_iff p).mpr ⟨z.main.hits_has hp,fun h=>by
    have u:(QS 20000001).Mod p.num:=B35.down (N36.mq le_rfl) p.num_pos.le (z.pool_hits_num l hp).2
    exact (not_le.mpr (QS_strictMono (by decide:20000001<40000005)))
      (Scale.le_def.mpr (B35.down (u.pow 2) (zero_le_two.trans z.vf.R.two_le) h.1))⟩
theorem pool_coat (l:Low s) (hp:p ∈ z.main.hits s hiSlot) :
    z.vf.coat p = .canon:=z.vf.coat_big (pw38 (z.pool_hits_num l hp).1)
end Archive
end
end
-- Unit OAI.NumberTheory.RankCircuits.VF.Producer
section
noncomputable section
namespace VF
open NSA Growth ScaleSeq Square HX HX.Obj Igneous
variable [PlaceAPI]
variable {z:Archive} {s t:Slot} {x y:(Hy ℝ)} {p:HPrime} {o:Output z}
variable (z) in
def outlook (s:Slot) (X:(z.main.X hiSlot).Flag) (T:(z.main.X s).Flag):=
    lowCost z s T +
      ((z.main.poolLow s hiSlot).map T).nd ((z.main.poolHigh s hiSlot).map X)^2/2
theorem legal_outlook (s:Slot):Legal (outlook z s):=
  legal_fun fun _ _ x=>plot_fun fun _ r1 _ t =>
    by
      let a:=z.main
      have u:=(a.legal_pool.app (legal_all s)).app (legal_all hiSlot)
      have q:=(CutMap.legal_map.app (legal_all (a.X s))).app u
      have k:=(CutMap.legal_map.app (legal_all (a.X hiSlot))).app u
      have r:=(q.app ((a.legal_poolLow.app (legal_all s)).app (legal_all hiSlot))).map t
      have b:=(k.app ((a.legal_poolHigh.app (legal_all s)).app (legal_all hiSlot))).map (x.r7 r1)
      exact (Scale.legal_add.map ((legal_lowCost z s).map t)).app
        ((Scale.legal_div_const 2).map ((Scale.legal_pow 2).map (((Flag.legal_nd.app u).map r).app b)))
structure Forecast (X:(z.main.X hiSlot).Flag) (o:Output z)
    (s:Slot) (F:(z.main.X s).Flag):Prop where
  onDial:F.On dial
  budget (u) :
    -(z.vf.body s 0).d (F.cut u)/z.main.G.res (wickRatio*s.nu)
      ≤z.main.G.res (Q 4200)
  near:OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (z.main.G.res mist.v) (F.nd (o.Y s)) (0)
  optimal (T) :
    T.box amplitude →
    OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (z.main.G.res mist.v) (outlook z s X F) (outlook z s X T)
structure Produced (X:(z.main.X hiSlot).Flag) (o:Output z):Prop
    extends Dawn o where
  forecast {s:Slot}:Low s→ ∃ F,Forecast X o s F
  height {x:(Hy ℝ)}:Wide x →
    OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (z.main.G.res mist.v) (sectionCost z x (o.K x)) (highCost z X)
class Producer : Prop where
  run (z : Archive) {I : NSA.Obj.{0}} [Testable I] (X : I → (z.main.X hiSlot).Flag)
    (h : Legal X) :
    ∃ o : I → Output z, Legal o ∧ ∀ i, Ready z (X i) → Produced (X i) (o i)
end VF
end
end
end OAI.NumberTheory.RankCircuits
