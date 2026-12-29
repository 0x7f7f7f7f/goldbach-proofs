import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D033
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA
open ShelfModel Transfer Transfer.Prog
universe u v
variable {j b:Stage} {p:Prop} {G:Type u} {A:G→Type v} {I:Obj.{v}} {e:Prog.Env G}
variable {s:Sample→G} {y: ∀i,A (s i)} {x:I} {f: ∀t,A t}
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
private abbrev zi {C:Sample→Type v} {w: ∀i,C i}:= @Rep.reidx j I C x w
private abbrev zu (F:G→Type v) {J:Obj.{v}}:=Prog.push G F J
end
open OAI.NumberTheory.RankCircuits.NSA.Transfer
-- Transfer helpers from the real operations module
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.FQ
open Gems OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open Transfer.Prog
private abbrev gridAt (z:Frame):=Inv.Palette.g (Frame.toPalette z)
namespace Input
open Classical
variable (z:Input) {I:NSA.Obj.{0}}
private abbrev ea51 (a:z.shapes):=(zu (fun q=>Shape (gridAt q.2)) (zu (fun q=>Frame) ze z.2) a)
private abbrev eb51 (a b:z.shapes):=(zu (fun q=>Shape (gridAt q.1.2)) (z.ea51 a) b)
open ShelfModel
private theorem shK {j:Stage} {F:Sample→Frame} (h:Rep j z.f F):
 Rep j z.shapes (fun i=>Shape (gridAt (F i))):=zt (zv h)
section
variable {j:Stage} {F:Sample→Frame} {a b:z.Reg} {u v:∀ i,Shape (gridAt (F i))}
private theorem homK (h:Rep j z.f F) (ha:Rep j a.val u) (hb:Rep j b.val v):
 Rep j (z.Map a b) (fun i=>Shape.Hom (u i) (v i)):=zt (zp (zp (zv h) ha) hb)
end
open HX Filter
set_option maxHeartbeats 1300000 in
set_option synthInstance.maxSize 2048 in
theorem comp67 {a b:z.Reg} (f:z.Map a b):
  @Knobs.Arr.comp z.knobs a a b f (Knobs.id (K:=z.knobs) a)=f:=by
 obtain ⟨j,F,h⟩:=exists_rep_hy z.f
 obtain ⟨r,U,e⟩:=(z.shK h).exists_rep a.val
 obtain ⟨s,V,g⟩:=(z.shK (zi h r)).exists_rep b.val
 obtain ⟨d,H,q⟩:=(z.homK (a:=a) (b:=b) (zi (zi h r) s) (zi e s) g).exists_rep f
 have p:=zi (zi (zi h r) s) d
 have u:=zi (zi e s) d
 have v:=zi g d
 have i:NSA.Rep d.stage (Knobs.id (K:=z.knobs) a:z.Map a a)
   (fun t=>(LinearMap.id:Shape.Hom (U (s (d t))) (U (s (d t))))):=zr (zp (zv p) u)
 have c:NSA.Rep d.stage (@Knobs.Arr.comp z.knobs a a b f (Knobs.id (K:=z.knobs) a):z.Map a b)
   (fun t=>(H t).comp LinearMap.id):=zr (zp (zp (zp (zp (zp (zv p) u) u) v) q) i)
 exact (c.eq_iff q).mpr (Eventually.of_forall fun t=>by simp)
set_option maxHeartbeats 750000 in
set_option synthInstance.maxSize 2048 in
def forward67 (a b:z.Reg):z.Map a b:=
 Prog.read _ (fun q=>Shape.Hom q.1.2 q.2)
  (fun q=>want (Shape.Hom q.1.2 q.2) (LinearMap.id:Shape.Hom q.2 q.2))
  (z.eb51 a.1 b.1) (z.Map a b) (by
   obtain ⟨j,F,h⟩:=exists_rep_hy z.f
   obtain ⟨r,U,e⟩:=(z.shK h).exists_rep a.val
   obtain ⟨s,V,g⟩:=(z.shK (zi h r)).exists_rep b.val
   exact Prog.fits _ _ _ _ _ _ (zp (zp (zv (zi (zi h r) s)) (zi e s)) g)
    (z.homK (a:=a) (b:=b) (zi (zi h r) s) (zi e s) g))
set_option maxHeartbeats 1100000 in
set_option synthInstance.maxSize 2048 in
theorem forward67_self (a:z.Reg):z.forward67 a a=Knobs.id (K:=z.knobs) a:=by
 obtain ⟨j,F,h⟩:=exists_rep_hy z.f
 obtain ⟨r,U,e⟩:=(z.shK h).exists_rep a.val
 have i:NSA.Rep r.stage (Knobs.id (K:=z.knobs) a:z.Map a a)
  (fun t=>(LinearMap.id:Shape.Hom (U t) (U t))):=zr (zp (zv (zi h r)) e)
 have v:NSA.Rep r.stage (z.forward67 a a) (fun t=>want (Shape.Hom (U t) (U t))
  (LinearMap.id:Shape.Hom (U t) (U t))):=zr (zp (zp (zv (zi h r)) e) e)
 exact (v.eq_iff i).mpr (Eventually.of_forall fun t=>want_self _ _)
set_option maxHeartbeats 750000 in
set_option synthInstance.maxSize 2048 in
def back67 (a b:z.Reg):z.Map a b:=
 Prog.read _ (fun q=>Shape.Hom q.1.2 q.2)
  (fun q=>want (Shape.Hom q.1.2 q.2) (LinearMap.id:Shape.Hom q.1.2 q.1.2))
  (z.eb51 a.1 b.1) (z.Map a b) (by
   obtain ⟨j,F,h⟩:=exists_rep_hy z.f
   obtain ⟨r,U,e⟩:=(z.shK h).exists_rep a.val
   obtain ⟨s,V,g⟩:=(z.shK (zi h r)).exists_rep b.val
   exact Prog.fits _ _ _ _ _ _ (zp (zp (zv (zi (zi h r) s)) (zi e s)) g)
    (z.homK (a:=a) (b:=b) (zi (zi h r) s) (zi e s) g))
set_option maxHeartbeats 1100000 in
set_option synthInstance.maxSize 2048 in
theorem back67_self (a:z.Reg):z.back67 a a=Knobs.id (K:=z.knobs) a:=by
 obtain ⟨j,F,h⟩:=exists_rep_hy z.f
 obtain ⟨r,U,e⟩:=(z.shK h).exists_rep a.val
 have i:NSA.Rep r.stage (Knobs.id (K:=z.knobs) a:z.Map a a)
  (fun t=>(LinearMap.id:Shape.Hom (U t) (U t))):=zr (zp (zv (zi h r)) e)
 have v:NSA.Rep r.stage (z.back67 a a) (fun t=>want (Shape.Hom (U t) (U t))
  (LinearMap.id:Shape.Hom (U t) (U t))):=zr (zp (zp (zv (zi h r)) e) e)
 exact (v.eq_iff i).mpr (Eventually.of_forall fun t=>want_self _ _)
set_option maxHeartbeats 1300000 in
set_option synthInstance.maxSize 2048 in
def eval67 (a:z.Reg) (w:I→z.Reg) (i:I):z.Map a (w i):=
 (Prog.read _ (fun q=>Shape.Hom q.1.1.1.1.2 q.1.1.1.2) (fun q=>want (Shape.Hom q.1.1.1.1.2 q.1.1.1.2) (LinearMap.proj (R:=Gems.Grid.𝕜 (gridAt q.1.1.1.1.1.2)) (φ:=fun j=>(q.1.2 j).Sig) q.2)) (zu (fun q=>q.1.2) (zu (fun q=>q.2→Shape (gridAt q.1.1.1.2)) (zu (fun q=>Type) (z.eb51 (a.1) ((w i).1)) I) (opack (fun i₀=>(w i₀).1))) i) (z.Map a (w i)) (zc (fun _=>zx I _ (zs Type) (fun _ b=>zx z.2 _ (zs Frame) (fun _ c=>zd (opack (fun i₀=>(w i₀).1)) _ (zt (zp (zv b) (zt (zv c)))) (fun d _ e=>zd i _ (zi b d) (fun j _ k=>zd (a.1) _ (zt (zv (zi (zi c d) j))) (fun l _ m=>zd ((w i).1) _ (zt (zv (zi (zi (zi c d) j) l))) (fun n _ o=>zb (zf (zp (zp (zp (zp (zp (zv (zi (zi (zi (zi c d) j) l) n)) (zi m n)) o) (zi (zi (zi (zi b d) j) l) n)) (zi (zi (zi e j) l) n)) (zi (zi k l) n)) (zt (zp (zp (zv (zi (zi (zi (zi c d) j) l) n)) (zi m n)) o))))))))))))
end Input
end OAI.NumberTheory.EllipticRank.FQ
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
-- Reused 5 checked declarations from Conjectures.Bsd.LfunctionRational.Part60
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
namespace Archive
open NSA Igneous Square
variable (z:Archive) [z.Ukulele]
abbrev motionPlay:Sync.Play z.Z where
 toFun:=z.motion
 map_one' :=z.motion_one
 map_mul' :=z.motion_mul
theorem motionPlay_apply (s):z.motionPlay s=z.motion s:=rfl
end Archive
end OAI.NumberTheory.RankCircuits
end
end
-- Reused 8 checked declarations from Conjectures.Bsd.LfunctionRational.Part60
section
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostLE → plg,Much → pmg
noncomputable section
namespace OAI.NumberTheory.RankCircuits.MW
open NSA Growth HX HX.Obj Square Square.Curve
open scoped Square.CastFees
open Tariff
variable {z:Station}
def Ship (D:Tariff z.k) (M:z.mat):Prop:=
 M≠0→0≤D.deg∧ ∀(t:(fixed ℝ)) (b:z.k.K),0≤ t→(arch t-D).Cost b→
  z.OK (b•M)∧z.ht (b•M)≤ t/z.n
open NSA.Pin21
namespace Ship
variable {D E:Tariff z.k} {M:z.mat}
theorem mono (h:Ship D M) (e:D≤E):Ship E M:=
 fun n=>⟨(h n).1.trans (deg_mono e),fun t b ht hb=>
  (h n).2 t b ht (hb.mono (sub_le_sub_left e _))⟩
set_option maxHeartbeats 1400000 in
set_option synthInstance.maxSize 2048 in
theorem scalar {a:z.k.K} (h:D.Cost a):Ship D (z.scalar a):=by
 intro n
 refine ⟨h.deg_nn ?_,?_⟩
 · intro e;apply n;rw [e]
   refine (ask (ad (ad start z.k) z.L) _).use ?_
   rintro ⟨⟨_,K⟩,L⟩;simp
 intro t b ht hb
 obtain ⟨w,p,_⟩:=cost_arch.mp (by simpa using hb.mul h:(arch t).Cost (b*a))
 rw [show b•z.scalar a=z.scalar (b*a) by
     refine (ask (ad (ad (ad (ad start z.k) z.L) a) b) _).use ?_
     rintro ⟨⟨⟨⟨_,K⟩,L⟩,a⟩,b⟩;exact smul_smul ..,
    z.ht_scalar_eq]
 exact ⟨z.ok_scalar w,div_le_div_of_nonneg_right (p ht) z.on_n.1.le⟩
set_option maxHeartbeats 1400000 in
set_option synthInstance.maxSize 2048 in
theorem smul {a:z.k.K} (h:Ship D M) (p:E.Cost a):
  Ship (D+E) (a•M):=by
 intro n
 have an:a≠0:=by
  intro e;apply n;rw [e]
  refine (ask (ad (ad (ad start z.k) z.L) M) _).use ?_
  rintro ⟨⟨⟨_,K⟩,L⟩,M⟩;simp
 have mn:M≠0:=by
  intro e;apply n;rw [e]
  refine (ask (ad (ad (ad start z.k) z.L) a) _).use ?_
  rintro ⟨⟨⟨_,K⟩,L⟩,a⟩;simp
 refine ⟨by rw [deg_add];exact add_nonneg (h mn).1 (p.deg_nn an),?_⟩
 intro t b ht k
 rw [show b•a•M=(b*a)•M by
  refine (ask (ad (ad (ad (ad (ad start z.k) z.L) M) a) b) _).use ?_
  rintro ⟨⟨⟨⟨⟨_,K⟩,L⟩,M⟩,a⟩,b⟩;exact smul_smul ..]
 exact (h mn).2 _ _ ht ((k.mul p).mono (by apply le_of_eq;abel))
set_option maxHeartbeats 1400000 in
set_option synthInstance.maxSize 2048 in
theorem price_of_clear {t:(fixed ℝ)} {a:z.k.K} (n:a≠0) (p:(arch t).Cost a)
  (ok:z.OK (a•M)) (b:z.ht (a•M)≤ t/z.n):
  z.price M≤ t/z.n:=by
 obtain ⟨w,e,k⟩:=cost_arch.mp p
 have f:=z.finite
 have np:=z.n_pos
 have c:=e (k n)
 revert n w ok b f c np
 refine (ask (ad (ad (ad (ad (ad (ad start z.k) z.L) z.n) M) a) t) _).use ?_
 rintro ⟨⟨⟨⟨⟨⟨_,K⟩,L⟩,N⟩,M⟩,a⟩,t⟩ n ok b w f np c
 letI:Finite L:=f
 have nn:0<(N:ℝ):=by exact_mod_cast (show 0<N from np)
 exact div_le_div_of_nonneg_right
  (Clear.rowPrice_le (show Clear M a t from ⟨n,w,ok,c,(div_le_div_iff_of_pos_right nn).mp b⟩))
  nn.le
set_option maxHeartbeats 1400000 in
set_option synthInstance.maxSize 2048 in
theorem price [PlaceAPI] (h:Ship D M) (d:0≤D):
   z.price M≤(D.deg+hurdle z.k)/z.n:=by
 obtain ⟨a,n,p⟩:=small (arch (D.deg+hurdle z.k)-D) (by simp)
 have p' :=p.mono (sub_le_self _ d)
 have t:0≤D.deg+hurdle z.k:=by simpa using p'.deg_nn n
 by_cases m:M=0
 · rw [m,z.price_zero];exact div_nonneg t z.on_n.1.le
 obtain ⟨ok,b⟩:=(h m).2 _ _ t p
 exact price_of_clear n p' ok b
end Ship
set_option maxHeartbeats 1400000 in
set_option synthInstance.maxSize 2048 in
theorem hurdle_bounds (z:Station):0≤hurdle z.k∧z.u.Mod (hurdle z.k):=by
 have eq:hurdle z.k=100*(1+hlog z.k.dg)^2+z.k.rd:=by
  refine (ask (ad start z.k) _).use ?_
  rintro ⟨_,K⟩;rfl
 rw [eq]
 have r:z.u.Mod 100:=by simpa using z.u.mod_std 100
 exact ⟨add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) z.k.rd_nonneg,
  (r.mul ((z.u.mod_one.add z.fits.log_dg).pow 2)).add z.fits.rd⟩
namespace Stage
open scoped Bounds
variable (S:Stage z)
def amount (D:Tariff z.k):(fixed ℝ):=D.deg/S.N
set_option synthInstance.maxSize 2048 in
def band (_S:Stage z) (D:Tariff z.k):(fixed ℝ):=D.deg/z.n
theorem price_ratio (t:(fixed ℝ)):S.u*(t/z.n)= t/S.N:=by
 unfold N;field_simp [S.unit.1.ne']
theorem amount_eq (D):S.amount D= S.u*S.band D:=(S.price_ratio _).symm
@[simp] theorem amount_zero:S.amount 0=0:=by simp [amount]
@[simp] theorem amount_add (D E):S.amount (D+E)= S.amount D+S.amount E:=by simp [amount,add_div]
@[simp] theorem amount_sub (D E):S.amount (D-E)= S.amount D-S.amount E:=by simp [amount,sub_div]
@[simp] theorem amount_neg (D):S.amount (-D)= -S.amount D:=by simp [amount,neg_div]
@[simp] theorem amount_arch (r):S.amount (arch r)=r/S.N:=by simp [amount]
theorem amount_mono {D E} (h:D≤E):S.amount D≤ S.amount E:=
 div_le_div_of_nonneg_right (deg_mono h) S.N_pos.le
theorem amount_nn {D} (h:0≤D):0≤ S.amount D:=by simpa using S.amount_mono h
theorem hurdle_tiny:(pmg S.r.v (hurdle z.k/S.N) 1):=by
 have n:=(B35.nLarge z.bounds.1 z.bounds.2 (trop_hnatCast _)).mono z.sharp_ge
 have t:=(n.mul_mod ((hurdle_bounds z).2.mono z.ug35)).mul_mod (S.unit.2.1.mono (S.k.fu37.trans z.ug35))
 rw [←S.price_ratio,div_eq_mul_inv,mul_comm (hurdle z.k),mul_comm S.u]
 exact t.mono (S.gaps.2.le.trans (S.k.fu37.trans z.ug35))
structure Modest (D:Tariff z.k):Prop where
 amount:S.r.Mod (S.amount D)
 pos:S.r.Mod (S.amount D.posD)
variable {S} {D E:Tariff z.k}
theorem Modest.nn (h:0≤D) (b:S.r.Mod (S.amount D)):S.Modest D:=
 ⟨b,by rwa [posD_eq h]⟩
theorem modest_zero (S:Stage z):S.Modest 0:= .nn le_rfl (by rw [amount_zero];exact S.r.mod_zero)
theorem Modest.neg (d:S.Modest D):S.Modest (-D):=by
 rcases d with ⟨p,q⟩
 exact ⟨by rw [amount_neg];exact p.neg,by rw [posD_neg,amount_sub];exact q.sub p⟩
theorem Modest.add (d:S.Modest D) (e:S.Modest E):S.Modest (D+E):=by
 have h:=S.amount_mono (posD_le (add_le_add D.le_posD E.le_posD) (add_nonneg D.posD_nn E.posD_nn))
 rw [S.amount_add] at h
 exact ⟨by rw [S.amount_add];exact d.amount.add e.amount,
  (d.pos.add e.pos).of_between (S.amount_nn (D+E).posD_nn) h⟩
theorem Modest.sub (d:S.Modest D) (e:S.Modest E):S.Modest (D-E):=by
 rw [sub_eq_add_neg];exact d.add e.neg
theorem Modest.arch {t} (p:S.r.Mod (t/S.N)):S.Modest (arch t):=by
 rcases le_total 0 t with h|h
 · exact .nn (arch_nn h) (by rwa [amount_arch])
 · rw [←neg_neg (Tariff.arch t)]
   apply Modest.neg
   rw [←arch_neg]
   exact .nn (arch_nn (neg_nonneg.mpr h)) (by rw [amount_arch,neg_div];exact p.neg)
theorem Modest.band (d:S.Modest D):S.k.f.Mod (S.band D):=by
 have t:=S.unit.2.2.mul (d.amount.mono S.gaps.2.le)
 rwa [S.amount_eq,inv_mul_cancel_left₀ S.unit.1.ne'] at t
structure Spare (S:Stage z) (R:Tariff z.k):Prop where
 nn:0≤R
 tiny:(pmg S.r.v (S.amount R) 1)
theorem Spare.modest (d:S.Spare D):S.Modest D:=
 .nn d.nn (Scale.Tiny.mod d.tiny)
theorem Spare.add (d:S.Spare D) (e:S.Spare E):S.Spare (D+E):=
 ⟨add_nonneg d.nn e.nn,by rw [amount_add];exact Much.add d.tiny e.tiny⟩
theorem spare_hurdle (S:Stage z):S.Spare (arch (hurdle z.k)):=
 ⟨arch_nn (hurdle_bounds z).1,by rw [amount_arch];exact S.hurdle_tiny⟩
theorem spare_zero (S:Stage z):S.Spare 0:=⟨le_rfl,by rw [amount_zero];exact S.r.tiny_zero⟩
set_option synthInstance.maxSize 2048 in
def Lite (S:Stage z) (a:z.k.K):=S.r.Mod (logHt a/S.N)
theorem Modest.lite (d:S.Modest D) {a} (h:D.Cost a):S.Lite a:=by
 have u:logHt a/S.N≤ S.amount D.posD:=
  div_le_div_of_nonneg_right h.ht S.N_pos.le
 unfold Lite
 exact d.pos.of_between (div_nonneg (logHt_nn a) S.N_pos.le) u
theorem Lite.inv {a} (a₀:S.Lite a):S.Lite a⁻¹:=by
 unfold Lite;rw [logHt_inv];exact a₀
private theorem deg46 (a:z.k.K):(prin a).posD.deg=logHt a:=by
 refine (ask (ad (ad start z.k) a) _).use ?_
 rintro ⟨⟨_,K⟩,a⟩
 exact (Divisor.ht_eq a).symm
theorem Lite.principal {a} (a₀:S.Lite a):S.Modest (prin a):=by
 have h:=deg46 (z:=z) a
 exact ⟨by simpa [amount] using S.r.mod_zero,by unfold amount;rw [h];exact a₀⟩
theorem Lite.mul {a b} (a₀:S.Lite a) (b₀:S.Lite b):S.Lite (a*b):=
 (a₀.principal.add b₀.principal).lite ((cost_prin a).mul (cost_prin b))
theorem lite_one (S:Stage z):S.Lite 1:=by unfold Lite;rw [logHt_one,zero_div];exact S.r.mod_zero
variable [PlaceAPI]
theorem scalar_price (a:z.k.K):
  z.price (z.scalar a)≤(logHt a+hurdle z.k)/z.n:=by
 have h:=deg46 (z:=z) a
 rw [←h]
 exact ((Ship.scalar (cost_prin a)).mono (prin a).le_posD).price (prin a).posD_nn
theorem Modest.price (d:S.Modest D) {M} (h:Ship D M):S.k.f.Mod (z.price M):=by
 have v:=(h.mono D.le_posD).price D.posD_nn
 rw [add_div] at v
 change z.price M≤ S.band D.posD+hurdle z.k/z.n at v
 have h₀:=S.spare_hurdle.modest.band
 rw [Stage.band,deg_arch] at h₀
 exact ((Modest.band (Modest.nn D.posD_nn d.pos)).add h₀).of_between (z.price_nonneg _) v
theorem Modest.cheap (d:S.Modest D) {M} (h:Ship D M):z.Cheap M:=by
 exact (d.price h).mono (S.k.fu37.trans z.gaps_d.1.le)
theorem Lite.price {a} (a₀:S.Lite a):S.k.f.Mod (z.price (z.scalar a)):=
 a₀.principal.price (Ship.scalar (cost_prin a))
theorem Lite.cheap {a} (a₀:S.Lite a):z.Cheap (z.scalar a):=
 a₀.principal.cheap (Ship.scalar (cost_prin a))
set_option maxHeartbeats 1400000 in
set_option synthInstance.maxSize 2048 in
theorem arc_ship [SQ.Passage]
   {x y:(fixed ℝ)} {M} (hx:z.u.Mod x) (hy:z.u.Mod y)
   {t:(fixed ℝ)} (e:(plg S.r.v (S.u*(x+t/z.n-y)) 0))
   (cheap:z.Cheap M) (d:S.Spare D) (h:Ship (arch t+D) M):
   (S.arc x).Flow (S.arc y) (z.ver S.s M):=by
 by_cases m:M=0
 · rw [m,z.ver_zero S.live]
   exact S.D.book.zero _ _
 let r:=D.deg+hurdle z.k
 obtain ⟨b,n,p⟩:=small (arch r-D) (by simp [r])
 obtain ⟨w,home,r0⟩:=cost_arch.mp (p.mono (sub_le_self _ d.nn))
 have deg:0≤ t+r:=by
   have h₀:=(h m).1;simp only [deg_add,deg_arch] at h₀
   dsimp [r]
   rw [←add_assoc]
   exact add_nonneg h₀ (hurdle_bounds z).1
 obtain ⟨ok,bound⟩:=(h m).2 (t+r) b deg
   (by rw [arch_add,add_sub_add_left_eq_sub];exact p)
 have tiny:(pmg S.r.v (S.u*(r/z.n)) 1):=by
   rw [S.price_ratio,add_div]
   change (pmg S.r.v (S.amount D+_) 1)
   exact Much.add d.tiny S.hurdle_tiny
 refine S.clear_ver hx hy cheap n (z.ok_scalar w) ?_ ok ?_
 · rw [z.ht_scalar_eq]
   have k:=div_le_div_of_nonneg_right (home (r0 n)) z.on_n.1.le
   have l:=mul_le_mul_of_nonneg_left k S.unit.1.le
   exact AlmostLE.trans (AlmostLE.of_le l) (B35.bound tiny (sub_zero _).le)
 · rw [add_div] at bound
   have w:=AlmostLE.add e (show plg S.r.v (S.u*(r/z.n)) 0 from B35.bound tiny (sub_zero _).le)
   rw [add_zero] at w
   refine AlmostLE.trans (AlmostLE.of_le ?_) w
   rw [←mul_add]
   apply mul_le_mul_of_nonneg_left _ S.unit.1.le
   linarith only [bound]
end Stage
end OAI.NumberTheory.RankCircuits.MW
end
end
section
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostEq → peg,AlmostLE → plg
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Igneous.Sync
open Arena NSA Growth ScaleSeq
variable {A:Arena topS} {V:A.Obj}
structure Reference (P:Play V) (k:(fixed ℕ)) (R:V.Pt):Prop where
 retirement:RetireOK k
 legal:Legal (fun s=>P s)
 steady:Steady P k R
 bound: ∀x,ScoreOK k outer x→(Grow (Q 466) (lap P R R x) (1+voice x))
 apart: ∀x y,ScoreOK k outer x→ScoreOK k outer y→Apart x y→
  voice x+voice y≤outer→
  (peg outer (lap P R R (x+y)) (lap P R R x+lap P R R y))
structure Echo (P:Play V) (k:(fixed ℕ)) (R X:V.Pt):Prop where
 near:(Grow (Q 466) (len X R) 1)
 steady:Steady P k X
 disp: ∀x,ScoreOK k outer x→
  (plg outer (lap P X X x) (lap P R R x))
variable {P:Play V} {k:(fixed ℕ)} {R X Y:V.Pt}
private lemma step46 {u v x y g:Hy ℝ} (h:plg g x y) (k:u-v≤x-y):plg g u v:=
 (bn (le_max_right ..) (max_le_max k le_rfl)).trans_much h
private lemma atG46 {n:ℕ} (h:n≤1000000):Bnd gS.v (Q n):=
 Bnd.base (qB h) (QS_cmp _).2
private lemma down46 {q x y u:Hy ℝ} (r:Bnd q u) (h:peg q x y):peg u x y:=
 fun v=>h (Grow.change v r)
private lemma cut46 {q x y u:Hy ℝ} (r:Bnd q u) (h:plg q x y):plg u x y:=
 fun v=>h (Grow.change v r)
private lemma small46:Bnd gS.v scoreBudget:=atG46 (by decide:475≤1000000)
private lemma out46:Bnd gS.v outer:=atG46 (by decide:490≤1000000)
private lemma sz46 {g d u v x s:Hy ℝ} (p:0≤ s) (l:0≤d) (m:d≤x)
  (r:|u-v| ≤x) (hx:Bnd g x) (h:Grow g (v^2) (1+s)):
  Grow g ((d^2+v^2-u^2)^2) (1+s):=by
 have a:Bnd g d:=hx.down l m
 have b:Bnd g (u-v):=Grow.trans (Grow.of_abs_le (r.trans (le_abs_self _))) hx
 have q:=Bnd.power a 2
 have k:=Bnd.power b 2
 have f:Bnd g (d^2-(u-v)^2):=by
  rw [sub_eq_add_neg]
  exact q.plus (Grow.trans (Grow.of_abs_le (abs_neg _).le) k)
 have u₀:Grow g ((d^2-(u-v)^2)^2) (1+s):=
  (Bnd.power f 2).trans (bn zero_le_one (le_add_of_nonneg_right p))
 have u₁:=Grow.mul (Bnd.power (b.plus b) 2) h
 rw [one_mul] at u₁
 apply Grow.trans _ ((u₀.add u₀).add (u₁.add u₁))
 apply bn (sq_nonneg _)
 nlinarith only [sq_nonneg (d^2-(u-v)^2+((u-v)+(u-v))*v)]
theorem Reference.echo (r:Reference P k R):Echo P k R R:=
 ⟨by rw [len_self];exact bn le_rfl zero_le_one,r.steady,fun _ _=>AlmostLE.refl _⟩
theorem Echo.half (a:Echo P k R X) (b:Echo P k R Y):
  Echo P k R (Sync.half X Y) where
 near:=by
  apply Grow.trans _ (Grow.add a.near b.near)
  exact bn (len_nonneg ..) ((len_half X Y R).trans
    (half_le_self (add_nonneg (len_nonneg ..) (len_nonneg ..))))
 steady:=a.steady.half b.steady
 disp x hx:=by
  have av (s t u:(fixed ℝ)) (p:0≤ s) (le:s≤(t+u)/2):
     s^2≤(t^2+u^2)/2:=by
    nlinarith [sq_nonneg (t-u)]
  have h:lap P (Sync.half X Y) (Sync.half X Y) x≤
     (lap P X X x+lap P Y Y x)/2:=
    av _ _ _ (len_nonneg ..) (len_disp_half ..)
  by_cases e:lap P (Sync.half X Y) (Sync.half X Y) x≤lap P R R x
  · exact AlmostLE.of_le e
  refine step46 (AlmostLE.add (a.disp x hx) (b.disp x hx)) ?_
  linarith only [h,e]
def residual (P:Play V) (R X Y:V.Pt) (x:ScoreVec):(fixed ℝ):=
 dsq X Y+lap P R R x-lap P X Y x
open NSA.Transfer NSA.Transfer.Prog
set_option maxHeartbeats 310000 in
private lemma ldil46:Legal (fun x:ScoreVec=>dil x):=by
 refine legal_fun fun I _ p=>?_
 unfold dil
 exact plot_read _ _ _ (plot_push _ _ (legal_auto _ I) p)
set_option maxHeartbeats 460000 in
private lemma per46:Legal framePerm:=by
 refine legal_fun fun I x h=>?_
 unfold framePerm
 exact plot_read _ _ _ (plot_push _ _ (legal_auto _ I) h)
set_option maxHeartbeats 460000 in
private lemma uni46:Legal frameU:=by
 refine legal_fun fun I x h=>?_
 unfold frameU
 exact plot_read _ _ _ (plot_push _ _ (legal_auto _ I) h)
open Matrix
set_option maxHeartbeats 260000 in
private lemma mv46 {I:Probe} (p:I→HPerm Tile) (a:I→Arr Tile (HGL Marker ℤ))
  (c:Arr Tile (HMatrix Marker Bit ℤ)) (hp:Plot p) (ha:Plot a):
  Plot (fun i=>move (p i) (a i) c):=by
 unfold move
 dsimp+instances only [Pin21.Image.pick,Pin25.ad,Pin21.extend,Pin25.im,Pin21.im,Sigma.casesOn]
 with_reducible
  refine plot_read (I:=I) (A:=fun _=>Move) _ _ _ ?_
 refine plot_push _ _ ?_ (legal_auto c I)
 refine plot_push _ _ ?_ ha
 exact plot_push _ _ (legal_auto _ I) hp
private lemma fol46:Legal follow:=by
 refine legal_fun fun I x h=>?_
 exact mv46 _ _ (iconst Tile 0) (per46.map h) (uni46.map h)
private lemma strike46:Legal strike:=legal_fun fun _ _ p=>fol46.map (ldil46.map p)
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxSize 2048 in
theorem regular (r:Reference P k R) (a:Echo P k R X) (b:Echo P k R Y):
  Regular k (residual P R X Y) where
 approx t:=by
  have legalAux (F:Move→V.Aut) (h:Legal F):
    Legal (fun x=>X.d Y^2+R.d (F (strike x) R)^2-X.d (F (strike x) Y)^2):=by
   refine legal_fun fun I x p=>?_
   have f:=strike46.map p
   have v:=legal_auto V I
   have s:=((Obj.Iso.legal_toFun.map v).app v).app (h.map f)
   have a:=legal_auto X I
   have b:=legal_auto R I
   have d:=Pt.legal_d.map v
   exact (Scale.legal_sub.map ((Scale.legal_add.map (legal_auto (X.d Y^2) I)).app
    ((Scale.legal_pow 2).map ((d.app b).app (s.app b))))).app
    ((Scale.legal_pow 2).map ((d.app a).app (s.app (legal_auto Y I))))
  have f:Legal (fun x=>
    X.d Y^2+R.d (P (strike x) R)^2-X.d (P (strike x) Y)^2):=legalAux P r.legal
  have u (p:ScoreVec→topS.R) (vp:Legal p):Legal (fun i=>p (t i)):=by
   exact legal_fun fun _ _ a=>vp.map ((legal_ieval_const t).map a)
  have:Testable Heap:=by
   rw [testable_iff_card,Heap,hcard_hFin]
   change (Grow _ horizonH 1)
   exact selfB _
  obtain ⟨g,h⟩:=(u _ f).approxRes
  refine ⟨g,fun x _=> ?_⟩
  have h' :(peg topS.v (g x) (residual P R X Y (t x))):=by
   have w:=h x
   simp only [residual,lap,dsq,len,Scale.R.val_sub,Scale.R.val_add,Scale.R.val_pow] at w ⊢
   exact w
  exact down46 (Bnd.base (qB (by decide:490≤1260000)) (QS_cmp _).2) h'
 zero:=by
  have u:=r.steady.lap_zero r.steady
  have v:=a.steady.lap_zero b.steady
  rw [dsq_self] at u
  unfold residual
  have w:=AlmostEq.sub (AlmostEq.add (AlmostEq.refl (dsq X Y)) u) v
  rw [add_zero,sub_self] at w
  exact down46 out46 w
 perm t off x hx:=by
  unfold residual
  exact down46 out46 (AlmostEq.sub
   (AlmostEq.add (AlmostEq.refl _) (r.steady.lap_perm r.steady t off hx))
   (a.steady.lap_perm b.steady t off hx))
 size x hx:=by
  have t:=len_tri X R Y
  rw [len_symm R Y] at t
  let s:=P (strike x)
  have g:=len_gap X R (s Y) (s R)
  rw [len_aut] at g
  have f:(Grow (Q 466) (dsq R (s R)) (1+voice x)):=r.bound x hx
  change (Grow (Q 466) ((dsq X Y+dsq R (s R)-dsq X (s Y))^2) (1+voice x))
  exact sz46 (voice_nonneg _) (len_nonneg ..) t g (Grow.add a.near b.near) f
theorem residual_quad (r:Reference P k R) (a:Echo P k R X) (b:Echo P k R Y)
  {x y:ScoreVec} (hx:ScoreOK k outer x) (hy:ScoreOK k outer y)
  (d:Apart x y) (small:voice x+voice y≤outer):
  (plg outer (2*residual P R X Y x+residual P R X X y+residual P R Y Y y) (residual P R X Y (x+y)+residual P R X Y (x-y))):=by
 have minus:=r.apart _ _ hx hy.neg d.neg (by simpa using small)
 rw [←sub_eq_add_neg] at minus
 unfold residual
 rw [dsq_self,dsq_self]
 have ym:=down46 out46 (r.steady.lap_neg r.steady hy)
 have w:=AlmostEq.trans minus (AlmostEq.add (AlmostEq.refl _) ym)
 have q:=AlmostEq.add (r.apart x y hx hy d small) w
 refine step46 (AlmostLE.add (AlmostEq.le (AlmostEq.symm q))
  (cut46 out46 (a.steady.lap_quad b.steady hx hy d small))) ?_
 linarith only
theorem residual_self (a:Echo P k R X)
  {x:ScoreVec} (hx:ScoreOK k outer x):
  (plg outer 0 (residual P R X X x)):=by
 rw [residual,dsq_self];refine step46 (a.disp x hx) ?_;linarith only
theorem pair_test (r:Reference P k R) (a:Echo P k R X) (b:Echo P k R Y):
  PairTest k (residual P R (half X Y) (half X Y)) (residual P R X Y) where
 regA:=regular r (a.half b) (a.half b)
 regF:=regular r a b
 quadA _ _ h i d s:=by
  refine step46 (residual_quad r (a.half b) (a.half b) h i d s) ?_;linarith only
 quadF _ _ h i d s:=by
  refine step46 (AlmostLE.add (residual_quad r a b h i d s)
    (AlmostLE.add (residual_self a i) (residual_self b i))) ?_
  linarith only
 even x hx:=by
  have q:=dsq_quad X Y (P (strike x) X) (P (strike x) Y)
  rw [dsq_aut] at q
  have t:=dsq_disp_half X Y (P (strike x))
  have i:=a.steady.lap_neg b.steady hx
  have j:=r.steady.lap_neg r.steady hx
  have m:=a.disp x hx
  have n:=b.disp x hx
  unfold residual;rw [dsq_self]
  unfold lap at*
  have w:=AlmostEq.sub (down46 out46 j) (down46 out46 i)
  have v:=AlmostLE.add m n
  constructor
  · refine step46 (AlmostLE.add v (AlmostEq.le (AlmostEq.symm w))) ?_
    linarith only [q]
  · refine step46 (AlmostLE.add v (AlmostEq.le w)) ?_
    linarith only [t]
theorem lap_law (r:Reference P k R) (a:Echo P k R X) (b:Echo P k R Y)
  {x:ScoreVec} (h:ScoreOK k scoreBudget x):
  (peg scoreBudget (lap P X Y x) (dsq X Y+lap P R R x)):=by
 have t:=pair_tiny r.retirement (pair_test r a b) x h
 unfold residual at t
 apply AlmostEq.symm
 change Much scoreBudget (_-0) 1 at t
 rwa [sub_zero] at t
theorem cross (r:Reference P k R) (a:Echo P k R X) (b:Echo P k R Y)
  {x:ScoreVec} (h:ScoreOK k scoreBudget x) {s:Move}
  (g:Realizes s (wide (dil x))):
  (peg scoreBudget (dsq X (P s Y)) (dsq X Y+lap P R R x)):=by
 exact AlmostEq.trans (AlmostEq.symm (down46 small46 (a.steady.lap_of b.steady h g))) (lap_law r a b h)
theorem pure_sq (r:Reference P k R) (a:Echo P k R X)
  {x:ScoreVec} (h:ScoreOK k scoreBudget x) {s:Move}
  (g:Realizes s (wide (dil x))):
  (peg scoreBudget (dsq X (P s X)) (lap P R R x)):=by
 simpa using cross r a a h g
theorem tail_eq (r:Reference P k R) (a:Echo P k R X) (b:Echo P k R Y)
  {x:ScoreVec} (h:ScoreOK k scoreBudget x) {s:Move}
  (g:Realizes s (wide (dil x))) (u:topS.R):
  (peg scoreBudget ((X.tail (P s X) u).val) ((Y.tail (P s Y) u).val)):=by
 have c:=pure_sq r (a.half b) h g
 have w:=AlmostEq.sub (AlmostEq.add (pure_sq r a h g) (pure_sq r b h g)) (AlmostEq.add c c)
 rw [sub_self] at w
 have v:=AlmostEq.add w w
 rw [add_zero] at v
 intro ne
 have d:=Grow.mul ne ne
 rw [one_mul,←sq] at d
 change Much scoreBudget (_-0) 1 at v
 rw [sub_zero] at v
 exact v (Grow.trans d (bn (sq_nonneg _) (by linarith only [hinge_discrepancy X Y (P s) u])))
end OAI.NumberTheory.RankCircuits.Igneous.Sync
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.EC.Job
variable {E:Env} (J:Job E)
def normGate (c:ℕ) (y:Z) (x:Grid J.d):J.K:=
 J.gate c y x/J.gate c y 0
lemma normGate_unit {p} (hp:J.Test p) (v:FinEmb J.K p)
  (c) {y} (hy:pr y∈J.main) (x):
  ‖v (J.normGate c y x)‖ =1:=by
 rw [normGate,map_div₀,norm_div,
  (J.gate_stamp c hy x).unit hp v,(J.gate_stamp c hy 0).unit hp v,div_one]
variable {c:ℕ}
private def closeGrid (hc:c∣J.d) (x:Grid J.d):Grid (J.d/c):=
 ⟨c•x.val,mem_grid.mpr (by rw [←mul_smul,Nat.div_mul_cancel hc];exact x.prop)⟩
private lemma normGate_halo (hc:c∣J.d) {y} (hy:pr y∈J.main) (x):
  J.incl (J.normGate c y x)=
   E.T.halo (J.closeGrid hc x) (-J.b) (pr y):=by
 rw [J.halo_lamp (J.full.nsmul_mem (J.grid_full x) _)
  (by rw [map_nsmul];exact J.full.nsmul_mem (J.main_full hy) _)]
 rw [normGate,gate,gate]
 rw [show (0:Grid J.d).val=0 from rfl,smul_zero]
 rfl
lemma normGate_congr (hc:c∣J.d) {y z}
  (hy:pr y∈J.main) (h:pr y= pr z) (x):
  J.normGate c y x=J.normGate c z x:=
 J.incl.injective (by rw [normGate_halo J hc hy,normGate_halo J hc (h ▸ hy),h])
private lemma halo_ratio (hc:c∣J.d) (x:Grid J.d) (a t:Z)
   :
   E.T.halo (J.closeGrid hc x) (-J.b) (pr (a+t))/
    E.T.halo (J.closeGrid hc x) (-J.b) (pr t)=
   E.T.halo (J.closeGrid hc x) ((J.d/c)•pr t+ -J.b) (pr a):=by
 let y:=J.closeGrid hc x
 rw [←pr_up J.b,←map_neg,←map_nsmul,←map_add,
   E.T.halo_eq y.pr_up,E.T.halo_eq y.pr_up,E.T.halo_eq y.pr_up]
 unfold Theta.beam
 rw [smul_add,add_assoc,div_div_div_comm]
 rw [div_div_div_cancel_right₀,div_div_div_cancel_right₀]
 · simpa using J.b_buoy.ne
 · exact J.psi_guard_zero (by rw [y.pr_up];exact J.main.nsmul_mem (J.grid_main x) _)
open fwdDiff
lemma normGate_difference (hc:c∣J.d) {p} (hp:J.Test p) (v:FinEmb J.K p)
  {y t:Z} (hy:pr y∈J.main) (ht:pr t∈J.main)
  (h:E.rho (.fin (J.fin v)) (pr y)≤(p.val:ℝ)⁻¹)
  (x:Grid J.d) (m:ℕ) (i:ℤ):
  ‖v (Δ_[1] ^[m] (fun j:ℤ=>J.normGate c (j•y+t) x/J.normGate c t x) i)‖
    ≤(p.val:ℝ)⁻¹^m:=by
 let x' :=J.closeGrid hc x
 let b' :=(J.d/c)•pr t+ -J.b
 have hb:J.Buoy b' :=J.b_buoy.neg.add_left (J.main.nsmul_mem ht _)
 have hx:=hb.add_left (Q:=x'.val) (J.main.nsmul_mem (J.grid_main x) _)
 have he:(fun j:ℤ=>J.incl (J.normGate c (j•y+t) x/J.normGate c t x))
    = fun j=>E.T.halo x' b' (j•pr y):=by
  funext j
  rw [map_div₀,normGate_halo J hc _,normGate_halo J hc ht,halo_ratio,map_zsmul]
  rw [map_add,map_zsmul]
  exact J.main.add_mem (J.main.zsmul_mem hy _) ht
 rw [←fin_incl,←Pas.diff_iter_map,he]
 refine (E.halo_difference _ (E.slack_good _ hp.good) x'
  (hb.rho hp _) (hx.rho hp _) (h.trans_lt ?_) m i).trans
  (pow_le_pow_left₀ (E.rho_nonneg ..) h _)
 exact inv_lt_one_of_one_lt₀ (by exact_mod_cast p.prop.one_lt)
end OAI.NumberTheory.RankCircuits.EC.Job
end
end
-- Selected terms adapted from Yao Xu, cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
section
namespace OAI.NumberTheory.RankCircuits
open NSA Igneous Growth
instance:Testable (HFin pencilWidthN):=by
 rw [testable_iff_card,hcard_hFin]
 rw [pencilWidthN_cast]
 exact (selfB horizonH).down (ScaleSeq.Q_pos _).le
  ((selfB _).drop horizon_inf.1 (ScaleSeq.Q_below 1000000000)).le
end OAI.NumberTheory.RankCircuits
end
section
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming Much → pmg
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth
open Pas
variable {G g:Scale} {κC:HX.Sig G} {C:HX G κC} {V W U:C.Obj}
variable {S:NSA.Obj.{0}} [HIdx S]
structure Room (g:Scale) (V:C.Obj):Prop where
 small:g< G
 lower:(Grow g.v (1:(fixed ℝ)) V.dim)
 upper:g.Mod V.dim
set_option maxHeartbeats 850000 in
lemma Room.unit_eq (h:Room g V):V.volumeUnit=V.dim:=
 V.volumeUnit_eq (by
  have m:g.Mod V.dim.val⁻¹:=Grow.inv_bounded h.lower
  have n:=Scale.R.val_le.mpr V.dim_nonneg
  rw [Scale.R.val_zero] at n
  have p:0<V.dim.val:=lt_of_le_of_ne n (by
   intro j
   obtain ⟨k,l⟩:=h.lower
   rw [←j] at l
   simp at l
   exact one_pos.not_ge l)
  have k:=B35.down G.mod_one (inv_pos.mpr G.v_pos).le
   (inv_le_one_of_one_le₀ (one_le_two.trans G.two_le))
  conv_rhs=>rw [←Scale.res_val V.dim]
  apply (Scale.res_le_iff k V.dim.mod).mpr
  apply B35.le
  rw [inv_le_comm₀ G.v_pos p]
  exact (B35.far m (Scale.lt_def.mp h.small) G.v_pos).le)
lemma Room.mass (h:Room g V):V.unitView.mass=1:=
 V.mass_volView _ h.unit_eq
structure Venue (g:Scale) (b:Board S V):Prop extends Room g V where
 seats:Stacks (G.res g.v) b
lemma unit_bound (hg:g≤ G) {X:V.Flag} (hx:X.Fits g):
  ∃r,(Grow (G.res g.v) r 1)∧X.unitPt.box r:=by
 obtain ⟨r,m,b⟩:=hx
 exact ⟨G.res r,D37.grow hg (B35.resMod hg m),b.unitPt (m.mono hg)⟩
set_option maxHeartbeats 850000 in
lemma unit_leak (h:Room g V) {X Y:V.Flag} {f:V.End} (p:Hears g X f Y):
  (pmg (G.res g.v) (X.unitPt.leak f Y.unitPt) 1):=by
 rw [Pas.unit_leak,h.unit_eq]
 suffices E:OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (G.res g.v)
   (X.leak f Y/V.dim) 0 by
  change pmg _ (_-0) _ at E
  rwa [sub_zero] at E
 rw [C38.same h.small.le,Scale.R.val_zero,Scale.R.val_div,div_eq_mul_inv]
 change g.Tiny (_-0)
 rw [sub_zero]
 exact Scale.Tiny.mul_mod p (Grow.inv_bounded h.lower)
variable {b:Board S V}
lemma File.wrapped {X:V.Flag} (h:File g b X) (v:Venue g b):
   Wrapped (G.res g.v) b X.unitPt:=
 ⟨v.seats,unit_bound v.small.le h.fits,fun _ hm=>unit_leak v.toRoom (h.hears hm)⟩
lemma Book.packed {X} (h:Book g b X) (v:Venue g b):
   Packed (G.res g.v) b (fun r=>(X r).unitPt):=
 have:Legal X:=h.reg
 ⟨v.seats,legal_fun fun J _ a=>(Flag.legal_unitPt.map (legal_auto V J)).app (h.reg.map a),fun d=>unit_bound v.small.le (h.fits d),
   fun _ _ _ hm hf=>unit_leak v.toRoom (h.hears hm hf)⟩
lemma Book.parcel {X} (h:Book g b X) (v:Venue g b):
   Parcel (G.res g.v) b (X (iid S)).unitPt (fun i=>(X (iconst S i)).unitPt):=
 ⟨_,h.packed v,rfl,rfl⟩
end OAI.NumberTheory.RankCircuits.Collision
end
end
section
namespace OAI.NumberTheory.RankCircuits.EC.Model.Good
theorem hasse_cos {E:Model} {p:Nat.Primes} (h:E.Good p):
   2*Real.sqrt p.val*Real.cos (E.θ p)=E.tr p:=by
 have pos:0<2*Real.sqrt p.val:=
   mul_pos (by norm_num) (Real.sqrt_pos.mpr (by exact_mod_cast p.prop.pos))
 have sq:(E.tr p:ℝ)^2≤(2*Real.sqrt p.val)^2:=by
   rw [mul_pow,Real.sq_sqrt (by positivity),show (2:ℝ)^2=4 by norm_num]
   exact_mod_cast h.hasse
 have ab: |(E.tr p:ℝ)| ≤2*Real.sqrt p.val:=
   (sq_le_sq.mp sq).trans (abs_of_pos pos).le
 rw [θ,Real.cos_arccos,mul_div_cancel₀ _ pos.ne']
 · rw [le_div_iff₀ pos,neg_one_mul];exact (abs_le.mp ab).1
 · rw [div_le_one pos];exact (abs_le.mp ab).2
end OAI.NumberTheory.RankCircuits.EC.Model.Good
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.EC
open Curve Polynomial
namespace Model.Good
variable {E:Model} {p:Nat.Primes} (h:E.Good p)
lemma frob_surjective:Function.Surjective h.frob:=by
 intro P
 apply (h.fiber.mem_range ..).mpr
 exact ⟨IsAlgClosed.exists_pow_nat_eq _ p.prop.pos,
  IsAlgClosed.exists_pow_nat_eq _ p.prop.pos⟩
lemma lift_frob {P x s} (l:h.fiber.Lift P x s):
   h.fiber.Lift (h.frob P) (x^p.val) (s^p.val):=by
 rcases eq_or_ne P 0 with rfl|hp
 · have z:=l.zero.mpr rfl
   rw [z,map_zero,zero_pow p.prop.ne_zero]
   exact Lift.inf (pow_ne_zero _ (l.nz z))
 rw [l.x hp,mul_pow,←frob_x]
 exact Lift.rat ((h.frob_zero _).not.mpr hp) (pow_ne_zero _ (l.zero.not.mpr hp))
lemma represents_fixed {f A B d} (r:h.fiber.Represents f A B d)
  (comm: ∀P,f (h.frob P)=h.frob (f P)):
  A.map (frobenius _ p.val)=A∧B.map (frobenius _ p.val)=B:=by
 let F:=frobenius (RF p) p.val
 refine Represents.unique (d:=d) ⟨by simpa using r.num.map F,
  by simpa using r.den.map F,?_⟩ r
 intro P hp
 obtain ⟨Q,rfl⟩:=h.frob_surjective P
 have x:h.fiber.x (h.frob Q)= F (h.fiber.x Q):=h.frob_x Q
 rw [comm,x,eval_map_apply F,eval_map_apply F]
 exact h.lift_frob (r.eval ((h.frob_zero Q).not.mp hp))
lemma integral_poly {A:(RF p)[X]} (e:A.map (frobenius _ p.val)=A):
  ∃L:ℤ[X],L.map (Int.castRingHom _)=A∧L.natDegree=A.natDegree:=by
 apply exists_natDegree_eq_of_mem_lifts
 rw [lifts_iff_coeff_lifts]
 intro n
 obtain ⟨c,hc⟩:=RF.pow_fixed.mp
  ((coeff_map (frobenius _ p.val) n).symm.trans (congr_arg (fun f:(RF p)[X]=>f.coeff n) e))
 obtain ⟨z,rfl⟩:=ZMod.intCast_surjective c
 rw [map_intCast] at hc
 exact ⟨z,hc⟩
theorem rep_int (r m:ℤ):
  let d:=(r^2+E.tr p*r*m+p.val*m^2).toNat
  ∃A B:ℤ[X],A.natDegree≤d∧B.natDegree≤d∧
   h.fiber.Represents (fun P=>r•P+m•h.frob P)
    (A.map (Int.castRingHom _)) (B.map (Int.castRingHom _)) d:=by
 obtain ⟨-,A,B,d,e,q⟩:=h.degree r m
 obtain ⟨a,b⟩:=h.represents_fixed q (by simp)
 obtain ⟨L,hl,dl⟩:=integral_poly a
 obtain ⟨M,hm,dm⟩:=integral_poly b
 rw [e,Int.toNat_natCast]
 exact ⟨L,M,dl.trans_le q.num.le,dm.trans_le q.den.le,by rwa [hl,hm]⟩
end Model.Good
lemma Red.eval {p:Nat.Primes} {e:ℂ ≃+* Cp p} {x y} (h:Red e x y) (A:ℤ[X]):
  Red e ((A.map (Int.castRingHom _)).eval x) ((A.map (Int.castRingHom _)).eval y):=by
 induction A using Polynomial.induction_on' with
 | add A B i j=>simpa using i.add j
 | monomial n z=>
  simpa using (Red.int e z).mul (h.pow n)
end OAI.NumberTheory.RankCircuits.EC
end
end
section
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
noncomputable section
namespace OAI.NumberTheory.RankCircuits.MW
open NSA Growth HX HX.Obj Square Square.Curve
open scoped Square.CastFees
namespace Stage
open Tariff
open scoped Bounds
variable {z:Station} (S:Stage z)
variable [PlaceAPI]
variable [SQ.Passage]
set_option synthInstance.maxSize 2048 in
abbrev sv (a:z.k.K):S.V.End:=z.ver S.s (z.scalar a)
theorem sv_mul {a b} (pa:S.Lite a) (pb:S.Lite b):
  S.sv (a*b)=(S.sv a).comp (S.sv b):=by
 unfold sv
 rw [z.scalar_mul,z.ver_mul S.live pa.cheap pb.cheap]
theorem sv_zero:S.sv 0=0:=by rw [sv,z.scalar_zero,z.ver_zero S.live]
theorem sv_one:S.sv 1=Hom.id _:=by rw [sv,z.scalar_one,z.ver_one S.live]
open NSA.Pin21
private theorem one46 (k:NF):(1:k.K)≠0:=by
 refine (ask (ad start k) _).use ?_
 rintro ⟨_,K⟩;exact one_ne_zero
private theorem mul46 {k:NF} (a:k.K) (n:a≠0):a*a⁻¹=1:=by
 revert n
 refine (ask (ad (ad start k) a) _).use ?_
 rintro ⟨⟨_,K⟩,a⟩ n;exact mul_inv_cancel₀ n
open scoped Classical in
def scalarIso (a:z.k.K):S.V.Aut:=
 if h:a≠0∧z.price (z.scalar a)≤z.u.v then
  ⟨S.sv a,z.ver_scalar_bijective S.live (((B35.selfMod z.u).mono z.gaps_d.1.le).of_between (z.price_nonneg _) h.2) h.1⟩
 else 1
set_option maxHeartbeats 850000 in
private theorem sc46 (z:Station):Legal z.scalar:=by
 refine legal_fun fun I _ h=>?_
 unfold Params.scalar
 apply plot_read
 repeat' first | assumption | exact legal_auto _ _ | apply plot_push
set_option maxHeartbeats 850000 in
private theorem pr46 (z:Station):Legal z.price:=by
 refine legal_fun fun I _ h=>?_
 unfold Params.price NF.price
 refine Lift.plot_map₂ (fun a b:ℝ=>a/b) ?_ (legal_auto _ I)
 apply plot_read
 repeat' first | assumption | exact legal_auto _ _ | apply plot_push
set_option maxHeartbeats 1200000 in
theorem legal_scalarIso:Legal S.scalarIso:=by
 refine legal_fun fun I _ h=>?_
 have m:=(sc46 z).map h
 have q:=legal_not.map (((legal_internal_eq.map (legal_auto z.k.K I)).app h).app (legal_auto (0:z.k.K) I))
 have p:=legal_truth.map (Lift.plot_map₂ (fun a b:ℝ=>a≤b) ((pr46 z).map m) (legal_auto z.u.v I))
 classical
 unfold scalarIso
 refine plot_dite ((legal_and.map q).app p) (plot_fun fun J u _ _=>?_)
  (plot_fun fun J u _ _=>legal_auto (1:S.V.Aut) J)
 exact ((z.legal_ver.map (legal_auto S.s J)).app (m.reindex u))
theorem scalarIso_hom {a} (pa:S.Lite a) (n:a≠0):(S.scalarIso a).hom= S.sv a:=by
 rw [scalarIso,dite_eq_left ⟨n,(B35.far pa.price (Scale.lt_def.mp S.scales.2.2.1) z.u.v_pos).le⟩]
set_option maxHeartbeats 950000 in
set_option synthInstance.maxSize 2048 in
theorem scalarIso_inv {a} (pa:S.Lite a) (n:a≠0):
  (S.scalarIso a).symm.hom= S.sv (a⁻¹):=by
 have e:(S.scalarIso a).hom.comp (S.sv (a⁻¹))=Hom.id _:=by
  rw [S.scalarIso_hom pa n,←S.sv_mul pa pa.inv,
   mul46 a n,S.sv_one]
 apply Hom.ext;intro x
 apply (S.scalarIso a).apply_inj.mp
 rw [Iso.apply_symm_apply,←Hom.comp_apply,e,Hom.id_apply]
theorem scalarIso_one:S.scalarIso 1= Iso.refl _:=
 Iso.hom_injective <| (S.scalarIso_hom S.lite_one (one46 _)).trans S.sv_one
open scoped Classical in
def pivot {k:NF} (D:Tariff k):k.K:=
 if D=arch D.deg then 1
 else (Prog.read _ (fun ρ=>Square.StationField.K ρ.1.2) (fun ρ=>Classical.epsilon (fun a=>(a≠0)∧(Divisor.Cost (((Divisor.arch (Divisor.deg ρ.2))- ρ.2)+(Divisor.arch (adelicCost (Square.StationField.K ρ.1.2)))) a))) (Prog.push _ (fun ρ=>Divisor (Square.StationField.K ρ.2)) _ (Prog.push Unit (fun ρ=>Square.StationField) _ Prog.empty k) D) (Square.NF.K k) (doneClose _ _ (fun j2=>dischargeFixed _ _ _ k _ (rep_std _ Square.StationField) (fun y3 h4=>discharge _ _ _ D _ (rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h4)) (fun r5 y6 h7=>doneBase _ _ (Prog.fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (Rep.reidx h4 r5)) h7) (rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (Rep.reidx h4 r5)))))))))
set_option maxHeartbeats 950000 in
set_option synthInstance.maxSize 2048 in
theorem pivot_spec (D:Tariff z.k):
  pivot D≠0∧(arch D.deg-D+arch (hurdle z.k)).Cost (pivot D):=by
 rw [pivot]
 split
 next eq=>
  rw [←eq,sub_self,zero_add]
  exact ⟨one46 _,cost_one.mono (arch_nn (hurdle_bounds z).1)⟩
 refine (ask (ad (ad start z.k) D) _).use ?_
 rintro ⟨⟨_,K⟩,D⟩
 exact Classical.epsilon_spec (Divisor.small _ (by simp))
theorem pivot_lite {D} (d:S.Modest D):S.Lite (pivot D):=
 (((Modest.arch d.amount).sub d).add S.spare_hurdle.modest).lite (pivot_spec D).2
set_option maxHeartbeats 950000 in
set_option synthInstance.maxSize 2048 in
theorem pivot_back (D:Tariff z.k):
   ∃R,S.Spare R∧(D-arch D.deg+R).Cost (pivot D)⁻¹:=by
 let T:=arch D.deg-D+arch (hurdle z.k)
 refine ⟨T-prin (pivot D),⟨sub_nonneg.mpr ((pivot_spec D).2.prin_le (pivot_spec D).1),?_⟩,?_⟩
 · simpa [T,amount] using S.hurdle_tiny
 · refine (cost_prin _).mono ?_
   have e:D-arch D.deg+(T-prin (pivot D))=
    -prin (pivot D)+arch (hurdle z.k):=by dsimp [T];abel
   rw [e,prin_inv]
   exact le_add_of_nonneg_right S.spare_hurdle.nn
def adel (D:Tariff z.k):S.D.Label S.V:=
 ⟨_,S.k.body S.s (S.band D),S.scalarIso (pivot D)⟩
private theorem ld46 (k:NF):Legal (@Tariff.deg k):=by
 refine legal_fun fun I _ h=>?_
 unfold Tariff.deg
 apply plot_read
 repeat' first | assumption | exact legal_auto _ _ | apply plot_push
private theorem la46 (k:NF):Legal (@Tariff.arch k):=by
 refine legal_fun fun I _ h=>?_
 unfold Tariff.arch
 apply plot_read
 repeat' first | assumption | exact legal_auto _ _ | apply plot_push
set_option maxHeartbeats 900000 in
private theorem lp46 (k:NF):Legal (@pivot k):=by
 refine legal_fun fun I _ h=>?_
 classical
 unfold pivot
 refine plot_ite (((legal_internal_eq.map (legal_auto (tariffSpace k) I)).app h).app
  ((la46 k).map ((ld46 k).map h))) (legal_auto 1 I) ?_
 apply plot_read
 repeat' first | assumption | exact legal_auto _ _ | apply plot_push
set_option maxHeartbeats 900000 in
theorem legal_adel:Legal S.adel:=by
 refine legal_fun fun J _ u=>?_
 have w:=Lift.plot_map₂ (fun a b:ℝ=>a/b) ((ld46 z.k).map u) (legal_auto (z.n:Hy ℝ) J)
 exact ⟨(S.k.body S.s 0).legal_hot.plot,((S.k.legal_body.map (legal_auto S.s J)).app w),
  S.legal_scalarIso.map ((lp46 z.k).map u)⟩
theorem adel_arch (t):S.adel (arch t)= S.arc (t/z.n):=by
 simp [adel,arc,band,pivot,S.scalarIso_one]
theorem adel_zero:S.adel 0= S.base:=by simpa using S.adel_arch 0
open Desk
set_option maxHeartbeats 950000 in
set_option synthInstance.maxSize 2048 in
theorem reframe (D:Tariff z.k):
  (S.adel D).Flow (S.arc (S.band D)) (S.scalarIso (pivot D)):=
 Label.structural _ (S.adel D).a.arrow_id (by simp [adel,arc])
set_option maxHeartbeats 950000 in
set_option synthInstance.maxSize 2048 in
theorem unframe (D:Tariff z.k):
  (S.arc (S.band D)).Flow (S.adel D) (S.scalarIso (pivot D)).symm:=
 Label.structural _ (S.adel D).a.arrow_id (by simp [adel,arc])
variable {D E R:Tariff z.k}
set_option maxHeartbeats 950000 in
set_option synthInstance.maxSize 2048 in
theorem adel_flow (d:S.Modest D) (e:S.Modest E) (r:S.Spare R)
  {M} (h:Ship (E-D+R) M):
  (S.adel D).Flow (S.adel E) (z.ver S.s M):=by
 let P:=(pivot E)•M
 let Q:=(pivot D)⁻¹•P
 have mc:=((e.sub d).add r.modest).cheap h
 have ps:Ship (arch E.deg-D+(R+arch (hurdle z.k))) P:=
  (h.smul (pivot_spec E).2).mono (by apply le_of_eq;abel)
 have pc:=(((Modest.arch e.amount).sub d).add
  (r.add S.spare_hurdle).modest).cheap ps
 obtain ⟨T,t,w⟩:=S.pivot_back D
 have qs:Ship (arch (E.deg-D.deg)+(R+arch (hurdle z.k)+T)) Q:=
  (ps.smul w).mono (by rw [arch_sub];apply le_of_eq;abel)
 have s:=(r.add S.spare_hurdle).add t
 have qc:=((Modest.arch (by simpa [amount] using (e.sub d).amount)).add s.modest).cheap qs
 have f:(S.arc (S.band D)).Flow (S.arc (S.band E)) (z.ver S.s Q):=by
  refine arc_ship (d.band.mono S.f_le) (e.band.mono S.f_le) ?_ qc s qs
  rw [band,band,sub_div,add_sub_cancel,sub_self,mul_zero];exact AlmostLE.of_le le_rfl
 have q:z.ver S.s Q=(S.scalarIso (pivot E)).hom.comp
    ((z.ver S.s M).comp (S.scalarIso (pivot D)).symm.hom):=by
  have ec:=(S.pivot_lite e).cheap
  have dc:=(S.pivot_lite d).inv.cheap
  rw [S.scalarIso_hom (S.pivot_lite e) (pivot_spec E).1,
     S.scalarIso_inv (S.pivot_lite d) (pivot_spec D).1]
  dsimp [Q,P]
  rw [←z.matrix_mul_scalar,z.ver_mul S.live pc dc,z.ver_smul S.live ec mc]
  apply Hom.ext;intro x;simp [sv]
 rw [q] at f
 have w:=(S.unframe E).comp (f.comp (S.reframe D))
 apply (congrArg ((S.adel D).Flow (S.adel E)) ?_).mp w
 apply Hom.ext;intro x;simp
theorem scalar_flow (d:S.Modest D) (e:S.Modest E) (r:S.Spare R)
  {a} (h:(E-D+R).Cost a):
  (S.adel D).Flow (S.adel E) (S.sv a):=
 S.adel_flow d e r (Ship.scalar h)
theorem relax_flow (d:S.Modest D) (e:S.Modest E) (r:S.Spare R) (h:D≤E+R):
  (S.adel D).Flow (S.adel E) (Hom.id _):=by
 rw [←S.sv_one]
 exact S.scalar_flow d e r
  (cost_one.mono (by rw [sub_add_eq_add_sub];exact sub_nonneg.mpr h))
theorem inc_flow (d:S.Modest D) (e:S.Modest E) (h:D≤E):
  (S.adel D).Flow (S.adel E) (Hom.id _):=
 S.relax_flow d e S.spare_zero (by rwa [add_zero])
end Stage
end OAI.NumberTheory.RankCircuits.MW
end
end
section
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostEq → peg
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Igneous.Sync
open Arena NSA Growth
def Passage (k:(fixed ℕ)) (s t:Move) (x:ScoreVec):Prop:=
 ScoreOK k scoreBudget x∧
 ∃u v:HGL Marker ℝ,
  Turn u∧FixedOff (pool k) u∧Turn v∧FixedOff (pool k) v∧
  Realizes (s⁻¹*t) (wide (u*dil x*v))
variable {k:(fixed ℕ)} {s t:Move} {x:ScoreVec}
theorem passage_dil (h:ScoreOK k scoreBudget x)
   (r:Realizes (s⁻¹*t) (wide (dil x))):Passage k s t x:=
 ⟨h,1,1,turn_one,fixedOff_one _,turn_one,fixedOff_one _,by simpa using r⟩
theorem Passage.reverse (p:Passage k s t x):Passage k t s (-x):=by
 obtain ⟨ok,u,v,a,b,c,d,e⟩:=p
 exact ⟨ok.neg,v⁻¹,u⁻¹,c.inv,d.inv,a.inv,b.inv,by
  simpa only [←wide_inv,dil_neg,mul_inv_rev,inv_inv,mul_assoc] using e.inv⟩
theorem passage_strike (h:ScoreOK k scoreBudget x):Passage k 1 (strike x) x:=
 passage_dil h (by simpa using strike_realizes h)
theorem realizes_follow_turn {u:HGL Marker ℝ} (a:Turn u):
  Realizes (follow u) (wide u):=
 realizes_follow a.det (a.mild (by
  rw [card_marker]
  exact Bnd.power (atG46 (by decide:500≤1000000)) 1000))
variable {A:Arena topS} {V:A.Obj} {P:Play V} {R X Y:V.Pt}
theorem Passage.align (P:Play V) (p:Passage k s t x):
   ∃w:V.Aut,∀X,Steady P k X→
    gS.Tiny (len (w X) (P s X))∧
    gS.Tiny (len (w (P (strike x) X)) (P t X)):=by
 obtain ⟨ok,u,v,a,b,c,d,e⟩:=p
 have ru:=realizes_follow_turn a
 have rv:=realizes_follow_turn c
 let w:=P s*P (follow u)
 refine ⟨w,fun X h=>⟨?_,?_⟩⟩
 · unfold w;rw [Obj.Iso.mul_apply,len_aut,len_symm]
   exact h.turn ru a b
 · have r:=(ru.mul (strike_realizes ok)).mul rv
   rw [←wide_mul,←wide_mul] at r
   have z:=h.orbit r e
   rw [←len_aut _ _ (P s),map_mul,map_mul,map_mul,map_inv] at z
   simp only [Obj.Iso.mul_apply,Obj.Iso.apply_inv_apply] at z
   change gS.Tiny (len (w (P (strike x) (P (follow v) X))) (P t X)) at z
   have g:=len_tri (w (P (strike x) X)) (w (P (strike x) (P (follow v) X))) (P t X)
   rw [len_aut,len_aut] at g
   exact Grow.trans_much (bn (len_nonneg ..) g) (Much.add (h.turn rv c d) z)
theorem passage_cross (r:Reference P k R)
  (a:Echo P k R X) (b:Echo P k R Y) (p:Passage k s t x):
  (peg scoreBudget (dsq (P s X) (P t Y)) (dsq X Y+lap P R R x)):=by
 obtain ⟨w,e⟩:=p.align P
 have q:=dsq_close (e X a.steady).1 (e Y b.steady).2
  (by rw [len_aut];exact a.steady.dist_mod b.steady _)
 rw [dsq_aut] at q
 change (peg gS.v (lap P X Y x) _) at q
 exact AlmostEq.trans (AlmostEq.symm (down46 small46 q)) (lap_law r a b p.1)
theorem passage_tail (r:Reference P k R)
  (a:Echo P k R X) (p:Passage k s t x) (u:topS.R):
  (peg scoreBudget (((P s X).tail (P t X) u).val) ((R.tail (P (strike x) R) u).val)):=by
 obtain ⟨w,e⟩:=p.align P
 have v:=e X a.steady
 have q: |((w X).tail (w (P (strike x) X)) u).val-((P s X).tail (P t X) u).val| ≤
   len (w X) (P s X)+len (w (P (strike x) X)) (P t X):=by
  unfold len;exact_mod_cast Pt.abs_tail_sub ..
 rw [w.embeds.tail] at q
 have f:=Grow.trans_much (Grow.of_abs_le (q.trans (le_abs_self _))) (Much.add v.1 v.2)
 exact AlmostEq.trans (AlmostEq.symm (down46 small46 f)) (tail_eq r a r.echo p.1 (strike_realizes p.1) u)
end OAI.NumberTheory.RankCircuits.Igneous.Sync
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Pas
open NSA Growth ScaleSeq HX HX.Obj Arena
variable {G g:Scale} {κC:HX.Sig G} {C:HX G κC} {V:C.Obj}
abbrev bite (X Y:V.Flag):=X.ntail Y 0
lemma bite_smul (a:V.Aut) (X Y:V.Flag):
  bite (a•X) (a•Y)=bite X Y:=by
 rw [bite,Flag.ntail,unit_smul,unit_smul,(V.unitView.act a).tail]
variable {X Y Z W:V.Flag} {z:G.R}
lemma bite_self (X:V.Flag):bite X X=0:=by
 have e:=X.unitPt.tail_le_d X.unitPt;rw [Pt.d_self] at e
 exact le_antisymm e (Pt.tail_nonneg ..)
lemma nd_bite (X Y:V.Flag):
  X.nd Y^2=bite X Y^2+bite Y X^2:=by
 simp only [bite,Flag.nd_sq_chord,Flag.ntail_sq_pond,Flag.chordSq,add_div]
lemma bite_triangle (X Y Z:V.Flag):
  bite X Z≤bite X Y+bite Y Z:=by
 simpa only [add_zero] using X.unitPt.tail_triangle Y.unitPt Z.unitPt 0 0
private lemma bite_slide (h:Mist z X Z) (k:Mist z Y W):
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (z) (bite X Y) (bite Z W):=by
 apply Grow.trans_much _ (Much.add h k.symm)
 apply Grow.of_abs_le
 rw [abs_of_nonneg (le_max_right ..)]
 apply le_trans _ (le_abs_self _)
 refine max_le ?_ (add_nonneg (Pt.d_nonneg ..) (Pt.d_nonneg ..))
 have a:bite X Z≤X.nd Z:=X.unitPt.tail_le_d Z.unitPt
 have b:bite W Y≤W.nd Y:=W.unitPt.tail_le_d Y.unitPt
 linarith only [a,b,bite_triangle X Z Y,bite_triangle Z W Y]
lemma mist_bite (h:Mist z X Z) (k:Mist z Y W):
 OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (z) (bite X Y) (bite Z W):=AlmostLE.antisymm (bite_slide h k) (bite_slide h.symm k.symm)
lemma of_square {a b k:G.R} (pb:0≤b) (h:OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (k) (a^2) (b^2)):OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (k) (a) (b):=by
 have l:(max (a-b) 0)^2≤ max (a^2-b^2) 0:=by
  rcases le_total 0 (a-b) with e|e
  · rw [max_eq_left e]
    apply le_trans _ (le_max_left ..)
    nlinarith only [mul_nonneg pb e]
  rw [max_eq_right e,zero_pow (by decide:2≠0)]
  exact le_max_right ..
 intro f
 apply h
 have y:=Grow.pow f 2
 rw [one_pow] at y
 apply Grow.trans y
 apply Grow.of_abs_le
 rw [abs_of_nonneg (sq_nonneg _)]
 exact l.trans (le_abs_self _)
set_option maxHeartbeats 1100000 in
private lemma owe_to_bite (hx:Loft X) (hy:Loft Y) {r:G.R} (hr:OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much ((G.res (Q 1000000))) (r) (1))
  (h: ∀t,t≤0→X.nowe Y t≤Z.nowe W t+r):
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (2) (bite X Y) (bite Z W):=by
 have u:G.Mod (Q 1000000):=Scale.Mod.mono (G:=QS 1000000) (QS_cmp _).2 hx.le
 have q:Grow (Q 1000000) (Q 1200) 1:=Grow.base_of_le ((abs_of_pos (Q_pos _)).le.trans ((Q_strictMono.monotone (by decide:1200≤1000000)).trans (le_abs_self _)))
 have m:G.Mod (Q 1200):=Grow.change q u
 have b:0≤(G.res (Q 1200)):=by
  rw [←Scale.res_zero (G:=G)]
  exact (Scale.res_le_iff G.mod_zero m).mpr (AlmostLE.of_le (Q_pos _).le)
 have c:Grow (G.res (Q 1000000)) (G.res (Q 1200)) 1:=
  ((Foam.Matches.of_res G _ m).iff_grow (Foam.Matches.one G)
   (Foam.Matches.of_res G _ u) (fun p=>p (Grow.refl _))).mpr q
 have p (A B:V.Flag):Legal (fun t=>A.unitPt.tail B.unitPt t^2):=by
  refine legal_fun fun J _ v=>(Scale.legal_pow 2).map ?_
  exact ((((Arena.Pt.legal_tail.map (legal_auto V.unitView J)).app (legal_auto A.unitPt J)).app
   (legal_auto B.unitPt J)).app v)
 have hb:X.unitPt.tail Y.unitPt (-2*(G.res (Q 1200)))=0:=
  (hx.box.unitPt m).tail_zero (hy.box.unitPt m) (by nlinarith)
 unfold Flag.nowe at h
 have d:=Scale.mean_value_sq (show-2*(G.res (Q 1200))≤0 by nlinarith)
  (fun t=>X.unitPt.tail Y.unitPt t^2-Z.unitPt.tail W.unitPt t^2-2*r*t)
  (legal_fun fun I _ v=>(Scale.legal_sub.map ((Scale.legal_sub.map ((p X Y).map v)).app
   ((p Z W).map v))).app ((Scale.legal_mul.map (legal_auto (2*r) I)).app v)) V.unitView.mass (by
   intro a b _ ab ub
   linarith only [mul_le_mul_of_nonneg_left (h a (ab.trans ub)) (sub_nonneg.mpr ab),
    X.unitPt.tail_sq_upper Y.unitPt a b,Z.unitPt.tail_sq_lower W.unitPt a b])
 rw [hb] at d
 have sq:OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (2) (bite X Y^2) (bite Z W^2):=by
  have z:=Much.mul_bounded hr ((c.add c).add (c.add c))
  apply Grow.trans_much _ (show Much (2:G.R) (r*(G.res (Q 1200)+G.res (Q 1200)+(G.res (Q 1200)+G.res (Q 1200)))) 1 from fun e=>z (Grow.weaken e))
  apply Grow.of_abs_le
  rw [abs_of_nonneg (le_max_right ..)]
  refine max_le ?_ (abs_nonneg _)
  apply le_trans _ (le_abs_self _)
  unfold bite Flag.ntail
  linarith only [d,sq_nonneg (Z.unitPt.tail W.unitPt (-2*G.res (Q 1200)))]
 exact of_square (Pt.tail_nonneg ..) sq
private def fee (Y:V.Flag) (f:V.End) (t:G.R):=
 Y.unitPt.leak f (Y.unitPt.shift (-t))
private lemma fee_owe (Y:V.Flag) (f:V.Aut) (t):
  fee Y f.hom t=(f•Y).nowe Y t:=by
 rw [fee,Arena.Obj.leak_eq_owe (V:=V.unitView) (W:=V.unitView) f rfl,
  Pt.owe_shift_right,zero_sub,neg_neg,Flag.nowe,unit_smul,Arena.Obj.act_eq]
private lemma fee_zero (Y:V.Flag) (f):
 fee Y f 0=Y.unitPt.leak f Y.unitPt:=by simp [fee]
private lemma fee_small (Y:V.Flag) (f:V.Aut) {t} (ht:t≤0):
  fee Y f.hom t≤ fee Y f.hom 0:=by
 rw [fee_owe,fee_owe]
 exact Pt.owe_mono _ _ _ _ le_rfl le_rfl ht
private lemma fee_left (Y:V.Flag) (f g:V.End) (t):
  fee Y (f*g) t≤ fee Y g t+fee Y f 0:=by
 rw [fee_zero,←Pt.leak_shift _ _ _ (-t)]
 exact Pt.leak_comp Y.unitPt g (Y.unitPt.shift (-t)) f (Y.unitPt.shift (-t))
private lemma fee_right (Y:V.Flag) (f g:V.End) (t):
  fee Y (f*g) t≤ fee Y g 0+fee Y f t:=by
 rw [fee_zero];exact Pt.leak_comp Y.unitPt g Y.unitPt f (Y.unitPt.shift (-t))
private lemma fee_sum (Y:V.Flag) (f g) (t):
 fee Y (f+g) t≤ fee Y f t+fee Y g t:=Pt.leak_add ..
private lemma fee_sub (Y:V.Flag) (f g) (t):
  fee Y (f-g) t≤ fee Y f t+fee Y g t:=by
 rw [sub_eq_add_neg,←(show fee Y (-g) t= fee Y g t from Pt.leak_neg ..)]
 exact fee_sum ..
lemma bite_factor (hy:Loft Y) {a f g h j:V.Aut} {b c:V.End}
  (ha:Bye Y a.hom) (hg:Bye Y g.hom) (hj:Bye Y j.hom)
  (hb:Bye Y b) (hc:Bye Y c)
  (eq:a.hom*(f.hom-g.hom)=b*(h.hom-j.hom)*c):
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (2) (bite (f•Y) Y) (bite (h•Y) Y):=by
 have cmp:OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (2) (bite ((a*f)•Y) Y) (bite (h•Y) Y):=by
  apply owe_to_bite (hy.move _) hy
    (r:=fee Y a.hom 0+fee Y g.hom 0+fee Y j.hom 0+fee Y b 0+fee Y c 0)
  · unfold Bye at*
    simp only [fee_zero]
    exact Much.add (Much.add (Much.add (Much.add ha hg) hj) hb) hc
  intro t ht
  rw [←fee_owe,←fee_owe,Iso.hom_mul,←sub_add_cancel f.hom g.hom,
    mul_add,eq]
  apply le_trans (fee_sum ..)
  linarith only [fee_left Y a.hom g.hom t,fee_small Y g ht,
    fee_right Y (b*(h.hom-j.hom)) c t,
    fee_left Y b (h.hom-j.hom) t,fee_sub Y h.hom j.hom t,
    fee_small Y j ht]
 rw [←bite_smul a,←mul_smul]
 exact AlmostLE.trans (AlmostEq.le (mist_bite (.refl _) ((ha.mist hy).mono (by
  simpa only [one_add_one_eq_two] using
    Grow.add (g:=G.res (Q 1000000)) (Grow.refl (1:G.R)) (Grow.refl 1))))) cmp
end OAI.NumberTheory.RankCircuits.Pas
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Pas
open EC
open Igneous.Freeze.Keys (Pad pad)
variable {E:Env} (J:Job E) {p:Nat.Primes}
def inflect (y:Labels E) (x:ℤ) (t:Pad J):Labels E:=
 fun i=>x•y i+(t i).up
lemma InKey.inflect {J} {y} (hy:InKey (E:=E) J y) (x t):
  InKey J (inflect J y x t):=by
 intro i;rw [Pas.inflect,map_add,map_zsmul,(t i).pr_up]
 exact (E.level _).add_mem ((E.level _).zsmul_mem (hy i) _) (E.grid_level _ (t i).prop)
lemma InKey.main {J} {y} (hy:InKey (E:=E) J y) (i):pr (y i)∈J.main:=
 E.level_mono J.d_dvd (hy i)
def cameo (c:ℕ) (y:Labels E) (x:ℤ) (t:Pad J)
  (r:Igneous.Freeze.Keys.Board J):J.K:=
 ∏i,J.normGate c (inflect J y x t i) (pad J r i)
lemma cameo_eq (c:ℕ) (y:Labels E) (x:ℤ) (t:Pad J) (r):
  cameo J c y x t r=
   Igneous.Freeze.Keys.mark J c (inflect J y x t) r/
   Igneous.Freeze.Keys.mark J c (inflect J y x t) 0:=
 Finset.prod_div_distrib ..
lemma cameo_unit (c:ℕ) {y} (hy:InKey J y) (hp:J.Test p)
  (x:ℤ) (t:Pad J) (w:FinEmb J.K p) (r):
  ‖w (cameo J c y x t r)‖ =1:=by
 rw [cameo,map_prod,norm_prod]
 exact Finset.prod_eq_one (fun i _=>J.normGate_unit hp w _ ((hy.inflect x t).main i) _)
def song (c:ℕ) (y:Labels E) (w:FinEmb J.K p) (t:Pad J) (x:ℤ)
  (r:Igneous.Freeze.Keys.Board J):J.K:=
 cameo J c y (countD E p*x) (t+x•correction J y w) r/
  cameo J c y 0 t r
variable {J} {c:ℕ} {y:Labels E}
lemma song_unit (hy:InKey J y) (hp:J.Test p) (w:FinEmb J.K p) (t x r):
  ‖w (song J c y w t x r)‖ =1:=by
 rw [song,map_div₀,norm_div,cameo_unit J c hy hp,cameo_unit J c hy hp,div_one]
lemma song_ratio (hc:c∣J.d) (hy:InKey J y) (w:FinEmb J.K p) (t x r):
   song J c y w t x r=
    ∏i,(J.normGate c
     (x•inflect J y (countD E p) (correction J y w) i+(t i).up) (pad J r i)/
     J.normGate c ((t i).up) (pad J r i)):=by
 rw [song,cameo,cameo,←Finset.prod_div_distrib]
 refine Finset.prod_congr rfl (fun i _=>congrArg₂ _ ?_ ?_)
 · refine J.normGate_congr hc ((hy.inflect _ _).main i) ?_ _
   simp only [inflect,map_add,map_zsmul,Grid.pr_up,Pi.add_apply,Pi.smul_apply,
    AddSubgroup.coe_add,AddSubgroup.coe_zsmul]
   rw [smul_add,smul_smul,mul_comm x (countD E p)]
   abel
 · simp [inflect]
private lemma w_nonarch (w:FinEmb J.K p):
  IsNonarchimedean (Place.fin ⟨p,w⟩).abs:=by
 intro x y
 change ‖w (x+y)‖ ≤ max ‖w x‖ ‖w y‖
 rw [map_add]
 exact IsUltrametricDist.norm_add_le_max ..
lemma Cycle.song_bound (h:Cycle J p) (hc:c∣J.d) (hy:InKey J y)
   (w:FinEmb J.K p) (t r):
   MBound (Place.fin ⟨p,w⟩).abs (p.val:ℝ)⁻¹ 1
    (fun x=>song J c y w t x r):=by
 simp only [song_ratio hc hy]
 apply MBound.prod (w_nonarch w) (by positivity)
 intro i d x
 rw [one_mul]
 refine J.normGate_difference hc h.test w ((hy.inflect _ _).main i) ?_ ?_ _ _ _
 · rw [(t i).pr_up];exact J.grid_main _
 rw [inflect,map_add,map_zsmul,Grid.pr_up]
 exact h.lag_small w (hy i)
variable (J)
def clipSong (c:ℕ) (y:Labels E) (w:FinEmb J.K p) (t:Pad J) (d:ℕ) (x:ℤ)
  (r:Igneous.Freeze.Keys.Board J):J.K:=
 truncateM d (fun i=>song J c y w t i r) x
lemma clipMahler (c:ℕ) (y:Labels E) (w:FinEmb J.K p) (t:Pad J) (d:ℕ):
  IsMahler d (clipSong J c y w t d):=by
 funext x r
 let q:=Pi.evalAddMonoidHom (fun _:Igneous.Freeze.Keys.Board J=>J.K) r
 change q _=0
 rw [←diff_iter_map]
 exact congrFun (isMahler_truncateM d (fun i=>song J c y w t i r)) x
variable {J}
lemma Cycle.clip_price (h:Cycle J p) (hc:c∣J.d) (hy:InKey J y)
  (w:FinEmb J.K p) (t d x r):
  ‖w (clipSong J c y w t d x r-song J c y w t x r)‖ ≤(p.val:ℝ)⁻¹^d:=
 (h.song_bound hc hy w t r).truncate (w_nonarch w) d x
end OAI.NumberTheory.RankCircuits.Pas
end
end
section
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming Much → pmg
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Prism
open Assembly Pas NSA ScaleSeq Growth
open Igneous
open NSA.Pin21
variable (d:Recipe) (q:Strip) (j:ℕ)
def beat:ℤ:=
 if j=0 then (if d.rank then 0 else-3)
 else (if d.rank then j+2 else 0)
def σz (b:Bool):ℤ:=if eSig d q b=1 then 1 else-1
def offset (b:Bool):ℤ:=d.integer.choose*beat d j* σz d q b
def stroke (n:ℕ) (B ε:ℝ):ℤ:= ⌊ε*B*d.η/(d.N*n)⌋
def kShift {n} (B ε:ℝ) (i:Fin n×Bool):ℤ:=
 stroke d n B ε*(n*2*offset d q j i.2+i.1.val*2+1-n)
def marker (ε:(fixed ℝ)):(Arr lane (fixed ℤ)):=
 (Prog.read _ (fun ρ=>((Fin ρ.1.1.2)×Bool)→ℤ) (fun ρ=>Prism.kShift d q j ρ.1.2 ρ.2) (Prog.push _ (fun ρ=>ℝ) _ (Prog.push _ (fun ρ=>ℝ) _ (Prog.push Unit (fun ρ=>ℕ) _ Prog.empty (ScaleSeq.QN 1000000000)) (Igneous.expU 5119)) ε) (Arr Prism.lane (fixed ℤ)) (doneClose _ _ (fun j4=>dischargeFixed _ _ _ (Igneous.expU 5119) _ (rep_std _ ℝ) (fun y5 h6=>dischargeFixed _ _ _ ε _ (rep_std _ ℝ) (fun y7 h8=>dischargeFixed _ _ _ (ScaleSeq.QN 1000000000) _ (rep_std _ ℕ) (fun y9 h10=>doneBase _ _ (Prog.fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h10) h6) h8) (rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h10))) (rep_std _ Bool)))) (rep_std _ ℤ))))))))))
def markMany (ε:(fixed ℝ)) {S:Obj} (f:(Arr S lane)):(Arr S (fixed ℤ)):=
 icomp (marker d q j ε) f
theorem σz_cast (b):(σz d q b:ℝ)=eSig d q b:=by
 rcases eSig_sign d q b with h|h<;>norm_num [σz,h]
open NSA.ShelfModel NSA.HMeasure Filter
private theorem samples46:∃ (j:Stage) (n r:Sample→ℕ),Rep j pencilWidthN n∧Rep j comb r∧
  ∀i,Teeth (n i) (r i):=by
 obtain ⟨j,n,r,h,k⟩:=pair_rep_hy pencilWidthN comb
 have a:Tr j _ (fun i=>Teeth (n i) (r i)):=
  tr_readProp _ (fun t:((_:(_:Unit)× ℕ)× ℕ)=>Teeth t.1.2 t.2) _ _
   (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h) k)
 obtain ⟨p,_,u⟩:=reindex_of_eventually (a.mp teethP)
 exact ⟨p.stage,_,_,h.reidx p,k.reidx p,u⟩
section
variable {j:Stage} {n r:Sample→ℕ} (h:Rep j pencilWidthN n) (k:Rep j comb r)
private lemma rows46 (h:Rep j pencilWidthN n):Rep j lane (fun i=>Fin (n i)×Bool):=
 rep_prod (rep_hfin h) (rep_std _ _)
private lemma jit46 (h:Rep j pencilWidthN n) (k:Rep j comb r):
  Rep j jitterU (fun i (x:Fin (n i)×Bool)=>jitter (r i) x.1):=
 rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h) k)
private lemma col46 (h:Rep j pencilWidthN n):
  Rep j (color d q) (fun i (x:Fin (n i)×Bool)=>eSig d q x.2):=
 rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h)
end
private lemma mark46 {J:Stage} {n:Sample→ℕ} {B e:Sample→ℝ} {x:Hy ℝ}
  (N:Rep J pencilWidthN n) (T:Rep J shearBase B) (E:Rep J x e):
  Rep J (marker d q j x) (fun u (i:Fin (n u)×Bool)=>kShift d q j (B u) (e u) i):=
 rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
  (models_push _ _ _ _ _ _ _ models_empty N) T) E)
lemma offset_independent (h:0<j∨d.rank= true) (b b') (q' :Strip):
   offset d q j b=offset d q' j b' :=by
 cases hr:d.rank
 · have hj:=h.resolve_right (by simp [hr])
   simp [offset,beat,hr,hj.ne']
 · simp [offset,σz,eSig,hr]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxSize 2048 in
lemma marker_independent (h:0<j∨d.rank= true) (ε) (q' :Strip) (i i' :lane)
  (hi:ifst i= ifst i'):marker d q j ε i= marker d q' j ε i' :=by
 obtain ⟨J,n,r,N,R,t⟩:=samples46
 obtain ⟨a,B,H⟩:=(rep_std J ℝ).exists_rep shearBase
 obtain ⟨b,E,L⟩:=(rep_std a.stage ℝ).exists_rep ε
 obtain ⟨c,x,X⟩:=(rows46 ((N.reidx a).reidx b)).exists_rep i
 obtain ⟨e,y,Y⟩:=(rows46 (((N.reidx a).reidx b).reidx c)).exists_rep i'
 have u:=((((N.reidx a).reidx b).reidx c).reidx e)
 have v:=((H.reidx b).reidx c).reidx e
 have k:=(L.reidx c).reidx e
 have w:=X.reidx e
 have g:=(rep_ifst (rep_hfin u) (rep_std _ Bool) w).eq_iff (rep_ifst (rep_hfin u) (rep_std _ Bool) Y)
 refine ((rep_ieval (rows46 u) (rep_std _ ℤ) (mark46 d q j u v k) w).eq_iff
  (rep_ieval (rows46 u) (rep_std _ ℤ) (mark46 d q' j u v k) Y)).mpr ?_
 filter_upwards [g.mp hi] with l z
 rw [kShift,kShift,z,offset_independent d q j h _ (y l).2 q']
lemma beat_diff (hj:0<j) (hj' :j≤d.N):
   beat d j-beat d 0=j+2:=by
 cases hr:d.rank
 · have hj1:=d.test hr
   simp only [beat,hr];split<;> simp<;>omega
 · simp [beat,hj.ne',hr]
lemma beat_main_bound (hj:0<j): |(beat d j:ℝ)| ≤j+2:=by
 cases hr:d.rank
 · simp [beat,hj.ne',hr];positivity
 · simp [beat,hj.ne',hr,abs_of_nonneg (by positivity:(0:ℝ)≤j+2)]
def micro {n} (i:Fin n×Bool):ℝ:=
 (beat d j:ℝ)*eSig d q i.2+d.η*((i.1.val*2+1)/n-1)
lemma micro_bound {n} (i:Fin n×Bool):
  |micro d q j i| ≤ |(beat d j:ℝ)| +d.η:=by
 have s: |eSig d q i.2| =1:=abs_eq (by norm_num) |>.mpr (eSig_sign ..)
 have b:(i.1.val:ℝ)+1≤n:=by exact_mod_cast i.1.isLt
 have m: |((i.1.val:ℝ)*2+1)/n-1| ≤1:=by
  have hn:0<(n:ℝ):=by exact_mod_cast i.1.pos
  have k:0≤(i.1.val*2+1:ℝ)/n:=by positivity
  have l:(i.1.val*2+1:ℝ)/n≤2:=(div_le_iff₀ hn).mpr (by linarith only [b])
  exact abs_le.mpr ⟨by linarith only [k],by linarith only [l]⟩
 unfold micro
 refine (abs_add_le ..).trans ?_
 rw [abs_mul,s,mul_one,abs_mul,abs_of_pos d.jitter]
 nlinarith [d.jitter,m]
lemma kPhase {n} (B ε:ℝ) (i:Fin n×Bool):
  (kShift d q j B ε i:ℝ)= stroke d n B ε*n/d.η*micro d q j i:=by
 unfold kShift offset micro
 push_cast
 rw [σz_cast]
 have p:0<(n:ℝ):=by exact_mod_cast i.1.pos
 have g:(d.integer.choose:ℝ)=(1/2)/d.η:=by
  apply (eq_div_iff d.jitter.ne').mpr
  have e:2*(d.integer.choose:ℝ)=d.η⁻¹:=by
   rw [←inv_inv (2*_:ℝ),←d.integer.choose_spec]
  linear_combination d.η/2*e+(1/2:ℝ)*inv_mul_cancel₀ d.jitter.ne'
 rw [g]
 have:=d.jitter
 field_simp
 ring
lemma stroke_err (n) (hn:0<n) (B ε):
  0≤ ε*B/d.N-stroke d n B ε*n/d.η∧
  ε*B/d.N-stroke d n B ε*n/d.η≤n/d.η:=by
 have e:=Int.floor_le (ε*B*d.η/(d.N*n))
 have f:=Int.lt_floor_add_one (ε*B*d.η/(d.N*n))
 have:=d.jitter
 have:0<(d.N:ℝ):=by nlinarith [d.casts]
 rw [le_div_iff₀ (by positivity)] at e
 rw [div_lt_iff₀ (by positivity)] at f
 unfold stroke
 constructor<;> field_simp<;>linarith only [e,f]
lemma kBound {n} {B ε:ℝ} (h:0≤ ε*B) (i:Fin n×Bool):
  |(kShift d q j B ε i:ℝ)| ≤(ε*B/d.N)*(|(beat d j:ℝ)| +d.η):=by
 have s:0≤(stroke d n B ε:ℝ):=by
  have:0≤ ε*B*d.η:=mul_nonneg h d.jitter.le
  unfold stroke;positivity
 have:=d.jitter
 rw [kPhase,abs_mul,abs_of_nonneg (by positivity:0≤ stroke d n B ε*n/d.η)]
 exact mul_le_mul (sub_nonneg.mp (stroke_err d n i.1.pos B ε).1) (micro_bound ..)
  (abs_nonneg _) (div_nonneg h (by positivity))
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxSize 2048 in
lemma marker_bound {ε} (h:0≤ ε) (i:lane):
  |(marker d q j ε i:(fixed ℝ))| ≤(ε*shearBase/std (d.N:ℝ))*
   std (|(beat d j:ℝ)| +d.η):=by
 have:0≤ ε*shearBase:=mul_nonneg h (Igneous.expU_large _).1.le
 revert this
 refine (Pin21.ask (ad (ad (ad (ad start pencilWidthN ⟨_,constV⟩) shearBase ⟨_,constV⟩) ε ⟨_,constV⟩) i) _).use ?_
 rintro ⟨⟨⟨⟨_,n⟩,B⟩,ε⟩,i⟩ this
 exact kBound _ _ _ this i
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxSize 2048 in
lemma micro_jitter {n r} (t:Teeth n r) (i:Fin n×Bool):
  |micro d q j i-(beat d j*eSig d q i.2+d.η*jitter r i.1)| ≤2/r:=by
 unfold micro jitter
 rw [add_sub_add_left_eq_sub,←mul_sub,abs_mul,abs_of_pos d.jitter]
 apply le_trans (mul_le_of_le_one_left (abs_nonneg _) (by nlinarith [d.small]))
 have a:1/(n:ℝ)≤1/r:=one_div_le_one_div_of_le (by exact_mod_cast t.pos)
  (by exact_mod_cast Nat.le_of_dvd t.1 t.2)
 rw [add_div,mul_div_right_comm]
 have b:=abs_le.mp (t.center_error i.1)
 have pn:0<(n:ℝ):=by exact_mod_cast t.1
 have pr:0<(r:ℝ):=by exact_mod_cast t.pos
 rw [abs_le,show (2:ℝ)/r=2*(1/r) by ring]
 rw [show (1:ℝ)/2/r=(1/r)/2 by ring] at b
 constructor<;>linarith only [a,b.1,b.2,show (0:ℝ)≤1/r by positivity,show (0:ℝ)≤1/n by positivity]
def tune:Paint lane:=
 (Prog.read _ (fun ρ=>((Fin ρ.1.2)×Bool)→ℝ) (fun ρ=>fun i=>((↑(Prism.beat d j):ℝ)*(Prism.eSig d q i.2))+((Assembly.Recipe.η d)*(Prism.jitter ρ.2 i.1))) (Prog.push _ (fun ρ=>ℕ) _ (Prog.push Unit (fun ρ=>ℕ) _ Prog.empty (ScaleSeq.QN 1000000000)) (ScaleSeq.QN 400000)) (Pas.Paint Prism.lane) (doneClose _ _ (fun j3=>dischargeFixed _ _ _ (ScaleSeq.QN 400000) _ (rep_std _ ℕ) (fun y4 h5=>dischargeFixed _ _ _ (ScaleSeq.QN 1000000000) _ (rep_std _ ℕ) (fun y6 h7=>doneBase _ _ (Prog.fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h7) h5) (rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h7))) (rep_std _ Bool)))) (rep_std _ ℝ)))))))))
private lemma tune46 {J:Stage} {n r:Sample→ℕ} (N:Rep J pencilWidthN n) (R:Rep J comb r):
  Rep J (tune d q j) (fun u (x:Fin (n u)×Bool)=>(beat d j:ℝ)*eSig d q x.2+d.η*jitter (r u) x.1):=
 rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty N) R)
set_option maxHeartbeats 500000 in
lemma tune_eq (i:lane):
  tune d q j i= std (beat d j:ℝ)*color d q i+std d.η*jitterU i:=by
 obtain ⟨J,n,r,N,R,t⟩:=samples46
 obtain ⟨a,x,X⟩:=(rows46 N).exists_rep i
 have u:=N.reidx a
 have v:=R.reidx a
 have w:=rows46 u
 exact ((rep_ieval w (rep_std _ ℝ) (tune46 d q j u v) X).eq_iff
  (pa (pm (rep_std _ _) (rep_ieval w (rep_std _ ℝ) (col46 d q u) X))
   (pm (rep_std _ _) (rep_ieval w (rep_std _ ℝ) (jit46 u v) X)))).mpr (Eventually.of_forall fun _=>rfl)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxSize 2048 in
lemma marker_error (ε) (i:lane):
  |(marker d q j ε i:(fixed ℝ))- ε*shearBase/std (d.N:ℝ)*tune d q j i| ≤
   (pencilWidthN:(fixed ℝ))/std d.η*std (|(beat d j:ℝ)| +d.η)
    + |ε*shearBase/std (d.N:ℝ)| *(std (2:ℝ)/comb):=by
 obtain ⟨J,n,r,N,R,t⟩:=samples46
 obtain ⟨a,B,H⟩:=(rep_std J ℝ).exists_rep shearBase
 obtain ⟨b,E,L⟩:=(rep_std a.stage ℝ).exists_rep ε
 obtain ⟨c,x,X⟩:=(rows46 ((N.reidx a).reidx b)).exists_rep i
 have u:=((N.reidx a).reidx b).reidx c
 have v:=((R.reidx a).reidx b).reidx c
 have k:=L.reidx c
 have y:=(H.reidx b).reidx c
 have w:=rows46 u
 have l:=pd (pm k y) (rep_std _ (d.N:ℝ))
 have g:=rep_ieval w (rep_std _ ℤ) (mark46 d q j u y k) X
 have f:=rep_ieval w (rep_std _ ℝ) (tune46 d q j u v) X
 have ab {x:Hy ℝ} {A:Sample→ℝ} (a:Rep c.stage x A):Rep c.stage |x| (fun i=>|A i|):=pmax a (pn a)
 refine (ple (ab (ps (phint (α:=ℝ) g) (pm l f)))
  (pa (pm (pd (phnat (α:=ℝ) u) (rep_std _ d.η)) (rep_std _ (|(beat d j:ℝ)|+d.η)))
   (pm (ab l) (pd (rep_std _ (2:ℝ)) (phnat (α:=ℝ) v))))).mpr (Eventually.of_forall ?_)
 intro z
 have h:=t (a (b (c z)))
 rw [kPhase]
 suffices ∀a b c d e f g:ℝ,0≤a-b∧a-b≤e→ |c| ≤ f→ |c-d| ≤ g→
   |b*c-a*d| ≤e*f+ |a| *g by
  exact this _ _ _ _ _ _ _ (stroke_err d _ h.1 ..) (micro_bound ..) (micro_jitter _ _ _ h _)
 intro a b c x e f g h hc hd
 rw [←sub_add_sub_cancel _ (a*c)]
 refine (abs_add_le ..).trans ?_
 rw [abs_sub_comm (b*c),←sub_mul,←mul_sub,abs_mul,abs_mul]
 rw [abs_of_nonneg h.1]
 exact add_le_add (mul_le_mul h.2 hc (abs_nonneg _) (h.1.trans h.2))
  (mul_le_mul_of_nonneg_left hd (abs_nonneg _))
private lemma std46 (x:ℝ):Bnd 2 (std x):=by
 rw [←Scale.v_bot];exact (⊥:Scale).mod_std x
private lemma stdI46 (x:ℝ):Bnd 2 (std x)⁻¹:=by rw [←std_inv];exact std46 _
private lemma gap46 {x:Hy ℝ} (h:0<x) {g:Hy ℝ} (e:Much g 1 x):Much g x⁻¹ 1:=by
 intro f
 have u:=Grow.mul f (Grow.refl x)
 rw [one_mul,inv_mul_cancel₀ h.ne'] at u
 exact e u
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxSize 2048 in
lemma marker_phase {ε:(fixed ℝ)} (he:(Grow 2 ε 1)) (i:lane):
   (pmg (Q 399999) ((marker d q j ε i:(fixed ℝ))/shearBase- ε/std (d.N:ℝ)*tune d q j i) 1):=by
 have hs:0< shearBase:=(Igneous.expU_large _).1
 rw [div_sub' hs.ne',mul_comm shearBase]
 have e:ε/std (d.N:ℝ)*tune d q j i*shearBase=
    ε*shearBase/std (d.N:ℝ)*tune d q j i:=by ring
 rw [e]
 have E:=div_le_div_of_nonneg_right (marker_error d q j ε i) hs.le
 rw [add_div] at E
 refine Grow.trans_much (Grow.of_abs_le ((by rw [abs_div,abs_of_pos hs];exact E: |(_)/shearBase| ≤_).trans (le_abs_self _))) (Much.add ?_ ?_)
 · rw [Igneous.pencilWidthN_cast,div_eq_mul_inv,div_eq_mul_inv,mul_comm _ shearBase⁻¹]
   have w:=gap46 hs (Igneous.Q_expU_gap 1000000000 5119).2
   have l:=Much.mul_bounded w (((selfB pencilWidth).times (bsmall (stdI46 d.η))).times (bsmall (std46 (|(beat d j:ℝ)|+d.η))))
   exact fun u=>l (Grow.change u (qB (by decide:399999≤1000000000)))
 · rw [mul_div_right_comm]
   have e':|ε*shearBase/std (d.N:ℝ)|/shearBase=|ε/std (d.N:ℝ)|:=by
    rw [mul_div_right_comm,abs_mul,abs_of_pos hs,mul_div_cancel_right₀ _ hs.ne']
   rw [e']
   have p:(comb:Hy ℝ)=Q 400000:=QN_cast _
   rw [p]
   have k:=gap46 (Q_pos 400000) (Q_gap (by decide:399999<400000))
   have v:Bnd 2 (ε/std (d.N:ℝ)):=by rw [div_eq_mul_inv];exact Bnd.times he (stdI46 _)
   have m:Bnd 2 |ε/std (d.N:ℝ)|:=Grow.trans (Grow.of_abs_le (abs_abs _).le) v
   rw [div_eq_mul_inv (std (2:ℝ)),←mul_assoc,mul_comm _ (Q 400000)⁻¹]
   exact Much.mul_bounded k (bsmall (m.times (std46 2)))
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxSize 2048 in
lemma markMany_loads {ε:(fixed ℝ)} (he:0≤ ε) (h:(Grow 2 ε 1))
  {S:Obj.{0}} (f:(Arr S lane)):LoadsRaw (markMany d q j ε f):=by
 intro i
 rw [markMany,icomp_apply]
 refine Grow.trans (Grow.of_abs_le ((marker_bound d q j he (f i)).trans (le_abs_self _))) ?_
 rw [div_eq_mul_inv,mul_comm ε,mul_assoc,mul_assoc]
 have t:Bnd pasFuel (ε*((std (d.N:ℝ))⁻¹*std (|(beat d j:ℝ)| +d.η))):=
  bsmall (Bnd.times h ((stdI46 _).times (std46 _)))
 simpa only [mul_one] using Grow.mul (Grow.refl shearBase) t
end OAI.NumberTheory.RankCircuits.Prism
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Pas
open NSA Growth
variable {G g:Scale} {κC:HX.Sig G} {C:HX G κC} {V:C.View g}
variable {z:g.R} {S I:Obj.{0}} [HIdx S]
variable {b:Board S V.carrier} {p q:V.Pt} {s t:S→V.Pt}
private lemma positive61 {a:g.R} (m:Grow z a 1):Grow z (max a 0) 1:=by
 rcases le_total a 0 with e|e
 · rw [max_eq_right e];exact Grow.zero _
 · rwa [max_eq_left e]
lemma Packed.smul {P:((Arr S I))→V.Pt} (h:Packed z b P) {a} (m:OAI.NumberTheory.RankCircuits.Growth.Grow (z) (a) (1)):
  Packed z b (fun i=>a•P i) where
 toStacks:=h.toStacks
 reg:=legal_fun fun J _ d=>((((C.views g).legal_smul.map (legal_auto V J)).app
  (legal_auto a J)).app (h.reg.map d))
 bound d:=by
  obtain ⟨r,mr,w⟩:=h.bound d
  exact ⟨_,Grow.mul (positive61 m) mr |>.trans (by rw [one_mul];exact Grow.refl _),w.smul _⟩
 follows _ _ _ u v:=by
  rw [Arena.Pt.leak_smul]
  rw [mul_comm];exact Much.mul_bounded (h.follows u v) (positive61 m)
namespace Parcel
lemma const (st:Stacks z b) {a:g.R} (ha:OAI.NumberTheory.RankCircuits.Growth.Grow (z) (a) (1)):
   Parcel z b (V.const a) (fun _=>V.const a):=
 ⟨_,Packed.const st ha,rfl,rfl⟩
variable (h:Parcel z b p s)
include h
lemma toStacks:Stacks z b:=by
 obtain ⟨_,hp,_⟩:=h
 exact hp.toStacks
lemma smul {a} (m:OAI.NumberTheory.RankCircuits.Growth.Grow (z) (a) (1)):
  Parcel z b (a•p) (fun i=>a•s i):=by
 obtain ⟨_,hp,rfl,rfl⟩:=h
 exact ⟨_,hp.smul m,rfl,rfl⟩
lemma shift {a} (m:OAI.NumberTheory.RankCircuits.Growth.Grow (z) (a) (1)):
  Parcel z b (p.shift a) (fun i=>(s i).shift a):=by
 obtain ⟨_,hp,rfl,rfl⟩:=h
 exact ⟨_,hp.shift m,rfl,rfl⟩
lemma seg (k:Parcel z b q t) (a:g.R):
  Parcel z b (p.seg q a) (fun i=>(s i).seg (t i) a):=
 by
  have e:Grow z (min (max a 0) 1) 1:=Grow.of_abs_le (by
   rw [abs_of_nonneg (le_min (le_max_right ..) zero_le_one),abs_one]
   exact min_le_right ..)
  have j:Grow z (1-min (max a 0) 1) 1:=Grow.of_abs_le (by
   rw [abs_of_nonneg (sub_nonneg.mpr (min_le_right ..)),abs_one]
   exact sub_le_self _ (le_min (le_max_right ..) zero_le_one))
  exact (h.smul j).add (k.smul e)
lemma pair [Testable S] [Nonempty S] (k:Parcel z b q t):
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (z) (p.pair q) (rexpect (HDist.unif S) (fun i=>(s i).pair (t i))):=by
 have lx:=h.reg
 have ly:=k.reg
 have d:=h.d_sq k
 simp only [Arena.Pt.d_sq,rexpect] at d
 let μ:=HDist.measure (HDist.unif S)
 have n {f:S→V.Pt} (l:Legal f):Legal (fun i=>(f i).norm^2):=
  legal_fun fun J _ u=>(Scale.legal_pow 2).map ((Arena.Pt.legal_norm.map (legal_auto V J)).app (l.map u))
 have w:Legal (fun i=>(s i).norm^2+(t i).norm^2):=
  legal_fun fun J _ u=>(Scale.legal_add.map ((n lx).map u)).app ((n ly).map u)
 have a:Legal (fun i=>(s i).pair (t i)):=
  legal_fun fun J _ u=>((Arena.Pt.legal_pair.map (legal_auto V J)).app (lx.map u)).app (ly.map u)
 have c:Legal (fun i=>2*(s i).pair (t i)):=
  legal_fun fun J _ u=>(Scale.legal_mul.map (legal_auto (2:g.R) J)).app (a.map u)
 rw [reval_sub (G:=g) μ w c,reval_mul (G:=g) μ 2 a,reval_add (G:=g) μ (n lx) (n ly)] at d
 unfold μ at d
 rw [←rexpect,←rexpect,←rexpect] at d
 have q:=AlmostEq.sub (AlmostEq.add h.norm_sq k.norm_sq) d
 rw [sub_sub_cancel,sub_sub_cancel] at q
 have r:Grow z ((2:g.R)⁻¹) 1:=Grow.of_abs_le (by norm_num)
 have m:=AlmostEq.mul_left q r
 simp only [inv_mul_cancel_left₀ (show (2:g.R)≠0 by norm_num)] at m
 exact m
end Parcel
end OAI.NumberTheory.RankCircuits.Pas
end
end
section
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Prism
open Assembly Pas NSA ScaleSeq Growth
open Igneous (pencilWidth pencilWidthN shearBase)
structure Badge (S:Type) (m:ℕ) where
 rail:Rail S m
 k:S→ℤ
 θ:ℝ
 a:ℝ
 w:ℝ
def deck (S:Obj.{0}) (m:(fixed ℕ)):Obj:=(Prog.readType _ (fun ρ=>Prism.Badge ρ.1.2 ρ.2) (Prog.push _ (fun ρ=>ℕ) _ (Prog.push Unit (fun ρ=>Type) _ Prog.empty S) m))
abbrev Rotor (S:Obj.{0}) (m:(fixed ℕ)):Type:=deck S m
abbrev Orders (S:Obj.{0}):Obj:=(Arr S (fixed Route))
def natural (S:Obj.{0}):Orders S:=iconst _ (std Route.natural)
abbrev Shift (S:Obj.{0}):Obj:=(Arr S (fixed ℤ))
abbrev Pages (m:(fixed ℕ)):Obj:=(ProdObj (fixed Bool) (HFin m))
abbrev Rows (m:(fixed ℕ)):Obj:=HFin (2*m)
namespace Rotor
open NSA.Pin21
open NSA.ShelfModel in
private theorem rows46 {j:NSA.ShelfModel.Stage} {n:Hy ℕ} {u:Sample→ℕ}
  (h:Rep j n u):Rep j (Rows n) (fun i=>Fin (2*u i)):=
 rep_hfin (Lift.rep_map₂ (fun a b:ℕ=>a*b) (rep_std _ (2:ℕ)) h)
variable {S:Obj.{0}} {m:(fixed ℕ)} (D:Rotor S m)
def k:Shift S:=(Prog.read _ (fun ρ=>ρ.1.1.2→ℤ) (fun ρ=>Prism.Badge.k ρ.2) (Prog.push _ (fun ρ=>Prism.Badge ρ.1.2 ρ.2) _ (Prog.push _ (fun ρ=>ℕ) _ (Prog.push Unit (fun ρ=>Type) _ Prog.empty S) m) D) (Prism.Shift S) (doneClose _ _ (fun j3=>dischargeFixed _ _ _ S _ (rep_std _ Type) (fun y4 h5=>dischargeFixed _ _ _ m _ (rep_std _ ℕ) (fun y6 h7=>discharge _ _ _ D _ (rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h5) h7)) (fun r8 y9 h10=>doneBase _ _ (Prog.fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (Rep.reidx h5 r8)) (Rep.reidx h7 r8)) h10) (rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (Rep.reidx h5 r8)) (rep_std _ ℤ))))))))))
def a:(fixed ℝ):=(Prog.read _ (fun ρ=>ℝ) (fun ρ=>Prism.Badge.a ρ.2) (Prog.push _ (fun ρ=>Prism.Badge ρ.1.2 ρ.2) _ (Prog.push _ (fun ρ=>ℕ) _ (Prog.push Unit (fun ρ=>Type) _ Prog.empty S) m) D) (fixed ℝ) (doneClose _ _ (fun j3=>dischargeFixed _ _ _ S _ (rep_std _ Type) (fun y4 h5=>dischargeFixed _ _ _ m _ (rep_std _ ℕ) (fun y6 h7=>discharge _ _ _ D _ (rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h5) h7)) (fun r8 y9 h10=>doneBase _ _ (Prog.fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (Rep.reidx h5 r8)) (Rep.reidx h7 r8)) h10) (rep_std _ ℝ))))))))
def w:(fixed ℝ):=(Prog.read _ (fun ρ=>ℝ) (fun ρ=>Prism.Badge.w ρ.2) (Prog.push _ (fun ρ=>Prism.Badge ρ.1.2 ρ.2) _ (Prog.push _ (fun ρ=>ℕ) _ (Prog.push Unit (fun ρ=>Type) _ Prog.empty S) m) D) (fixed ℝ) (doneClose _ _ (fun j3=>dischargeFixed _ _ _ S _ (rep_std _ Type) (fun y4 h5=>dischargeFixed _ _ _ m _ (rep_std _ ℕ) (fun y6 h7=>discharge _ _ _ D _ (rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h5) h7)) (fun r8 y9 h10=>doneBase _ _ (Prog.fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (Rep.reidx h5 r8)) (Rep.reidx h7 r8)) h10) (rep_std _ ℝ))))))))
def θ:(fixed ℝ):=(Prog.read _ (fun ρ=>ℝ) (fun ρ=>Prism.Badge.θ ρ.2) (Prog.push _ (fun ρ=>Prism.Badge ρ.1.2 ρ.2) _ (Prog.push _ (fun ρ=>ℕ) _ (Prog.push Unit (fun ρ=>Type) _ Prog.empty S) m) D) (fixed ℝ) (doneClose _ _ (fun j3=>dischargeFixed _ _ _ S _ (rep_std _ Type) (fun y4 h5=>dischargeFixed _ _ _ m _ (rep_std _ ℕ) (fun y6 h7=>discharge _ _ _ D _ (rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h5) h7)) (fun r8 y9 h10=>doneBase _ _ (Prog.fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (Rep.reidx h5 r8)) (Rep.reidx h7 r8)) h10) (rep_std _ ℝ))))))))
def gap:Shift S:=(Prog.read _ (fun ρ=>ρ.1.1.2→ℤ) (fun ρ=>Prism.Rail.gap (Prism.Badge.rail ρ.2)) (Prog.push _ (fun ρ=>Prism.Badge ρ.1.2 ρ.2) _ (Prog.push _ (fun ρ=>ℕ) _ (Prog.push Unit (fun ρ=>Type) _ Prog.empty S) m) D) (Prism.Shift S) (doneClose _ _ (fun j3=>dischargeFixed _ _ _ S _ (rep_std _ Type) (fun y4 h5=>dischargeFixed _ _ _ m _ (rep_std _ ℕ) (fun y6 h7=>discharge _ _ _ D _ (rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h5) h7)) (fun r8 y9 h10=>doneBase _ _ (Prog.fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (Rep.reidx h5 r8)) (Rep.reidx h7 r8)) h10) (rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (Rep.reidx h5 r8)) (rep_std _ ℤ))))))))))
def strip:HP S (Pages m):=(Prog.read _ (fun ρ=>Pas.Port ρ.1.1.2 (Pas.Twin ρ.1.2)) (fun ρ=>Prism.Rail.strip (Prism.Badge.rail ρ.2)) (Prog.push _ (fun ρ=>Prism.Badge ρ.1.2 ρ.2) _ (Prog.push _ (fun ρ=>ℕ) _ (Prog.push Unit (fun ρ=>Type) _ Prog.empty S) m) D) (Pas.HP S (Prism.Pages m)) (doneClose _ _ (fun j3=>dischargeFixed _ _ _ S _ (rep_std _ Type) (fun y4 h5=>dischargeFixed _ _ _ m _ (rep_std _ ℕ) (fun y6 h7=>discharge _ _ _ D _ (rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h5) h7)) (fun r8 y9 h10=>doneBase _ _ (Prog.fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (Rep.reidx h5 r8)) (Rep.reidx h7 r8)) h10) (rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (Rep.reidx h5 r8)) (rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (rep_std _ Bool)) (rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (Rep.reidx h7 r8))))))))))))))
def bit:HP S (fixed Bool):=(Prog.read _ (fun ρ=>Pas.Port ρ.1.1.2 Bool) (fun ρ=>Prism.Rail.bit (Prism.Badge.rail ρ.2)) (Prog.push _ (fun ρ=>Prism.Badge ρ.1.2 ρ.2) _ (Prog.push _ (fun ρ=>ℕ) _ (Prog.push Unit (fun ρ=>Type) _ Prog.empty S) m) D) (Pas.HP S (fixed Bool)) (doneClose _ _ (fun j3=>dischargeFixed _ _ _ S _ (rep_std _ Type) (fun y4 h5=>dischargeFixed _ _ _ m _ (rep_std _ ℕ) (fun y6 h7=>discharge _ _ _ D _ (rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h5) h7)) (fun r8 y9 h10=>doneBase _ _ (Prog.fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (Rep.reidx h5 r8)) (Rep.reidx h7 r8)) h10) (rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (Rep.reidx h5 r8)) (rep_std _ Bool))))))))))
def page:HP S (HFin m):=(Prog.read _ (fun ρ=>Pas.Port ρ.1.1.2 (Fin ρ.1.2)) (fun ρ=>Prism.Rail.page (Prism.Badge.rail ρ.2)) (Prog.push _ (fun ρ=>Prism.Badge ρ.1.2 ρ.2) _ (Prog.push _ (fun ρ=>ℕ) _ (Prog.push Unit (fun ρ=>Type) _ Prog.empty S) m) D) (Pas.HP S (HFin m)) (doneClose _ _ (fun j3=>dischargeFixed _ _ _ S _ (rep_std _ Type) (fun y4 h5=>dischargeFixed _ _ _ m _ (rep_std _ ℕ) (fun y6 h7=>discharge _ _ _ D _ (rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h5) h7)) (fun r8 y9 h10=>doneBase _ _ (Prog.fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (Rep.reidx h5 r8)) (Rep.reidx h7 r8)) h10) (rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (Rep.reidx h5 r8)) (rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (Rep.reidx h7 r8))))))))))))
set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 2048 in
def pos (r:Orders S):(Arr S (Rows m)):=(Prog.read _ (fun ρ=>ρ.1.1.1.2→Fin (2* ρ.1.1.2)) (fun ρ=>Prism.Rail.pos (Prism.Badge.rail ρ.1.2) ρ.2) (Prog.push _ (fun ρ=>ρ.1.1.2→Prism.Route) _ (Prog.push _ (fun ρ=>Prism.Badge ρ.1.2 ρ.2) _ (Prog.push _ (fun ρ=>ℕ) _ (Prog.push Unit (fun ρ=>Type) _ Prog.empty S) m) D) r) (Arr S (Prism.Rows m)) (doneClose _ _ (fun j4=>dischargeFixed _ _ _ S _ (rep_std _ Type) (fun y5 h6=>dischargeFixed _ _ _ m _ (rep_std _ ℕ) (fun y7 h8=>discharge _ _ _ D _ (rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h6) h8)) (fun r9 y10 h11=>discharge _ _ _ r _ (rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (Rep.reidx h6 r9)) (rep_std _ Prism.Route))) (fun r12 y13 h14=>doneBase _ _ (Prog.fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (Rep.reidx (Rep.reidx h6 r9) r12)) (Rep.reidx (Rep.reidx h8 r9) r12)) (Rep.reidx h11 r12)) h14) (rep_arr (Rep.reidx (Rep.reidx h6 r9) r12) (rows46 (Rep.reidx (Rep.reidx h8 r9) r12)))))))))))
set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 2048 in
def index:(Arr S (Rows m)):=(Prog.read _ (fun ρ=>ρ.1.1.2→Fin (2* ρ.1.2)) (fun ρ=>Prism.Rail.index (Prism.Badge.rail ρ.2)) (Prog.push _ (fun ρ=>Prism.Badge ρ.1.2 ρ.2) _ (Prog.push _ (fun ρ=>ℕ) _ (Prog.push Unit (fun ρ=>Type) _ Prog.empty S) m) D) (Arr S (Prism.Rows m)) (doneClose _ _ (fun j3=>dischargeFixed _ _ _ S _ (rep_std _ Type) (fun y4 h5=>dischargeFixed _ _ _ m _ (rep_std _ ℕ) (fun y6 h7=>discharge _ _ _ D _ (rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h5) h7)) (fun r8 y9 h10=>doneBase _ _ (Prog.fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (Rep.reidx h5 r8)) (Rep.reidx h7 r8)) h10) (rep_arr (Rep.reidx h5 r8) (rows46 (Rep.reidx h7 r8))))))))))
set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 2048 in
def brush:(Arr (Rows m) (fixed ℝ)):=(Prog.read _ (fun ρ=>(Fin (2* ρ.1.1.1.2))→ℝ) (fun ρ=>Prism.spoke ρ.1.1.2 (Prism.Badge.θ ρ.2)) (Prog.push _ (fun ρ=>Prism.Badge ρ.2 ρ.1.1.2) _ (Prog.push _ (fun ρ=>Type) _ (Prog.push _ (fun ρ=>ℕ) _ (Prog.push Unit (fun ρ=>ℕ) _ Prog.empty m) (ScaleSeq.QN 400000)) S) D) (Arr (Prism.Rows m) (fixed ℝ)) (doneClose _ _ (fun j3=>dischargeFixed _ _ _ (ScaleSeq.QN 400000) _ (rep_std _ ℕ) (fun y4 h5=>dischargeFixed _ _ _ S _ (rep_std _ Type) (fun y6 h7=>dischargeFixed _ _ _ m _ (rep_std _ ℕ) (fun y8 h9=>discharge _ _ _ D _ (rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h7) h9)) (fun r10 y11 h12=>doneBase _ _ (Prog.fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (Rep.reidx h9 r10)) (Rep.reidx h5 r10)) (Rep.reidx h7 r10)) h12) (rep_arr (rows46 (Rep.reidx h9 r10)) (rep_std _ ℝ))))))))))
set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 2048 in
def paint (r:Orders S):Paint S:=icomp D.brush (D.pos r)
def ordered (r:Orders S) (f:Paint S):Prop:=(Prog.readProp _ (fun ρ=>Prism.Rail.Ordered (Prism.Badge.rail ρ.1.1.2) ρ.1.2 ρ.2) (Prog.push _ (fun ρ=>ρ.1.1.1.2→ℝ) _ (Prog.push _ (fun ρ=>ρ.1.1.2→Prism.Route) _ (Prog.push _ (fun ρ=>Prism.Badge ρ.1.2 ρ.2) _ (Prog.push _ (fun ρ=>ℕ) _ (Prog.push Unit (fun ρ=>Type) _ Prog.empty S) m) D) r) f))
def encode:zMat S:=(Prog.read _ (fun ρ=>Matrix ρ.1.1.2 ρ.1.1.2 ℤ) (fun ρ=>Prism.Rail.encode (Prism.Badge.rail ρ.2)) (Prog.push _ (fun ρ=>Prism.Badge ρ.1.2 ρ.2) _ (Prog.push _ (fun ρ=>ℕ) _ (Prog.push Unit (fun ρ=>Type) _ Prog.empty S) m) D) (Pas.zMat S) (doneClose _ _ (fun j3=>dischargeFixed _ _ _ S _ (rep_std _ Type) (fun y4 h5=>dischargeFixed _ _ _ m _ (rep_std _ ℕ) (fun y6 h7=>discharge _ _ _ D _ (rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h5) h7)) (fun r8 y9 h10=>doneBase _ _ (Prog.fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (Rep.reidx h5 r8)) (Rep.reidx h7 r8)) h10) (rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (Rep.reidx h5 r8)) (Rep.reidx h5 r8))))))))))
def warp:zMat S:=hpShift D.page D.gap
set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 2048 in
lemma orth:hpOrth D.bit D.page:=by
 refine (Pin21.ask (ad (ad (ad start S) m) D) _).use ?_
 rintro ⟨⟨⟨_,S⟩,m⟩,D⟩
 exact D.rail.orth
set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 2048 in
lemma gap_free:hpFree D.strip D.gap:=by
 refine (Pin21.ask (ad (ad (ad start S) m) D) _).use ?_
 rintro ⟨⟨⟨_,S⟩,m⟩,D⟩
 exact D.rail.stable
set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 2048 in
lemma pos_natural:D.pos (natural S)=D.index:=by
 refine (Pin21.ask (ad (ad (ad start S) m) D) _).use ?_
 rintro ⟨⟨⟨_,S⟩,m⟩,D⟩
 exact Rail.pos_natural _
set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 2048 in
lemma brush_abs (i): |D.brush i| ≤1:=by
 refine (Pin21.ask (ad (ad (ad (ad (ad start S) m) D) comb) i) _).use ?_
 rintro ⟨⟨⟨⟨⟨_,S⟩,m⟩,D⟩,comb⟩,i⟩
 exact spoke_abs ..
set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 2048 in
lemma paint_abs (r) (s): |D.paint r s| ≤1:=by
 rw [paint,icomp_apply];exact D.brush_abs _
def Valid (t:(fixed ℝ)):=
 (0<D.θ∧D.θ≤1∧D.θ⁻¹≤ ScaleSeq.Q 100000)∧
 (0<D.a∧D.a≤1)∧
 t*pencilWidth≤D.a*m*D.θ∧
 (1≤D.w∧ ∀s,(m:(fixed ℝ))≤ |(D.gap s:(fixed ℝ))| ∧ |(D.gap s:(fixed ℝ))| ≤ m*hexp D.w)∧
 (Prog.readProp _ (fun ρ=>(Prism.Teeth ρ.1.1.1.2 ρ.1.1.2)∧(Prism.Rail.Affine (Prism.Badge.rail ρ.2) (Prism.Badge.k ρ.2))) (Prog.push _ (fun ρ=>Prism.Badge ρ.2 ρ.1.1.2) _ (Prog.push _ (fun ρ=>Type) _ (Prog.push _ (fun ρ=>ℕ) _ (Prog.push Unit (fun ρ=>ℕ) _ Prog.empty m) (ScaleSeq.QN 400000)) S) D))
structure Sized:Prop where
 vol:Vol m
 width:(Grow pasFuel (hexp D.w) 1)
 raw:LoadsRaw D.k
variable {D} {t:(fixed ℝ)}
namespace Valid
variable (h:D.Valid t)
include h
lemma pos:0<D.θ:=h.1.1
lemma θ:D.θ≤1:=h.1.2.1
lemma θ_inv:D.θ⁻¹≤ ScaleSeq.Q 100000:=h.1.2.2
lemma a_pos:0<D.a:=h.2.1.1
lemma a:D.a≤1:=h.2.1.2
lemma slope:t*pencilWidth≤D.a*m*D.θ:=h.2.2.1
lemma one:1≤D.w:=h.2.2.2.1.1
lemma lower (s):(m:(fixed ℝ))≤ |(D.gap s:(fixed ℝ))| :=(h.2.2.2.1.2 s).1
lemma upper (s): |(D.gap s:(fixed ℝ))| ≤ m*hexp D.w:=(h.2.2.2.1.2 s).2
set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 2048 in
lemma teeth:(Prog.readProp _ (fun ρ=>Prism.Teeth ρ.1.2 ρ.2) (Prog.push _ (fun ρ=>ℕ) _ (Prog.push Unit (fun ρ=>ℕ) _ Prog.empty m) (ScaleSeq.QN 400000))):=by
 have l:=h.2.2.2.2
 revert l
 refine (Pin21.ask (ad (ad (ad (ad start S) m) D) comb) _).use ?_
 rintro ⟨⟨⟨⟨_,S⟩,m⟩,D⟩,comb⟩ l
 exact l.1
set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 2048 in
lemma affine:(Prog.readProp _ (fun ρ=>Prism.Rail.Affine (Prism.Badge.rail ρ.2) (Prism.Badge.k ρ.2)) (Prog.push _ (fun ρ=>Prism.Badge ρ.1.2 ρ.2) _ (Prog.push _ (fun ρ=>ℕ) _ (Prog.push Unit (fun ρ=>Type) _ Prog.empty S) m) D)):=by
 have l:=h.2.2.2.2
 revert l
 refine (Pin21.ask (ad (ad (ad (ad start S) m) D) comb) _).use ?_
 rintro ⟨⟨⟨⟨_,S⟩,m⟩,D⟩,comb⟩ l
 exact l.2
set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 2048 in
lemma m_pos:0< m:=by
 have u:=h.teeth
 revert u
 refine (Pin21.ask (ad (ad start m) comb) _).use ?_
 rintro ⟨⟨_,m⟩,comb⟩ u
 exact u.1
lemma soften {v} (l:v≤ t):D.Valid v:=
 ⟨h.1,h.2.1,le_trans (mul_le_mul_of_nonneg_right l (Q_pos _).le) h.slope,h.2.2.2⟩
lemma w_load (s:D.Sized):(Grow pasFuel D.w 1):=by
 have e (x:Hy ℝ):x+1≤hexp x:=by
  refine (Pin21.ask (ad start x) _).use ?_
  intro;exact Real.add_one_le_exp _
 apply Grow.trans _ s.width
 apply Grow.of_abs_le
 rw [abs_of_pos (zero_lt_one.trans_le h.one)]
 exact ((le_add_of_nonneg_right zero_le_one).trans (e _)).trans (le_abs_self _)
lemma gap_load (s:D.Sized):Loads D.gap:=by
 intro x
 have l:=Grow.mul s.vol s.width
 rw [mul_one] at l
 exact Grow.trans (Grow.of_abs_le ((h.upper x).trans (le_abs_self _))) l
end Valid
def bill (D:Rotor S m):(fixed ℝ):=
 (m:(fixed ℝ))/pencilWidth*D.w
lemma Valid.bill_pos (h:D.Valid t):0<D.bill:=by
 have hp:(0:(fixed ℝ))< m:=by
  have u:=h.m_pos
  revert u
  refine (Pin21.ask (ad start m) _).use ?_
  rintro ⟨_,m⟩ u;exact Nat.cast_pos.mpr u
 exact mul_pos (div_pos hp (Q_pos _)) (zero_lt_one.trans_le h.one)
lemma Valid.bill_load (h:D.Valid t) (s:D.Sized):(Grow pasFuel D.bill 1):=by
 unfold bill
 have l:=Grow.mul s.vol (Grow.refl pencilWidth⁻¹)
 rw [mul_inv_cancel₀ (Q_pos _).ne'] at l
 rw [div_eq_mul_inv]
 simpa only [mul_one] using Grow.mul l (h.w_load s)
end Rotor
end OAI.NumberTheory.RankCircuits.Prism
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth ScaleSeq Stairs HX HX.Obj
namespace Curve.Bundle.Spec
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {κH:HX.Sig G} {H:HX G κH} {t:Roof G} {W:Curve C H t}
 {X Y:C.Obj} {X' Y' :HPrime→H.Obj} {p:HPrime}
 {a:W.Bundle X X'} {b:W.Bundle Y Y'}
 {f:(OAI.NumberTheory.RankCircuits.HX.Hom X Y)} {f' :(OAI.NumberTheory.RankCircuits.HX.Hom (X' p) (Y' p))}
 [W.Sound]
lemma ker_saturates (hf:a.Spec b p f f')
   (h:f.Surjective) (h' :f'.Surjective):
   a.red p f.ker= f'.ker:=by
 apply Sub.eq_of_le_of_dim_ge
 · rw [←Hom.preimage_bot f',←Hom.image_le]
   refine (hf.red_image _).trans ?_
   have:f.image f.ker= ⊥ :=eq_bot_iff.mpr (Hom.image_le.mpr le_rfl)
   rw [this,b.red_bot hf.mem]
 · rw [ker_dim h',a.dim_red hf.mem,ker_dim h,a.dim_hot hf.mem,b.dim_hot hf.mem,mul_sub]
end Curve.Bundle.Spec
namespace Station
open Params Chassis Sheets Plates Trial Factory
variable (z:Station)
 {s:Slot} {p:HPrime} {m:Mode}
 (hs:z.Live s) (hp:z.Has p)
set_option synthInstance.maxSize 2048 in
abbrev rampY (s) (p) (m):=z.dyHome s p m (z.rampX s)
include hs hp
lemma paint_resKer {t} (e:t≤ s):
  z.paint s p .canon (z.res s t).ker=(z.resY s t p .canon).ker:=
 (z.home_spec_res hs e hp z.valid_canon).ker_saturates
  (z.res_surj hs e) (z.resY_surj_canon hs e hp)
lemma paint_suffix (r):z.paint s p .canon (z.suffixX s r)=(z.resY s (s.thin r) p .canon).ker:=
 z.paint_resKer hs hp (s.thin_le r)
lemma rampY_cut (x:(fixed ℝ)):(z.rampY s p m).cut x=
  z.paint s p m (z.res s (z.notch s (z.teeth s (point z.G x)))).ker:=by
 rw [rampY,z.cut_dyHome m hp,z.rampX_cut hs]
lemma rampY_fly {A} (h:z.Flies s p .canon .canon A):
  (z.rampY s p .canon).Via (z.fly s p .canon .canon A) (z.rampY s p .canon):=by
 intro x;rw [z.rampY_cut hs hp,z.paint_resKer hs hp (z.notch_le ..)]
 exact z.fly_tailY hs hp z.valid_canon z.valid_canon h _
end Station
end OAI.NumberTheory.RankCircuits.Square
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.EC.Job
open Polynomial
variable {E:Env} (J:Job E) {p:Nat.Primes}
 (clean:p∉E.bad) {V:FinEmb J.K p} {g:J.Gal}
variable [PlaceAPI]
include clean
lemma clean_upgrade {x} (hx:x∈J.S) (lt:(World.v (World.fin (Job.fin J V))) x<1):(World.v (World.fin (Job.fin J V))) x≤(p.val:ℝ)⁻¹:=by
 rw [World.v_fin,←J.fin_read V hx] at*
 exact PlaceAPI.unram_norm (J.clean_unram clean) V lt
lemma rho_clean_upgrade {P} (hp:P∈J.full) (lt:E.rho (World.fin (Job.fin J V)) P<1):
  E.rho (World.fin (Job.fin J V)) P≤(p.val:ℝ)⁻¹:=by
 rw [←E.v_param (World.fin (Job.fin J V)) lt] at*
 exact J.clean_upgrade clean (J.S.div_mem (J.x_mem hp) (J.y_mem hp)) lt
variable (hg:IsFrobenius V g)
include hg
omit clean [PlaceAPI] in
lemma froben_lt {x} (hx:x∈J.S) (le:(World.v (World.fin (Job.fin J V))) x≤1):(World.v (World.fin (Job.fin J V))) (J.act g x-x^p.val)<1:=by
 rw [World.v_fin,←J.fin_read V hx] at le
 rw [World.v_fin,map_sub,map_pow,←J.act_read g hx,J.fin_incl,←J.fin_read V hx]
 exact hg _ le
lemma froben_le {x} (hx:x∈J.S) (le:(World.v (World.fin (Job.fin J V))) x≤1):
  (World.v (World.fin (Job.fin J V))) (J.act g x-x^p.val)≤(p.val:ℝ)⁻¹:=
 J.clean_upgrade clean (J.S.sub_mem (J.auto_mem _ hx) (J.S.pow_mem hx _))
  (J.froben_lt hg hx le)
lemma froben_isometry {x} (hx:x∈J.S):(World.v (World.fin (Job.fin J V))) (J.act g x)=(World.v (World.fin (Job.fin J V))) x:=by
 rw [World.v_fin,World.v_fin,←J.act_read g hx,J.fin_incl,←J.fin_read V hx,
  PlaceAPI.eq_frobeniusAt (J.clean_unram clean) hg]
 exact PlaceAPI.frobeniusAt_norm V _
lemma rho_froben {P} (hp:P∈J.full):E.rho (World.fin (Job.fin J V)) ((Model.auto E.toModel (Job.act J g)) P)=E.rho (World.fin (Job.fin J V)) P:=by
 rcases eq_or_ne P 0 with rfl|pn
 · simp
 have fn:(Model.auto E.toModel (Job.act J g)) P≠0:=by simpa
 have hx:(World.v (World.fin (Job.fin J V))) (E.T.x ((Model.auto E.toModel (Job.act J g)) P))=(World.v (World.fin (Job.fin J V))) (E.T.x P):=by
   rw [E.auto_x]
   exact J.froben_isometry clean hg (J.x_mem hp)
 have a:=OAI_S2Pin.NumberTheory.RankCircuits.EC.Model.rho_x E.toModel (World.fin (J.fin V)) pn
 have b:=OAI_S2Pin.NumberTheory.RankCircuits.EC.Model.rho_x E.toModel (World.fin (J.fin V)) fn
 rw [hx] at b
 have u:=mul_right_cancel₀ (show max 1 ((World.fin (J.fin V)).v (E.T.x P))≠0 by
   exact (lt_of_lt_of_le zero_lt_one (le_max_left ..)).ne') (b.trans a.symm)
 exact (sq_eq_sq₀ (E.rho_nonneg _ _) (E.rho_nonneg _ _)).mp u
lemma reduce_froben {P} (hp:P∈J.full):
   ((Base.clean_good E.toBase p clean)).reduce (J.fin V) ((Model.auto E.toModel (Job.act J g)) P)=((Base.clean_good E.toBase p clean)).frob (((Base.clean_good E.toBase p clean)).reduce (J.fin V) P):=by
 have h:=J.rho_froben clean hg hp
 rcases lt_or_eq_of_le (E.rho_le_one (World.fin (Job.fin J V)) P) with lt|eq
 · rw [((OAI_S2Pin.NumberTheory.RankCircuits.EC.Model.Good.reduce_zero ((Base.clean_good E.toBase p clean))) _ _).mpr (h.trans_lt lt),((OAI_S2Pin.NumberTheory.RankCircuits.EC.Model.Good.reduce_zero ((Base.clean_good E.toBase p clean))) _ _).mpr lt,map_zero]
 have fq:=h.trans eq
 apply ((Base.clean_good E.toBase p clean)).fiber.ext
 · rw [((Base.clean_good E.toBase p clean)).frob_zero,(OAI_S2Pin.NumberTheory.RankCircuits.EC.Model.Good.reduce_zero ((Base.clean_good E.toBase p clean))),(OAI_S2Pin.NumberTheory.RankCircuits.EC.Model.Good.reduce_zero ((Base.clean_good E.toBase p clean))),h]
 · have xp:=(OAI_S2Pin.NumberTheory.RankCircuits.EC.Model.Good.red_x ((Base.clean_good E.toBase p clean))) _ eq
   have xf:=(OAI_S2Pin.NumberTheory.RankCircuits.EC.Model.Good.red_x ((Base.clean_good E.toBase p clean))) _ fq
   rw [E.auto_x] at xf
   rw [((Base.clean_good E.toBase p clean)).frob_x]
   exact (xf.eq_iff (xp.pow _)).mpr (J.froben_lt hg (J.x_mem hp) xp.bound)
 · have yp:=(OAI_S2Pin.NumberTheory.RankCircuits.EC.Model.Good.red_y ((Base.clean_good E.toBase p clean))) _ eq
   have yf:=(OAI_S2Pin.NumberTheory.RankCircuits.EC.Model.Good.red_y ((Base.clean_good E.toBase p clean))) _ fq
   rw [E.auto_y] at yf
   rw [((Base.clean_good E.toBase p clean)).frob_y]
   exact (yf.eq_iff (yp.pow _)).mpr (J.froben_lt hg (J.y_mem hp) yp.bound)
lemma froben_char {P} (hp:P∈J.full):
  E.rho (World.fin (Job.fin J V)) ((Model.auto E.toModel (Job.act J g)) ((Model.auto E.toModel (Job.act J g)) P)-E.tr p•(Model.auto E.toModel (Job.act J g)) P+p.val•P)≤(p.val:ℝ)⁻¹:=by
 have hf:=(J.auto_full (J.act g)).mpr hp
 apply J.rho_clean_upgrade clean (J.full.add_mem (J.full.sub_mem
  ((J.auto_full _).mpr hf) (J.full.zsmul_mem hf _)) (J.full.nsmul_mem hp _))
 rw [←(OAI_S2Pin.NumberTheory.RankCircuits.EC.Model.Good.reduce_zero ((Base.clean_good E.toBase p clean))),map_add,map_sub,map_zsmul,map_nsmul,
  J.reduce_froben clean hg hf,J.reduce_froben clean hg hp]
 exact ((Base.clean_good E.toBase p clean)).frob_char _
lemma froben_char_grid {P} (hp:P∈ grid J.fullN):
  (Model.auto E.toModel (Job.act J g)) ((Model.auto E.toModel (Job.act J g)) P)-E.tr p•(Model.auto E.toModel (Job.act J g)) P+p.val•P=0:=by
 by_contra ne
 have hf:=(E.auto_grid (J.act g)).mpr hp
 have h:=J.froben_char clean hg (E.grid_level _ hp)
 rw [E.rho_grid_unit _ (J.clean_unit _ clean)
  ((grid _).add_mem ((grid _).sub_mem ((E.auto_grid _).mpr hf)
   ((grid _).zsmul_mem hf _)) ((grid _).nsmul_mem hp _)) ne] at h
 exact h.not_gt (inv_lt_one_of_one_lt₀ (by exact_mod_cast p.prop.one_lt))
omit clean hg [PlaceAPI] in
lemma v_coeff_map (V:FinEmb J.K p) (A:ℤ[X]) (n:ℕ):
  (World.fin (J.fin V)).v ((A.map (Int.castRingHom ℂ)).coeff n)≤1:=by
 rw [coeff_map,Int.coe_castRingHom]
 rw [World.v_int_fin]
 exact IsUltrametricDist.norm_intCast_le_one _ _
omit clean hg [PlaceAPI] in
lemma eval_mem_int {x} (hx:x∈J.S) (A:ℤ[X]):
  (A.map (Int.castRingHom ℂ)).eval x∈J.S:=by
 induction A using Polynomial.induction_on' with
 | add A B i j=>simpa using J.S.add_mem i j
 | monomial n z=>simpa using J.S.mul_mem (J.S.intCast_mem z) (J.S.pow_mem hx n)
lemma froben_poly (r m:ℤ):
  let d:=(r^2+E.tr p*r*m+p.val*m^2).toNat
  ∃A B:ℂ[X],A.natDegree≤d∧B.natDegree≤d∧
   (∀n,(World.v (World.fin (Job.fin J V))) (A.coeff n)≤1)∧(∀n,(World.v (World.fin (Job.fin J V))) (B.coeff n)≤1)∧
   ∀P∈ grid J.fullN,∀Q,Q=r•P+m•(Model.auto E.toModel (Job.act J g)) P→P≠0→Q≠0→
    (World.v (World.fin (Job.fin J V))) (B.eval (E.T.x P))=1∧
    (World.v (World.fin (Job.fin J V))) (E.T.x Q*B.eval (E.T.x P)-A.eval (E.T.x P))≤(p.val:ℝ)⁻¹:=by
 obtain ⟨A,B,ad,bd,rep⟩:=((Base.clean_good E.toBase p clean)).rep_int r m
 refine ⟨A.map _,B.map _,natDegree_map_le.trans ad,natDegree_map_le.trans bd,
  J.v_coeff_map V A,J.v_coeff_map V B,?_⟩
 intro P hp Q eq pn qn
 have hq:Q∈ grid J.fullN:=eq.symm ▸ (grid _).add_mem ((grid _).zsmul_mem hp _)
  ((grid _).zsmul_mem ((E.auto_grid _).mpr hp) _)
 have p1:=E.rho_grid_unit (World.fin (Job.fin J V)) (J.clean_unit _ clean) hp pn
 have q1:=E.rho_grid_unit (World.fin (Job.fin J V)) (J.clean_unit _ clean) hq qn
 have xp:=(OAI_S2Pin.NumberTheory.RankCircuits.EC.Model.Good.red_x ((Base.clean_good E.toBase p clean))) _ p1
 have xq:=(OAI_S2Pin.NumberTheory.RankCircuits.EC.Model.Good.red_x ((Base.clean_good E.toBase p clean))) _ q1
 have fq:=((OAI_S2Pin.NumberTheory.RankCircuits.EC.Model.Good.reduce_ne ((Base.clean_good E.toBase p clean))) _ _).mpr q1
 have pf:=E.grid_level _ hp
 have lift:=rep.eval (((OAI_S2Pin.NumberTheory.RankCircuits.EC.Model.Good.reduce_ne ((Base.clean_good E.toBase p clean))) _ _).mpr p1)
 have eq' :=congrArg (((Base.clean_good E.toBase p clean)).reduce (J.fin V)) eq
 rw [map_add,map_zsmul,map_zsmul,J.reduce_froben clean hg pf] at eq'
 rw [←eq'] at lift
 refine ⟨(xp.eval B).unit.mp (lift.zero.not.mpr fq),?_⟩
 have px:=J.x_mem pf
 apply J.clean_upgrade clean (J.S.sub_mem
  (J.S.mul_mem (J.x_mem (E.grid_level _ hq)) (J.eval_mem_int px B))
  (J.eval_mem_int px A))
 exact ((xq.mul (xp.eval B)).eq_iff (xp.eval A)).mp (lift.x fq).symm
end OAI.NumberTheory.RankCircuits.EC.Job
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.EC
lemma discr_twist (a b d:ℤ):
 4*(d^2*a)^3+27*(d^3*b)^2=d^6*(4*a^3+27*b^2):=by ring
variable {a b d:ℤ}
namespace Twist
variable {F:Type*} [Field F]
def points (s:Smooth a b F):
  Points a b F≃Option (Σ x:F,{y | y^2=x^3+a*x+b}) where
 toFun
  | .zero=>none
  | .some x y h=>some ⟨x,y,(standard.nonsingular s _ _).mp h⟩
 invFun
  | none=> .zero
  | some ⟨x,y,hy⟩=> .some x y ((standard.nonsingular s _ _).mpr hy)
 left_inv:=by rintro (_|_)<;>rfl
 right_inv:=by rintro (_|_)<;>rfl
variable {p:Nat.Primes}
lemma trace (s:Smooth a b (ZMod p.val)):
  curveTrace (shortCurve a b) p= -∑ x:(ZMod p.val),quadraticChar (ZMod p.val) (x^3+a*x+b):=by
 have two:ringChar (ZMod p.val)≠2:=by
  intro h
  apply s.two
  exact_mod_cast ((ringChar.spec (ZMod p.val) 2).mpr (h ▸ dvd_rfl))
 change p.val+1-(Nat.card (Points a b (ZMod p.val)):ℤ)=_
 rw [Nat.card_congr (points s),Nat.card_eq_fintype_card,Fintype.card_option,
  Fintype.card_sigma,Nat.cast_add,Nat.cast_sum]
 simp_rw [←Set.toFinset_card,quadraticChar_card_sqrts two]
 rw [Finset.sum_add_distrib]
 simp
lemma tr_twist (s:Smooth (d^2*a) (d^3*b) (ZMod p.val)) (hd:(d:(ZMod p.val))≠0):
  curveTrace (shortCurve (d^2*a) (d^3*b)) p=
   quadraticChar (ZMod p.val) d*curveTrace (shortCurve a b) p:=by
 have s' :Smooth a b (ZMod p.val):=by
  intro h
  apply s
  rw [discriminant,discr_twist,mul_left_comm,Int.cast_mul,
   ←discriminant,h,mul_zero]
 rw [trace s,trace s',mul_neg,Finset.mul_sum,neg_inj]
 symm
 apply Fintype.sum_equiv (Equiv.mulLeft₀ _ hd)
 intro x
 change _=quadraticChar (ZMod p.val) ((d*x)^3+_*(d*x)+_)
 rw [show (d*x)^3+((d^2*a:ℤ):(ZMod p.val))*(d*x)+((d^3*b:ℤ):(ZMod p.val))
  =d^3*(x^3+a*x+b) by push_cast;ring,map_mul,map_pow,pow_succ (quadraticChar (ZMod p.val) d) 2,
  quadraticChar_sq_one hd,one_mul]
end Twist
lemma Base.cos_twist {E:Base} (ha:E.a=E.rad^2*a) (hb:E.b=E.rad^3*b)
   (p) (hp:p∉E.bad):
   2*Real.sqrt p.val*Real.cos (E.angle p)=(curveTrace (shortCurve a b) p:ℝ):=by
 have good:=E.clean_good p hp
 have hd:(E.rad:ZMod p.val)≠0:=
   mt (CharP.intCast_eq_zero_iff _ p.val _).mp (E.clean_rad _ hp)
 have tr:E.tr p=quadraticChar (ZMod p.val) E.rad*curveTrace (shortCurve a b) p:=by
   have s:=good.smooth (ZMod p.val)
   unfold Model.tr
   rw [ha,hb] at s ⊢
   exact Twist.tr_twist s hd
 unfold angle
 split
 · rename_i flip
   have neg:=quadraticChar_neg_one_iff_not_isSquare (a:=(E.rad:ZMod p.val)) |>.mpr
    (by simpa [Base.flip] using flip)
   rw [Real.cos_add_pi,mul_neg,good.hasse_cos,tr,neg,neg_one_mul,Int.cast_neg,neg_neg]
 · rename_i flip
   have pos:=(quadraticChar_one_iff_isSquare hd).mpr (by simpa [Base.flip] using flip)
   rw [good.hasse_cos,tr,pos,one_mul]
end OAI.NumberTheory.RankCircuits.EC
end
end
section
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Igneous
open EC NSA Growth ScaleSeq
open Matrix
open Sync
-- Transfer helpers adapted from B031.Scores at the same upstream revision
open NSA NSA.Pin21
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
private abbrev m31c:=Pin25.ad start markerCount
private lemma ma31:Val m31c Marker (fun x=>Fin x.2):=(im m31c Marker).val
private lemma mf31:Val m31c (idxFin (I:=Marker)) (a:=fun x=>Fintype (Fin x.2)) (fun _=>inferInstance):=fi25 ma31 _
private lemma md31:Val m31c (idxDec (I:=Marker)) (a:=fun x=>DecidableEq (Fin x.2)) (fun _=>inferInstance):=de25 ma31 _
private abbrev pa31 {Γ:Type*} (C:Context Γ) (p:Prop)
 (d:Claim C p:=by
  constructor
  repeat' first
   | apply eqV|apply negV|apply impV|apply propV|apply trueV|apply here|apply here1|apply here2
   | (solve|repeat' first|apply hereD|exact here|exact ma31|exact mf31|exact md31|apply backV|rfl)
   | apply constV|apply emptyV|apply pushV|apply typeV|apply dataD|apply mapV|apply mapV₂|rfl):=d
private lemma lower46 {x:Hy ℝ} (hx:0≤x) (h:Much 2 1 x):2≤x:=by
 by_contra! e
 exact h (Grow.trans (bn hx e.le) (selfB (2:Hy ℝ)))
set_option maxHeartbeats 620000 in
theorem voice_single (i:Marker) (r:(fixed ℝ)):voice (hsingle i r)≤1:=by
 refine (pa31 (ad (ad m31c i ⟨_,ma31⟩) r) _).use ?_
 rintro ⟨⟨⟨_,n⟩,i⟩,r⟩
 change Fin n at i
 change ℝ at r
 change (Nat.card {j // (Pi.single i r:Fin n→ℝ) j≠0}:ℝ)≤1
 norm_cast
 rw [←Nat.card_fin 1]
 apply Nat.card_le_card_of_injective (fun _=>(0:Fin 1))
 rintro ⟨x,h⟩ ⟨y,k⟩
 simp [Pi.single_apply] at h k
 intro;exact Subtype.ext (h.1.trans k.1.symm)
theorem score_duolog {k:(fixed ℕ)} {i j:Marker} {r:(fixed ℝ)}
   (ne:i≠j) (hi:i∈ pool k) (hj:j∈ pool k) (cap: |r| ≤noteCap):
   ScoreOK k scoreBudget (duolog i j r):=by
 refine ⟨(voice_sub ..).trans ?_,duolog_total ..,fun p hp=> ?_,fun p=> ?_⟩
 · refine (add_le_add (voice_single i r) (voice_single j r)).trans ?_
   rw [one_add_one_eq_two]
   exact lower46 (Q_pos 475).le (Q_large 475).2
 · rw [duolog_rest (show p≠i by rintro rfl;contradiction)
     (show p≠j by rintro rfl;contradiction)]
 · by_cases a:p= i
   · rw [a,duolog_i ne];exact cap
   by_cases b:p=j
   · rw [b,duolog_j ne,abs_neg];exact cap
   rw [duolog_rest a b,abs_zero];exact noteCap_size.2.2
section
variable {I:Obj} [HIdx I] {i j:I}
private abbrev ix46 (I:Obj) [HIdx I]:=ad (ad (ad start I ⟨_,constV⟩) (idxFin (I:=I)) (HMatrix.finImage here)) (idxDec (I:=I)) (HMatrix.decImage here1)
open Classical in
set_option maxHeartbeats 690000 in
private lemma entry46 (p q:I) (v:Hy ℝ):
   hsingle p v q=if q=p then v else 0:=by
 by_cases e:q=p
 · subst q
   rw [if_pos rfl]
   refine (Pin21.ask (ad (ad (ix46 I) p ⟨_,here2⟩) v ⟨_,constV⟩) _).use ?_
   rintro ⟨⟨⟨⟨⟨_,I⟩,fi⟩,de⟩,p⟩,v⟩
   letI:Fintype I:=fi
   letI:DecidableEq I:=de
   simp
 rw [if_neg e]
 revert e
 refine (Pin21.ask (ad (ad (ad (ix46 I) p ⟨_,here2⟩) q ⟨_,prev here2⟩) v ⟨_,constV⟩) _).use ?_
 rintro ⟨⟨⟨⟨⟨⟨_,I⟩,fi⟩,de⟩,p⟩,q⟩,v⟩ e
 letI:Fintype I:=fi
 letI:DecidableEq I:=de
 simp [e]
open Classical in
theorem slider_entry (ne:i≠j) (t:(fixed ℝ)) (p q:I):
   hm (slider i j t) p q=
    (if p=q then 1 else 0)+(if p=i∧q=j then t else 0):=by
 rw [←hrow_apply]
 by_cases a:p=i
 · subst p
   rw [slider_row_i ne,Arr.add_apply,entry46,entry46]
   simp [@eq_comm _ q i]
 rw [slider_row_k ne a,if_neg (show ¬(p=i∧q=j) from fun e=>a e.1),add_zero,entry46]
 simp [@eq_comm _ q p]
end
open Classical in
private theorem hone {I:Obj} [HIdx I] (i j:I):
  (1:HMatrix I I ℝ) i j= if i=j then 1 else 0:=by
 rw [←hm_one,hm_one_apply]
theorem slider_mark {i j:Marker} (ne:i≠j) (t:(fixed ℝ)):
  slider (markCol i) (markCol j) t=wide (slider i j t):=by
 classical
 apply hm_injective
 apply HMatrix.ext
 intro p q
 rw [slider_entry (show markCol i≠markCol j by simpa),wide]
 rcases col_cases p with ⟨p,rfl⟩ | ⟨p,rfl⟩<;>
  rcases col_cases q with ⟨q,rfl⟩ | ⟨q,rfl⟩
 all_goals simp [slider_entry ne,hone,(markCol_ne_bitCol _ _).symm]
private abbrev rk46:=Pin25.ad start rack
private lemma bi46:Val rk46 Bit (fun t=>t.2.Bit):=by
 constructor;intro j s h
 exact rep_prod (rep_hfin (Lift.rep_map Rack.slots h.2))
  (rep_prod (rep_hfin (Lift.rep_map Rack.breadth h.2))
   (rep_prod (rep_hfin (Lift.rep_map Rack.batch h.2)) (rep_std j Bool)))
private lemma mi46:Val rk46 Marker (fun t=>t.2.Marker):=⟨fun h=>rep_hfin (Lift.rep_map Rack.markers h.2)⟩
set_option maxHeartbeats 740000 in
def fleck (i:Marker) (j:Bit) (t:(fixed ℝ)):HMatrix Marker Bit ℝ:=by
 refine (im (ad (ad (ad rk46 i ⟨_,mi46⟩) j ⟨_,prev bi46⟩) t ⟨_,constV⟩) _
  (HMatrix.matImage ℝ (prev (prev (prev mi46))) (prev (prev (prev bi46))))).pick ?_
 rintro ⟨⟨⟨⟨_,r⟩,i⟩,j⟩,t⟩
 exact Matrix.single i j t
open Classical in
set_option maxHeartbeats 840000 in
theorem fleck_entry (i:Marker) (j:Bit) (t:(fixed ℝ)) (p q):
   fleck i j t p q= if p=i∧q=j then t else 0:=by
 by_cases e:p=i∧q=j
 · rw [if_pos e,e.1,e.2]
   refine (Pin21.ask (ad (ad (ad rk46 i ⟨_,mi46⟩) j ⟨_,prev bi46⟩) t ⟨_,constV⟩) _).use ?_
   rintro ⟨⟨⟨⟨_,r⟩,i⟩,j⟩,t⟩
   simp
 rw [if_neg e]
 revert e
 refine (Pin21.ask (ad (ad (ad (ad (ad rk46 i ⟨_,mi46⟩) j ⟨_,prev bi46⟩)
   t ⟨_,constV⟩) p ⟨_,prev (prev (prev mi46))⟩) q ⟨_,prev (prev (prev (prev bi46)))⟩) _).use ?_
 rintro ⟨⟨⟨⟨⟨⟨_,r⟩,i⟩,j⟩,t⟩,p⟩,q⟩ e
 change ¬(p=i∧q=j) at e
 change Matrix.single i j t p q=0
 rw [Matrix.single_apply]
 split
 · next f=>exact False.elim (e ⟨f.1.symm,f.2.symm⟩)
 · rfl
theorem fleck_mod (i:Marker) (j:Bit) {t:(fixed ℝ)} (h:gS.Mod t):
   gS.Mod (hfrob (fleck i j t)):=by
 refine hfrob_mod ?_ ?_ fun p q=>?_
 · rw [card_marker];exact Bnd.power (Bnd.base (qB (by decide:500≤1000000)) (QS_cmp _).2) 1000
 · exact Bnd.down (Bnd.base (qB (by decide:501≤1000000)) (QS_cmp _).2) card_bit.1 card_bit.2.le
 rw [fleck_entry];split
 · exact h
 exact gS.mod_zero
theorem slider_bit (i:Marker) (j:Bit) (t:(fixed ℝ)):
  slider (markCol i) (bitCol j) t=bitShear (fleck i j t):=by
 classical
 apply hm_injective
 apply HMatrix.ext
 intro p q
 rw [slider_entry (markCol_ne_bitCol i j),bitShear]
 rcases col_cases p with ⟨p,rfl⟩ | ⟨p,rfl⟩<;>
  rcases col_cases q with ⟨q,rfl⟩ | ⟨q,rfl⟩
 all_goals simp [fleck_entry,hone,(markCol_ne_bitCol _ _).symm]
def Onset {A:Arena topS} {V:A.Obj} (P:Play V) (X:V.Pt):Prop:=
 Steady P 0 X∧
 (∀s d,Realizes s (bitShear d)→ gS.Tiny (len X (P s X)))∧
 (∀i j:Marker,i≠j→ ∀r:(fixed ℝ),0≤r→ r≤2*(hsqrt m)⁻¹→
  (Grow 2 (lap P X X (duolog i j r)) (m⁻¹)))
private lemma root46 (x:Hy ℝ) (p:1≤x):1≤hsqrt x:=by
 revert p
 refine (Pin21.ask (ad start x ⟨_,constV⟩) _).use ?_
 rintro ⟨_,x⟩
 change 1≤(x:ℝ)→1≤Real.sqrt x
 intro h
 nlinarith [Real.sqrt_nonneg x,Real.sq_sqrt (zero_le_one.trans h)]
private lemma tiny46 {x:Hy ℝ} (h:gS.Tiny x):Grow 2 (x^2) m⁻¹:=by
 have p:0< m:=pow_pos (Q_pos 500) _
 have f:gS.Mod m:=Bnd.power (Bnd.base (qB (by decide:500≤1000000)) (QS_cmp _).2) 1000
 have y:=Much.abs_lt (Much.mul_bounded (Much.mul_bounded h h.mod) f)
 rw [abs_one,←sq] at y
 apply Grow.of_abs_le
 rw [abs_of_nonneg (sq_nonneg _),abs_of_pos (inv_pos.mpr p),←one_div,le_div_iff₀ p]
 exact (le_abs_self _).trans y.le
private lemma tri46 {x a b c y:Hy ℝ} (p:0≤x) (q:x≤a+b+c)
  (u:Grow 2 (a^2) y) (v:Grow 2 (b^2) y) (w:Grow 2 (c^2) y):Grow 2 (x^2) y:=by
 have r:=(u.add v).add w
 apply Grow.trans _ ((r.add r).add r)
 apply bn (sq_nonneg _)
 nlinarith only [sq_nonneg (a-b),sq_nonneg (a-c),sq_nonneg (b-c),pow_le_pow_left₀ p q 2]
set_option maxHeartbeats 520000 in
theorem Onset.slide {A:Arena topS} {V:A.Obj} {P:Play V} {X:V.Pt}
  (h:Onset P X) (i:Marker) (j:Col) (ne:markCol i≠j):
  ∃s:Move,Realizes s (slider (markCol i) j (hsqrt m)⁻¹)∧
   (Grow 2 (dsq X (P s X)) (m⁻¹)):=by
 have one:1≤ m:=one_le_pow₀ (one_le_two.trans (lower46 (Q_pos 500).le (Q_large 500).2))
 have hp:0≤(hsqrt m)⁻¹:=(inv_pos.mpr (zero_lt_one.trans_le (root46 m one))).le
 have hu:(hsqrt m)⁻¹≤1:=inv_le_one_of_one_le₀ (root46 m one)
 rcases col_cases j with ⟨j,rfl⟩ | ⟨j,rfl⟩
 case inr=>
  rw [slider_bit]
  have r:=realizes_splash (fleck i j (hsqrt m)⁻¹) (fleck_mod _ _ (gS.mod_one.of_between hp hu))
  exact ⟨_,r,tiny46 (h.2.1 _ _ r)⟩
 have d:i≠j:=mt (congrArg markCol) ne
 rw [slider_mark d]
 obtain ⟨r,p,q,u,v,a,b,e⟩:=slider_factors d (hsqrt m)⁻¹ hp
 rw [e]
 have ok:=score_duolog d (mem_pool_zero _) (mem_pool_zero _)
  (show |r| ≤noteCap by
   rw [abs_of_nonneg p]
   exact q.trans ((mul_le_of_le_one_right zero_le_two hu).trans (lower46 noteCap_size.2.2 noteCap_size.1)))
 rw [wide_mul,wide_mul]
 let D:=duolog i j r
 have U:=realizes_follow_turn a
 have Vv:=realizes_follow_turn b
 refine ⟨follow u*strike D*follow v,
  (U.mul (strike_realizes ok)).mul Vv,?_⟩
 have off (w:HGL Marker ℝ):FixedOff (pool 0) w:=by
  intro k l h;simp at h
 have u0:=h.1.turn U a (off _)
 have v0:=h.1.turn Vv b (off _)
 have cost:(Grow 2 (dsq X (P (strike D) X)) (m⁻¹)):=h.2.2 i j d r p q
 have tri (s t:Move):len X (P (s*t) X)≤len X (P s X)+len X (P t X):=by
  have z:=len_tri X (P s X) (P s (P t X))
  rw [len_aut] at z
  rw [map_mul,Arena.Obj.Iso.mul_apply]
  exact z
 exact tri46 (len_nonneg ..) ((tri _ _).trans (add_le_add_left (tri _ _) _))
  (tiny46 u0) cost (tiny46 v0)
end OAI.NumberTheory.RankCircuits.Igneous
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
-- Selected terms adapted from Yao Xu, cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
section
open OAI.NumberTheory.Transcendence.Tensor
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.View
variable {X Y Z X' Y' K:Type}
section
variable [AddCommMonoid K]
theorem push_apply_filter [Fintype X] [DecidableEq Y] (f:X→Y) (T:X→K) (y:Y):
  push f T y= ∑x with f x=y,T x:=by
 rw [push,finsum_eq_sum_of_fintype]
 exact (Finset.sum_subtype _ (by simp) T).symm
theorem push_apply [Fintype X] [DecidableEq Y] (f:X→Y) (T:X→K) (y:Y):
  push f T y= ∑x,if f x=y then T x else 0:=by
 rw [push_apply_filter,Finset.sum_filter]
@[simp]
theorem push_zero (f:X→Y):push f (0:X→K)=0:=by
 funext y
 simp [push]
theorem push_add [Finite X] (f:X→Y) (T U:X→K):
  push f (T+U)=push f T+push f U:=by
 classical
 let:=Fintype.ofFinite X
 funext y
 simp only [Pi.add_apply,push_apply_filter,Finset.sum_add_distrib]
theorem push_sum {I:Type*} [Finite X] (f:X→Y) (s:Finset I) (T:I→X→K):
  push f (∑i∈s,T i)= ∑i∈s,push f (T i):=
 map_sum (⟨⟨_,push_zero f⟩,push_add f⟩:_ →+_) T s
theorem push_hom {K':Type} [AddCommMonoid K'] [Finite X]
  {F:Type*} [FunLike F K K'] [AddMonoidHomClass F K K'] (h:F)
  (f:X→Y) (T:X→K):
  push f (h∘T)=h∘push f T:=by
 classical
 let:=Fintype.ofFinite X
 funext y
 simp only [push_apply_filter,Function.comp_apply,map_sum]
theorem push_injective (f:X→Y) (hf:Function.Injective f) (T:X→K) (x:X):
  push f T (f x)=T x:=
 finsum_eq_single (fun z:{z // f z=f x}=>T z) ⟨x,rfl⟩ fun z h=>(h (Subtype.ext (hf z.2))).elim
theorem push_apply_ne_zero {f:X→Y} {T:X→K} {y:Y} (h:push f T y≠0):
  ∃x,f x=y∧T x≠0:=by
 by_contra! h'
 apply h
 simp [push,fun x:{x // f x=y}=>h' x x.2]
theorem push_of_notMem (f:X→Y) (T:X→K) {y:Y} (h:y∉Set.range f):
  push f T y=0:=by
 by_contra hn
 obtain ⟨x,hx,_⟩:=push_apply_ne_zero hn
 exact h ⟨x,hx⟩
@[simp]
theorem push_id (T:X→K):push id T=T:=
 funext (push_injective id Function.injective_id T)
theorem push_equiv (e:X≃Y) (T:X→K):
  push e T=T∘e.symm:=by
 funext y
 obtain ⟨x,rfl⟩:=e.surjective y
 simp [push_injective e e.injective]
theorem push_push [Finite X] [Finite Y] (g:Y→Z) (f:X→Y) (T:X→K):
  push g (push f T)=push (g∘f) T:=by
 classical
 let:=Fintype.ofFinite X
 let:=Fintype.ofFinite Y
 funext z
 rw [push_apply_filter]
 simp_rw [push_apply]
 rw [Finset.sum_comm]
 simp
theorem push_fst [Finite X] [Fintype Y] (T:X×Y→K) (x:X):
  push Prod.fst T x= ∑y,T (x,y):=by
 classical
 let:=Fintype.ofFinite X
 rw [push_apply,Fintype.sum_prod_type,Finset.sum_comm]
 simp
theorem push_snd [Fintype X] [Finite Y] (T:X×Y→K) (y:Y):
  push Prod.snd T y= ∑x,T (x,y):=by
 classical
 let:=Fintype.ofFinite Y
 rw [push_apply,Fintype.sum_prod_type]
 simp
theorem push_prod_left [Finite X] [Finite Y] (f:X→X') (T:X×Y→K)
  (p:X'×Y):
  push (Prod.map f id) T p=push f (fun x=>T (x,p.2)) p.1:=by
 classical
 let:=Fintype.ofFinite X
 let:=Fintype.ofFinite Y
 obtain ⟨a,b⟩:=p
 simp [push_apply,Fintype.sum_prod_type,ite_and]
end
section
variable [CommSemiring K]
theorem push_smul [Finite X] (f:X→Y) (c:K) (T:X→K):
  push f (c•T)=c•push f T:=
 push_hom (AddMonoidHom.mulLeft c) f T
theorem sum_push_mul [Fintype X] [Fintype Y] (f:X→Y) (T:X→K) (g:Y→K):
  ∑y,push f T y*g y= ∑x,T x*g (f x):=by
 classical
 simp_rw [push_apply,Finset.sum_mul]
 rw [Finset.sum_comm]
 simp
theorem push_tmul [Finite X] [Finite Y] (f:X→X') (g:Y→Y')
  (T:X→K) (U:Y→K):
  push (Prod.map f g) (tmul T U)=tmul (push f T) (push g U):=by
 classical
 let:=Fintype.ofFinite X
 let:=Fintype.ofFinite Y
 ext ⟨x,y⟩
 rw [push_apply,tmul_apply,push_apply,push_apply,Fintype.sum_prod_type,Finset.sum_mul]
 apply Finset.sum_congr rfl
 intro x' _
 rw [Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro y' _
 by_cases hx:f x'=x<;>by_cases hy:g y'=y<;> simp [hx,hy]
theorem push_tpi {I:Type} [Fintype I] {A B:I→Type} [∀i,Finite (A i)]
   (f: ∀i,A i→B i) (T: ∀i,A i→K):
   push (fun x i=>f i (x i)) (tpi T)=tpi (fun i=>push (f i) (T i)):=by
 classical
 let (i:I):=Fintype.ofFinite (A i)
 funext y
 simp only [push_apply,tpi_apply]
 rw [Fintype.prod_sum]
 apply Finset.sum_congr rfl
 intro x _
 by_cases h: ∀i,f i (x i)=y i
 · simp [h]
 · rw [ite_eq_right (fun e=>h (congrFun e))]
   obtain ⟨i,hi⟩:=not_forall.mp h
   exact (Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)).symm
end
variable {S:Type}
theorem Separates.injective {V:View S X} (h:V.Separates):Function.Injective V.encode:=
 fun x y he=>h fun s=>(V.rel_layout_encode s x y).mp (congrFun he s)
@[simp]
theorem comap_encode [Finite X] (V:View S X):
  V.layout.view.comap V.encode=V:=by
 apply View.ext;intros;simp
@[simp]
theorem supp_layout (V:View S X):V.layout.supp=V.supp:=by
 ext s
 constructor
 · rintro ⟨x,y,h⟩
   change x s≠y s at h
   generalize x s=a at h
   generalize y s=b at h
   revert h
   exact Quotient.inductionOn₂ a b fun x y h=>⟨x,y,fun k=>h (Quotient.sound k)⟩
 · rintro ⟨x,y,h⟩
   exact ⟨V.encode x,V.encode y,fun k=>h ((V.rel_layout_encode ..).mp k)⟩
section
variable [AddCommMonoid K]
@[simp]
theorem expand_zero (V:View S X):V.expand (0:X→K)=0:=
 push_zero _
theorem Separates.expand_encode {V:View S X} (h:V.Separates) (T:X→K) (x:X):
  V.expand T (V.encode x)=T x:=
 push_injective _ h.injective T x
theorem Separates.expand_eq_zero {V:View S X} (h:V.Separates) (T:X→K):
   V.expand T=0↔T=0:=by
 constructor
 · intro he
   funext x
   rw [←h.expand_encode T x,he]
   rfl
 · rintro rfl
   exact V.expand_zero
theorem expand_of_notMem (V:View S X) (T:X→K) {y:V.Space}
  (h:y∉Set.range V.encode):V.expand T y=0:=
 push_of_notMem _ _ h
theorem expand_apply_ne_zero (V:View S X) {T:X→K} {y:V.Space}
  (h:V.expand T y≠0): ∃x,V.encode x=y∧T x≠0:=
 push_apply_ne_zero h
variable [Finite X]
theorem expand_add (V:View S X) (T U:X→K):
  V.expand (T+U)=V.expand T+V.expand U:=
 push_add ..
theorem expand_sum (V:View S X) {I:Type*} (s:Finset I) (T:I→X→K):
  V.expand (∑i∈s,T i)= ∑i∈s,V.expand (T i):=
 push_sum ..
theorem expand_hom (V:View S X) {K':Type} [AddCommMonoid K']
  {F:Type*} [FunLike F K K'] [AddMonoidHomClass F K K'] (h:F) (T:X→K):
  V.expand (h∘T)=h∘V.expand T:=
 push_hom ..
end
theorem expand_smul [CommSemiring K] [Finite X] (V:View S X) (c:K) (T:X→K):
  V.expand (c•T)=c•V.expand T:=
 push_smul ..
end OAI.NumberTheory.ExtendedRiemannHypothesis.View
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal
open EC
namespace Sheet
open Series
variable {s:Sheet} [Clean s]
def Effect (a:s.Pole) (x:s.G→s.G) (n D C:ℕ):=
 ∃b, ∀d< s.M^2,(crystal b).Pull d x ((crystal a).soft n) (d*D+C)
variable {a a' :s.Pole} {x y:s.G→s.G} {n D C D' C' :ℕ}
theorem Effect.inflate (hx:Effect a x n D C) (d:D≤D') (c:C≤C'):
   Effect a x n D' C' :=
 let ⟨b,h⟩:=hx
 ⟨b,fun i hi=>(h i hi).inflate (Nat.add_le_add (Nat.mul_le_mul_left _ d) c)⟩
theorem effect_id (a:s.Pole):Effect a id n 1 0:=
 ⟨a,fun d _=>by rw [mul_one,add_zero];exact pull fun h=>h.soft⟩
theorem effect_of_coord {u:ℕ} (b:s.Pole)
  (hx:((crystal a).soft n).Fr u (s.X b∘x))
  (hy:((crystal a).soft n).Fr u (s.Y b∘x))
  (hz:((crystal a).soft n).Fr u (s.bead b∘x))
  (sharp:((crystal a).soft 1).Fr (D+D) (s.X b∘x))
  (hc:n*(u+(D+D))+u+n*u≤C):
  Effect a x n D C:=by
 refine ⟨b,fun d hd=> ?_⟩
 refine ((center_pull_sharp hd hx hy sharp).adjoin (bead_low _) hz).inflate ?_
 simp only [smul_eq_mul]
 omega
theorem Effect.diag (hx:Effect a x n D C) (hy:Effect a y n D' C'):
   ∃b c, ∀i j,i< s.M^2→j< s.M^2→
    (stone b c).Pull (i,j) (fun t=>(x t,y t)) ((crystal a).soft n)
     (i*D+C+(j*D'+C')):=
 let ⟨_,hx⟩:=hx;let ⟨_,hy⟩:=hy
 ⟨_,_,fun i j hi hj=>(hx i hi).tensor (hy j hj)⟩
theorem Effect.pair (hx:Effect a x n D C) (hy:Effect a' y n D' C'):
  ∃b c, ∀i j,i< s.M^2→j< s.M^2→
   (stone b c).Pull (i,j) (fun t:s.GG=>(x t.1,y t.2)) ((stone a a').soft n)
    (i*D+C,j*D'+C'):=by
 obtain ⟨b,hx⟩:=hx
 obtain ⟨c,hy⟩:=hy
 refine ⟨b,c,fun i j hi hj=> ?_⟩
 have h:=((hx i hi).trans (pull_fst (T:=crystal a') (e:=0)).soft).tensor
  ((hy j hj).trans (pull_snd (d:=0)).soft)
 rwa [Prod.mk_add_mk,add_zero,zero_add] at h
variable [Full s] [Finite s.G]
theorem Effect.combine {r m:ℤ} {i j d e:ℕ}
  (hx:Effect a x n D C) (hy:Effect a y n D' C')
  (ilo:6*r^2+3≤ i) (jlo:6*m^2+3≤j)
  (hi:i< s.M^2) (hj:j< s.M^2)
  (b:s.Pole)
  (sharp:((crystal a).soft 1).Fr (d+d)
   (s.X b∘s.combine r m∘(fun t=>(x t,y t))))
  (cost:let u:=i*D+C+(j*D'+C')
    n*(u+(d+d))+u+n*u≤e):
  Effect a (s.combine r m∘(fun t=>(x t,y t))) n d e:=by
 obtain ⟨b1,b2,h⟩:=hx.diag hy
 have k:=h i j hi hj
 have v:=(stone_pull b1 b2 i j).trans k
 have tx:s.Tile 2 (s.X b):=by simpa using (Clean.x b).mild.tile
 have ty:s.Tile 3 (s.Y b):=by simpa using (Clean.y b).mild.tile
 have bal:(-r)*m+r*m=0:=by ring
 have rp:=sq_nonneg r
 have mp:=sq_nonneg m
 refine effect_of_coord b
  ((Tile.combine (l:=2) tx (-r) m bal ?_ ?_).pull v)
  ((Tile.combine (l:=3) ty (-r) m bal ?_ ?_).pull v)
  ((bead_combine b1 b2 b r m ?_ ?_).pull k) sharp cost
 all_goals try rw [neg_sq]
 all_goals omega
theorem Effect.probe {r m:ℤ} {i j l:ℕ} {t}
  (hx:Effect a x n D C) (hy:Effect a' y n D' C')
  (ht:s.Tile l t) (r' m' :ℤ)
  (bal:r'*m'+r*m=0)
  (ilo:(r'^2+r^2)*l+2≤ i) (jlo:(m'^2+m^2)*l+2≤j)
  (hi:i< s.M^2) (hj:j< s.M^2):
  ((stone a a').soft n).Fr (i*D+C,j*D'+C')
   (t∘s.combine r m∘(fun t=>(x t.1,y t.2))):=
 let ⟨b,c,h⟩:=hx.pair hy
 (ht.combine r' m' bal ilo jlo).pull ((stone_pull b c i j).trans (h i j hi hj))
theorem Effect.bead
  (hx:Effect a x n D C) (hy:Effect a' y n D' C')
  (hm:5< s.M^2) (c:s.Pole):
  ((stone a a').soft n).Fr (5*D+C,5*D'+C')
   (fun t=>s.bead c (x t.1+y t.2)):=by
 obtain ⟨b,b',h⟩:=hx.pair hy
 simpa [Sheet.combine,Function.comp_def] using
  (bead_combine b b' c 1 1 (by decide) (by decide)).pull (h 5 5 hm hm)
end Sheet
end OAI.NumberTheory.RankCircuits.Crystal
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gems
open OAI.NumberTheory.RankCircuits.Flow
variable {W W':Type*} {α:W→Type} {β:W'→Type} {ι:Type}
variable {P:Ports}
structure Tape (c:Ctx α) (P:Ports) where
 s:c.I→ℝ
 t:Test P c.Ω
variable {c d:Ctx α}
namespace Tape
def block (x:Tape c P):Block α P:=⟨c,x.s,x.t⟩
def scene (x:Tape c P):Test P c.Ω:=c.reveals x.s+x.t
theorem slots_block (x:Tape c P):
 x.block.slots=c.toSlotList:=rfl
def prod (x:Tape c P) (y:Tape d P):Tape (c.prod d) P:=
 ⟨Sum.elim x.s y.s,x.t.pull Prod.fst+y.t.pull Prod.snd⟩
theorem prod_block (x:Tape c P) (y:Tape d P):
 (x.prod y).block=x.block.prod y.block:=rfl
variable (c)
def blank (s:c.I→ℝ):Tape c P:=⟨s,0⟩
def step (a:ℝ):Tape c P:=blank c fun _=>a
instance:Zero (Tape c P):=⟨step c 0⟩
theorem zero_block:(0:Tape c P).block= .noop c:=rfl
def play (t:Test P c.Ω):Tape c P:=⟨0,t⟩
def tap (a:ℝ) {X:Type} (f:c.Ω→X):Tape c P:=play c (Test.exact a f)
end Tape
def Block.tape (A:Block α P):Tape A.c P:=⟨A.s,A.t⟩
variable {K:Clock}
namespace Db
def fare (p:Db α K) (v) (x:Tape c (K.ports v)):ℝ:=p.cost v x.block
variable {p:Db α K}
theorem Invariant.fare_mono (h:p.Invariant) {v} {x y:Tape c (K.ports v)}
  (l:x.scene≤y.scene):p.fare v x≤ p.fare v y:=
 h.mono _ _ l
theorem LocalCore.merge (h:p.LocalCore c) {v} {x z:Tape c (K.ports v)}
  {y:Tape c Clock.dry} (l:x.scene.Stitch y.scene z.scene):
  p.fare v z≤ p.fare v x+p.fare none y:=
 h.stitch l
theorem LocalCore.fare_zero (h:p.LocalCore c) (v):
  p.fare v (0:Tape c _)=0:=
 h.zero v
theorem LocalCore.fare_step (h:p.LocalCore c) (a b:ℝ) (ha:0≤a):
  p.fare none (.step c (a*b))=a*p.fare none (.step c b):=
 h.scale a ha (fun _=>b) 0
theorem LocalCore.fare_tap (h:p.LocalCore c) (a:ℝ) (ha:0≤a)
  {X:Type} (f:c.Ω→X):
  p.fare none (.tap c a f)=a*p.ent c f:=by
 have h:=h.scale a ha 0 (.exact 1 f)
 rw [smul_zero,Test.exact_retime,mul_one] at h
 exact h
end Db
end OAI.NumberTheory.EllipticRank.Gems
end
end
end
